fn main() {
    println!("cargo:rerun-if-changed=metal/metal_bridge.m");
    println!("cargo:rerun-if-changed=metal/cover_dfs.metal");
    println!("cargo:rerun-if-changed=metal/hybrid_bridge.m");
    println!("cargo:rerun-if-changed=metal/hybrid_dfs.metal");
    println!("cargo:rerun-if-changed=cuda/cuda_bridge.cu");
    println!("cargo:rerun-if-changed=cuda/cover_dfs.cu");
    println!("cargo:rerun-if-changed=cuda/hybrid_cuda_bridge.cu");
    println!("cargo:rerun-if-changed=cuda/hybrid_dfs.cu");
    println!("cargo:rerun-if-env-changed=LR_CUDA_ARCH");
    println!("cargo:rerun-if-env-changed=LR_CUDA_JOBS");
    println!("cargo:rerun-if-env-changed=LR_CUDA_PTXAS_V");
    println!("cargo:rerun-if-env-changed=LR_CUDA_NVCC_EXTRA");
    println!("cargo:rerun-if-env-changed=CUDA_PATH");
    println!("cargo:rerun-if-env-changed=NVCC");

    let target_arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let target_features = std::env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    if target_arch == "x86_64"
        && (!target_features.split(',').any(|f| f == "avx2")
            || !target_features.split(',').any(|f| f == "popcnt"))
    {
        println!(
            "cargo:warning=Building x86_64 without compile-time AVX2/POPCNT (target-cpu=x86-64-v3); \
             run cargo from tools/solver/ or set RUSTFLAGS=\"-C target-cpu=x86-64-v3\" for best CPU throughput."
        );
    }

    #[cfg(feature = "cuda")]
    {
        use std::fs;
        use std::path::PathBuf;
        use std::process::Command;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Mutex;

        let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR not set"));
        let manifest_dir =
            PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR not set"));
        let cuda_dir = manifest_dir.join("cuda");
        let tu_dir = out_dir.join("cuda_tus");
        fs::create_dir_all(&tu_dir).expect("failed to create cuda_tus directory in OUT_DIR");

        let arch = std::env::var("LR_CUDA_ARCH").unwrap_or_else(|_| "sm_120".to_string());
        let nvcc = std::env::var("NVCC").unwrap_or_else(|_| "nvcc".to_string());
        let ptxas_v = std::env::var("LR_CUDA_PTXAS_V")
            .ok()
            .is_some_and(|v| !v.is_empty() && v != "0");
        let extra_flags: Vec<String> = std::env::var("LR_CUDA_NVCC_EXTRA")
            .unwrap_or_default()
            .split_whitespace()
            .map(String::from)
            .collect();
        let is_win = cfg!(target_os = "windows");
        let obj_ext = if is_win { "obj" } else { "o" };

        // Locate CUDA toolkit root from CUDA_PATH, CUDA_HOME, or default install path
        let cuda_root: PathBuf = std::env::var("CUDA_PATH")
            .or_else(|_| std::env::var("CUDA_HOME"))
            .map(PathBuf::from)
            .unwrap_or_else(|_| {
                if is_win {
                    PathBuf::from(r"C:\Program Files\NVIDIA GPU Computing Toolkit\CUDA\v13.5")
                } else {
                    PathBuf::from("/usr/local/cuda")
                }
            });

        // Split all 18 templated kernels + cuda_bridge.cu into 19 independent TUs so nvcc
        // compiles in parallel across CPU cores (~1-2 min instead of ~9 min single-threaded).
        // Ordered heaviest-first (simd_nw20..fast_nw4) to minimize parallel tail latency.
        const KERNEL_TUS: &[(&str, &str)] = &[
            ("simd_nw20", "LR_CUDA_TU_SIMD_NW20"),
            ("simd_nw20_u8", "LR_CUDA_TU_SIMD_NW20_U8"),
            ("simd_nw16", "LR_CUDA_TU_SIMD_NW16"),
            ("simd_nw14", "LR_CUDA_TU_SIMD_NW14"),
            ("simd_nw12", "LR_CUDA_TU_SIMD_NW12"),
            ("simd_nw10", "LR_CUDA_TU_SIMD_NW10"),
            ("simd_nw8", "LR_CUDA_TU_SIMD_NW8"),
            ("simd_nw7", "LR_CUDA_TU_SIMD_NW7"),
            ("simd_nw5", "LR_CUDA_TU_SIMD_NW5"),
            ("simd_nw4", "LR_CUDA_TU_SIMD_NW4"),
            ("fast_nw20", "LR_CUDA_TU_FAST_NW20"),
            ("fast_nw16", "LR_CUDA_TU_FAST_NW16"),
            ("fast_nw14", "LR_CUDA_TU_FAST_NW14"),
            ("fast_nw12", "LR_CUDA_TU_FAST_NW12"),
            ("fast_nw10", "LR_CUDA_TU_FAST_NW10"),
            ("fast_nw8", "LR_CUDA_TU_FAST_NW8"),
            ("fast_nw7", "LR_CUDA_TU_FAST_NW7"),
            ("fast_nw5", "LR_CUDA_TU_FAST_NW5"),
            ("fast_nw4", "LR_CUDA_TU_FAST_NW4"),
        ];

        struct CompileJob {
            name: String,
            src: PathBuf,
            obj: PathBuf,
            defines: Vec<String>,
        }

        let cover_dfs_inc = cuda_dir
            .join("cover_dfs.cu")
            .to_string_lossy()
            .replace('\\', "/");

        let mut jobs: Vec<CompileJob> = Vec::with_capacity(KERNEL_TUS.len() + 1);
        for &(tu_name, tu_macro) in KERNEL_TUS {
            let stub_path = tu_dir.join(format!("tu_{tu_name}.cu"));
            let content = format!(
                "#define LR_CUDA_SPLIT_TU 1\n#define {tu_macro} 1\n#include \"{cover_dfs_inc}\"\n"
            );
            let need_write = fs::read_to_string(&stub_path)
                .map(|cur| cur != content)
                .unwrap_or(true);
            if need_write {
                fs::write(&stub_path, content).expect("failed to write CUDA kernel TU stub");
            }
            jobs.push(CompileJob {
                name: tu_name.to_string(),
                src: stub_path,
                obj: tu_dir.join(format!("tu_{tu_name}.{obj_ext}")),
                defines: Vec::new(),
            });
        }
        jobs.push(CompileJob {
            name: "cuda_bridge".to_string(),
            src: cuda_dir.join("cuda_bridge.cu"),
            obj: tu_dir.join(format!("cuda_bridge.{obj_ext}")),
            defines: vec!["-DLR_CUDA_BRIDGE_ONLY=1".to_string()],
        });
        jobs.push(CompileJob {
            name: "hybrid_cuda_bridge".to_string(),
            src: cuda_dir.join("hybrid_cuda_bridge.cu"),
            obj: tu_dir.join(format!("hybrid_cuda_bridge.{obj_ext}")),
            defines: Vec::new(),
        });

        let max_jobs: usize = std::env::var("LR_CUDA_JOBS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            })
            .clamp(1, jobs.len());

        let next_idx = AtomicUsize::new(0);
        let failure: Mutex<Option<String>> = Mutex::new(None);
        let ptxas_logs: Mutex<Vec<(String, String)>> = Mutex::new(Vec::new());

        std::thread::scope(|s| {
            for _ in 0..max_jobs {
                s.spawn(|| loop {
                    if failure.lock().unwrap().is_some() {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= jobs.len() {
                        break;
                    }
                    let job = &jobs[idx];
                    let mut cmd = Command::new(&nvcc);
                    cmd.args(["-O3", "-std=c++17", &format!("-arch={arch}")]);
                    cmd.arg(format!("-I{}", cuda_dir.display()));
                    if ptxas_v {
                        cmd.arg("--ptxas-options=-v");
                    }
                    for d in &job.defines {
                        cmd.arg(d);
                    }
                    for ef in &extra_flags {
                        cmd.arg(ef);
                    }
                    if is_win {
                        // Silence CP950 / non-UTF8 header warnings and MSVC getenv deprecation, match Rust's /MD CRT
                        cmd.args(["-Xcompiler", "/wd4819 /wd4996 /MD"]);
                    } else {
                        cmd.args(["-Xcompiler", "-fPIC"]);
                    }
                    cmd.arg("-c").arg(&job.src).arg("-o").arg(&job.obj);

                    let out = match cmd.output() {
                        Ok(o) => o,
                        Err(e) => {
                            let mut f = failure.lock().unwrap();
                            if f.is_none() {
                                *f = Some(format!(
                                    "failed to execute nvcc for {} (ensure VS vcvars64.bat & CUDA are on PATH): {e}",
                                    job.name
                                ));
                            }
                            break;
                        }
                    };
                    if !out.status.success() {
                        let stdout = String::from_utf8_lossy(&out.stdout);
                        let stderr = String::from_utf8_lossy(&out.stderr);
                        let mut f = failure.lock().unwrap();
                        if f.is_none() {
                            *f = Some(format!(
                                "nvcc failed compiling {} (status {}):\nSTDOUT:\n{}\nSTDERR:\n{}",
                                job.name, out.status, stdout, stderr
                            ));
                        }
                        break;
                    }
                    if ptxas_v {
                        let mut combined = String::from_utf8_lossy(&out.stderr).into_owned();
                        if !out.stdout.is_empty() {
                            combined.push('\n');
                            combined.push_str(&String::from_utf8_lossy(&out.stdout));
                        }
                        ptxas_logs.lock().unwrap().push((job.name.clone(), combined));
                    }
                });
            }
        });

        if let Some(err) = failure.into_inner().unwrap() {
            panic!("{err}");
        }
        if ptxas_v {
            let mut logs = ptxas_logs.into_inner().unwrap();
            logs.sort_by(|a, b| a.0.cmp(&b.0));
            for (name, log) in logs {
                for line in log.lines() {
                    if line.contains("ptxas info")
                        || line.contains("registers")
                        || line.contains("stack frame")
                    {
                        println!("cargo:warning=[{name}] {line}");
                    }
                }
            }
        }

        if is_win {
            let lib_path = out_dir.join("lr_cuda.lib");
            let _ = fs::remove_file(&lib_path);
            let mut cmd = Command::new(&nvcc);
            cmd.arg("--lib");
            for job in &jobs {
                cmd.arg(&job.obj);
            }
            cmd.arg("-o").arg(&lib_path);
            let out = cmd
                .output()
                .expect("failed to execute nvcc --lib creating lr_cuda.lib");
            assert!(
                out.status.success(),
                "nvcc --lib failed creating lr_cuda.lib ({}):\nSTDOUT:\n{}\nSTDERR:\n{}",
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );

            let cuda_lib = cuda_root.join("lib").join("x64");
            println!("cargo:rustc-link-search=native={}", out_dir.display());
            println!("cargo:rustc-link-lib=static=lr_cuda");
            println!("cargo:rustc-link-search=native={}", cuda_lib.display());
            println!("cargo:rustc-link-lib=static=cudart_static");
        } else {
            let lib_path = out_dir.join("liblr_cuda.a");
            let _ = fs::remove_file(&lib_path);
            let mut cmd = Command::new("ar");
            cmd.arg("rcs").arg(&lib_path);
            for job in &jobs {
                cmd.arg(&job.obj);
            }
            let out = cmd.output().expect("failed to execute ar");
            assert!(
                out.status.success(),
                "ar failed creating liblr_cuda.a ({}):\nSTDOUT:\n{}\nSTDERR:\n{}",
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );

            let cuda_lib = cuda_root.join("lib64");
            println!("cargo:rustc-link-search=native={}", out_dir.display());
            println!("cargo:rustc-link-lib=static=lr_cuda");
            println!("cargo:rustc-link-search=native={}", cuda_lib.display());
            println!("cargo:rustc-link-lib=static=cudart_static");
            println!("cargo:rustc-link-lib=dylib=stdc++");
            println!("cargo:rustc-link-lib=dylib=dl");
            println!("cargo:rustc-link-lib=dylib=rt");
            println!("cargo:rustc-link-lib=dylib=pthread");
        }
    }

    #[cfg(all(target_os = "macos", not(feature = "cuda")))]
    {
        let out_dir = std::env::var("OUT_DIR").expect("OUT_DIR not set");
        let obj_path = format!("{out_dir}/metal_bridge.o");
        let lib_path = format!("{out_dir}/liblr_metal.a");

        let mut cmd = std::process::Command::new("clang");
        if target_arch == "x86_64" {
            cmd.args(["-arch", "x86_64"]);
        }
        let status = cmd
            .args([
                "-O3",
                "-fobjc-arc",
                "-Wall",
                "-Wextra",
                "-c",
                "metal/metal_bridge.m",
                "-o",
                &obj_path,
            ])
            .status()
            .expect("failed to execute clang for metal/metal_bridge.m");
        assert!(status.success(), "clang failed compiling metal/metal_bridge.m");

        let ar_status = std::process::Command::new("ar")
            .args(["rcs", &lib_path, &obj_path])
            .status()
            .expect("failed to execute ar");
        assert!(ar_status.success(), "ar failed creating liblr_metal.a");

        let hybrid_obj_path = format!("{out_dir}/hybrid_bridge.o");
        let hybrid_lib_path = format!("{out_dir}/liblr_hybrid_metal.a");
        let mut hcmd = std::process::Command::new("clang");
        if target_arch == "x86_64" {
            hcmd.args(["-arch", "x86_64"]);
        }
        let hstatus = hcmd
            .args([
                "-O3",
                "-fobjc-arc",
                "-Wall",
                "-Wextra",
                "-c",
                "metal/hybrid_bridge.m",
                "-o",
                &hybrid_obj_path,
            ])
            .status()
            .expect("failed to execute clang for metal/hybrid_bridge.m");
        assert!(hstatus.success(), "clang failed compiling metal/hybrid_bridge.m");

        let har_status = std::process::Command::new("ar")
            .args(["rcs", &hybrid_lib_path, &hybrid_obj_path])
            .status()
            .expect("failed to execute ar for liblr_hybrid_metal.a");
        assert!(har_status.success(), "ar failed creating liblr_hybrid_metal.a");

        println!("cargo:rustc-link-search=native={out_dir}");
        println!("cargo:rustc-link-lib=static=lr_metal");
        println!("cargo:rustc-link-lib=static=lr_hybrid_metal");
        println!("cargo:rustc-link-lib=framework=Metal");
        println!("cargo:rustc-link-lib=framework=Foundation");
    }
}
