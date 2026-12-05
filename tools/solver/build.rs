fn main() {
    println!("cargo:rerun-if-changed=metal/metal_bridge.m");
    println!("cargo:rerun-if-changed=metal/cover_dfs.metal");

    #[cfg(target_os = "macos")]
    {
        let out_dir = std::env::var("OUT_DIR").expect("OUT_DIR not set");
        let obj_path = format!("{out_dir}/metal_bridge.o");
        let lib_path = format!("{out_dir}/liblr_metal.a");

        let status = std::process::Command::new("clang")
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

        println!("cargo:rustc-link-search=native={out_dir}");
        println!("cargo:rustc-link-lib=static=lr_metal");
        println!("cargo:rustc-link-lib=framework=Metal");
        println!("cargo:rustc-link-lib=framework=Foundation");
    }
}
