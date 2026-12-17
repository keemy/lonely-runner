# Use Rust, Never Python, for Anything Over 1 Minute

Never write or run Python scripts for compute-bound work expected to take longer than **1 minute** (certificate synthesis, interval/grid search, sieving, enumeration, heavy parsing/packing, or repeated hot loops):

- **Hard threshold (`> 1 min` → Rust):** If a script or search will run longer than ~60 seconds, implement and run it as a compiled **Rust** binary (`cargo build --release` or `rustc -O`) from the start — do NOT prototype-and-run multi-minute or multi-hour Python loops.
- **Python is glue-only (`< 10s`):** Restrict Python strictly to short orchestration, SQLite queries, CLI/pre-flight wrappers, and lightweight formatting that finish in a few seconds.
- **No slow Python synthesis:** Always use compiled Rust tools (`tools/n2synth`, `tools/solver`, `tools/wbounds`, `tools/genum`, `scripts/pack_n2_certs.rs`) rather than running `scripts/emit_n2_delta_k18_21.py` or new Python search drivers for multi-minute runs.
