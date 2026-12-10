//! lr-wbounds: Fast exact-rational W-sliced R++, SchurShapeW, RelationCaps, and StagedCellsW builder & verifier.
//!
//! Zero external crates (`std` only). MIT attribution: David H. Silver (`Zenodo 10.5281/zenodo.24822932`).

mod bigint;
mod json;
mod metric;
mod rpp_w;
mod sc_caps;
mod schur_w;
mod staged_lin;
mod staged_w;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: lr-wbounds <rpp-w|schur-w|sc-caps|build-w|build-w-low|verify-w|pick-primes> [options]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "rpp-w" => rpp_w::run_cli(&args[2..]),
        "schur-w" => schur_w::run_cli(&args[2..]),
        "sc-caps" => sc_caps::run_cli(&args[2..]),
        "build-w" => staged_w::run_cli_build(&args[2..], false),
        "build-w-low" => staged_w::run_cli_build(&args[2..], true),
        "verify-w" => staged_w::run_cli_verify(&args[2..]),
        "pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),
        other => {
            eprintln!("Unknown subcommand '{}'", other);
            std::process::exit(1);
        }
    }
}
