# `lr-solver` — Multithreaded Lonely Runner Sieve Solver & Certificate Generator

Zero-dependency Rust solver (compiled with `opt-level = 3`, fat LTO, `target-cpu = native`) matching the exact mathematical definitions of `LonelyRunner/Sieve/{CoverChecker,CompositeElim,CertChecker}.lean`.

## Build

```bash
~/.cargo/bin/cargo build --release --manifest-path tools/solver/Cargo.toml
```

Binary path: `tools/solver/target/release/lr-solver`.

## Subcommands

### 1. Solve a single prime (`I_ext` or ordinary `I`)
```bash
lr-solver solve <n> <p> <steps> [--no-ext] [--threads T] [--max-survivors M] [--timeout-ms MS]
```
- `n`: number of **moving** runners (Lean `LonelyRunnerConjecture (n + 1)`).
- `steps`: comma-separated lifting factors, e.g. `2,2,2`, `3,3`, `2,2,2,7`, `2,2,3`.
- Default mode is `I_ext` (includes Allikvere Lemma 4.6 `hasFewExceptionPrime` pruning); pass `--no-ext` for ordinary `I(n, ell, p)`.

### 2. CRT-factored lifting (`CompositeElim.crt_lift_factors_extImproper`)
```bash
lr-solver crt <n> <p> <steps1> <steps2> [--no-ext] [--threads T]
```
Factors `ell = f1 * f2` (coprime), intersects canonical folded mod-`p` survivors from `f1` and `f2`, and lifts only the intersection.

### 3. Prime-set survey (`k = 10, 11, 12, ...`)
```bash
lr-solver survey <n> [--min-p P1] [--max-p P2] [--chains "2,2;3,3;2,2,2;..."] [--no-ext] [--timeout-ms MS] [--threads T]
```
Sweeps primes in `[P1, P2]`, finds the cheapest empty chain per prime, and picks a minimum-time prime set exceeding the certified ellipsoid + `C1` bound `log B(n)`.

### 4. Generate & verify Lean / `LRC1` bytecode certificates
```bash
lr-solver cert <n> <p> <steps> [--no-ext] [--hybrid-auto] [--format lean|bin] [--out FILE] [--threads T]
lr-solver verify <cert.lrc1>
```
- `--format lean` emits a `CoverCert` term compatible 1-to-1 with `LonelyRunner.Sieve.CertChecker.verifyCert`.
- `--format bin` emits the compact `LRC1` binary bytecode format designed for `FastCertChecker.lean` (Block K1).
- `--hybrid-auto` emits `.liftAuto` leaves wherever ordinary `CoverChecker.fastLiftChain` closes a subtree, keeping certificates compact while retaining explicit `.fewExcept` / `.liftSplit` / `.witness` / `.gcdFail` where needed.
- Every generated certificate is independently self-verified before writing.

### 5. Reference benchmark (`k = 7, 8, 9`)
```bash
lr-solver bench [k7|k8|k9|all] [--threads T]
```
