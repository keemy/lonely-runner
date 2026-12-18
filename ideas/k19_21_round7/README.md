# Round 7 replay

Run from the repository root at revision `61e60f0`. Use the project's Rust toolchain, release builds of lr-genum and lr-n2-synth, Python 3, and an existing Lake build with FastGenum and the sieve tables. The timings were collected on macOS with other jobs running. The default shell there supports `tail -r` in held.sh. No script modifies production sources. Keep the experiment outputs in their own temporary directory.

## Quick checks

```sh
r=ideas/k19_21_round7
d=$(mktemp -d)
export PYTHONDONTWRITEBYTECODE=1
python3 "$r/audit.py"
python3 "$r/summary.py" "$r/held.log"
python3 "$r/summary.py" "$r/static.log"
python3 "$r/compare.py" "$r/transfer.csv"
python3 "$r/compare.py" "$r/flat.csv"
python3 "$r/score.py" "$r"/depth-*.csv
lake env lean "$r/Lists.lean"
sh "$r/combined.sh" "$d"
```

## Fifth-row calculations

These calls rebuild the Rust generator from the checked-out genum source, replace its two ratio comparisons locally and run the Lean numeric checks. The CSV in each output directory has the same columns as charges.csv. The first group supplies the 549 pilot and the n = 19 support-nine checks. The remaining groups supply the 368 pilot. These are calculations on orbit representatives. The generalized soundness lemma still needs to be proved.

```sh
sh "$r/corecheck.sh" "$d/ref" "$r"/orbits/g18-1[3-8].json "$r/orbits/g19-9.json"
sh "$r/corecheck.sh" "$d/q9" "$r/low/g18-9.json"
sh "$r/corecheck.sh" "$d/q10" "$r/low/g18-10.json"
sh "$r/corecheck.sh" "$d/mid" "$r"/low/g18-1[1-3].json
sh "$r/corecheck.sh" "$d/high" "$r"/low/g18-1[4-8].json
python3 "$r/signed.py" "$d/q9" "$d/q10" "$d/mid" "$d/high"
sh "$r/overflow.sh" "$d"
```

To regenerate enumeration data, the filenames use **n** = k − 1. Supply the requested support ranges directly. `enum.sh` always uses three threads and the full canonical profile list. The large direct SOS strings are omitted from support-eight summaries. To regenerate and check them, use the raw JSON, never the summary.

```sh
sh "$r/enum.sh" "$d/enum" 20-{10..20} 19-{9..19}
GMIN=550 sh "$r/enum.sh" "$d/wide" 18-{9..18}
GMIN=200 sh "$r/enum.sh" "$d/deep" 19-{8..19}
GMIN=350 sh "$r/enum.sh" "$d/low" 18-8 18-9 18-{12..18}
GMIN=369 sh "$r/enum.sh" "$d/low" 18-10 18-11
python3 "$r/a8.py" "$d/low/g18-8.json" "$d/direct" > "$d/a8-summary.json"
lake env lean "$d/direct/Direct.lean"
```

## Regions

The scripts below emit and check single regions only. The filename encodes the prior, goal, boost flag, fine-grid flag, last-round flag and zero-based region number. The main override experiment targets are in the scripts. The Lean check scripts must be paired with the indicated cap tables. Never infer validity of a different table just because a certificate passes synthesis.

```sh
sh "$r/wall.sh" "$d/wall" 535 534 533 532 531 530 529.45
sh "$r/wcheck.sh" "$d"/wall/535-699-1[01]
T19=533 sh "$r/conditional.sh" "$d/at533" 19-549
TABLE=Wide sh "$r/wcheck.sh" "$d"/at533/19-549/1[01]
sh "$r/diagnose.sh" "$d"
BIN="$d/dbg" sh "$r/low.sh" "$d/low19"
TABLE=Low sh "$r/wcheck.sh" "$d"/low19/368-1[01]
sh "$r/end19.sh" "$d/f19" 530:529.45:0:1:1:11 530:529.45:0:1:1:12 655:618:1:0:0:9 655:618:1:0:0:12
CUT=349 sh "$r/end19.sh" "$d/lower" 530:529.45:0:1:1:11
A8=334 CUT=349 sh "$r/end19.sh" "$d/smaller" 530:529.45:0:1:1:11
sh "$r/boost.sh" "$d/h" 21_860:800:1:0:0:10 21_860:800:1:0:0:11 20_775:745:1:0:0:10 20_775:745:1:0:0:11
sh "$r/check.sh" "$d"/h/21_*-cap
sh "$r/end.sh" "$d/terminal" 20_615:614.95:0:1:1:11 21_709:708.88:0:1:1:11
sh "$r/check.sh" "$d/terminal/20_615:614.95:0:1:1:11"
STEPS=16 SIG=7 sh "$r/end.sh" "$d/precise21" 21_709:708.88:0:1:1:11
sh "$r/check.sh" "$d/precise21/21_709:708.88:0:1:1:11"
T20=618.09 sh "$r/switch.sh" "$d/soft" 20_775:745:1:0:0:10 20_775:745:1:0:0:11 20_619:618.09:0:1:1:11
sh "$r/check.sh" "$d"/soft/20_775*1[01] "$d/soft/20_619:618.09:0:1:1:11"
BIN="$d/dbg" sh "$r/bridge.sh" "$d/bridge"
BIN="$d/dbg" sh "$r/conditional.sh" "$d/deep-test" 20-199
```

## CPU runs

The CPU patches disable Metal in temporary copies only. The `bench` build uses the Round 6 measurement harness. The small saved root lists are inputs to transfer.sh and three.sh. Their first-lift or tree timings do not include Phase 1. To recollect with the instrumented Phase 1 generator use `sh "$r/cross.sh" "$d"` separately. The cover search sampler deliberately explores one prefix only. Its resulting verdicts cannot be used as certified shard results.

```sh
sh "$r/held.sh" "$d" pair pair-sym pair-sym-look > "$d/held.log"
sh "$r/held.sh" "$d" pair pair-static > "$d/static.log"
sh "$r/flat.sh" "$d" > "$d/flat.csv"
sh "$r/transfer.sh" "$d" > "$d/transfer.csv"
sh "$r/three.sh" "$d" > "$d/full3.csv"
sh "$r/build.sh" "$d"
sh "$r/pilot.sh" "$d"
sh "$r/hold.sh" "$d"
sh "$r/depth.sh" "$d"
sh "$r/control.sh" "$d"
```

For the all-349 stress test, repeat the two enumerations at the lower cutoff and check their four-row cores with the extra terms. The threshold 334 for support 8 in the last diagnostic uses the next determinant below 350 in the raw enumeration.

```sh
GMIN=350 sh "$r/enum.sh" "$d/low350" 18-10 18-11
sh "$r/corecheck.sh" "$d/supplement" "$r"/low350/g18-1[01].json
tools/genum/target/release/lr-genum cell --n 18 --r 5 --a 8 --gmin 240 --threads 2
CUT=349 STEPS=14 SIG=6 sh "$r/end19.sh" "$d/frac" 529.55:529.45:0:1:1:11 529.55:529.45:0:1:1:12
GOAL=533 sh "$r/end19.sh" "$d/mid19" 534:533:0:1:1:11 534:533:0:1:1:12
sh "$r/region.sh" "$d/control21" 21 708.88 709:708.88:0:1:1:11 --ge 3:1/1000,3:1/200,4:1/100
lake env lean "$d/control21/TestRegion.lean"
```

The joint support-eight and support-nine test uses the largest remaining raw value on 8 and charges every orbit above 329 on 9.

```sh
GMIN=330 sh "$r/enum.sh" "$d/joint" 18-9
sh "$r/corecheck.sh" "$d/qa9" "$r/joint/g18-9.json"
A8=334 A9=329 CUT=349 sh "$r/end19.sh" "$d/jointlast" 530:529.45:0:1:1:11
```

The exploratory full tree on the hardest k = 19 root was stopped manually. It can take longer than the short benchmarks above. Use an external time limit if repeating it.

```sh
sh "$r/hbuild.sh" "$d" best pair static tail bench
"$d/best" 229 1 15 "$r/inputs/f3-18-229-0"
```
