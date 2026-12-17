#!/bin/sh
set -eu
r=ideas/k19_21_round5
d=$1
python3 "$r/hybrid.py" "$d"
for name in stock hash both; do
  rustc --edition=2024 -Awarnings -O -C panic=abort "$d/$name.rs" -o "$d/$name"
done
rustc --edition=2024 -Awarnings -O --test "$d/both.rs" -o "$d/tests"
"$d/tests" --test-threads=1 test_units_only_semiprime_brute_force_parity test_u19_base_orbit_and_census_closure test_k18_to_k21_tight_orbit_and_q0_parity test_dyadic_doubling_shard_parity_vs_old_q0
