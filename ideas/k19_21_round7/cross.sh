#!/bin/sh
set -eu
d=$1
mkdir -p "$d"
sed -e 's/macos/metal_off/g' -e '/self.stats.cover_nodes += 1;/a\
        if self.stats.tree_covers >= 5000 || self.stats.l1_covers >= 400000 { std::process::exit(0); }
' -e '/self.stats.tree_covers += 1;/a\
                        println!("{:?}", \&sorted[..len]);
' -e '/let phase1_ms = t0.elapsed()/a\
    std::process::exit(0);
' tools/solver/src/bin/lr_hybrid.rs > "$d/collect.rs"
rustc --edition=2024 -Awarnings -O "$d/collect.rs" -o "$d/collect"
for np in 19-239 20-239 19-269 20-281 18-229 19-211 20-211;do
 n=${np%-*};p=${np#*-}
 for i in 0 37 87;do
    "$d/collect" "$n" "$p" --threads 1 --timeout-ms 4000 --shard "$i/100000" > "$d/c-$np-$i" 2>/dev/null
    awk -F, '{s[NF]++}END{for(k in s)print FILENAME,k,s[k]}' "$d/c-$np-$i"
 done
done
