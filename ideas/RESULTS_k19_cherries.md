# `k = 19` (`n = 18`, Track `G_deg2`) Band-1/2 Small-Prime Cherry Probe & Closures

**Track `G_deg2` Bound:** `B = 578.9772`, `D₀ = 232792560` (`baseLcm(18)`), Wave 11 PP `[125, 243, 361, 512]` (`pp_mult = 410400`).

## 1. Stage 1 Stratified Probe (`4/128` shards, `10T`)

| Prime `p` | `+nats` | Engine | Status | Done/4 | Mean Shard | Est. Full Tree |
|---:|---:|---|---|---:|---:|---:|
| `53` | `+3.97` | `lr_tree_pure` | `UNOBSTRUCTED_LOWER_BOUND` | 2/4 | `7.56s` | `> 16.1 min` |
| `71` | `+4.26` | `lr_tree_pure` | `ALL_TIMEOUT` | 0/4 | `15.03s` | `> 32.1 min` |
| `73` | `+4.29` | `lr_tree_pure` | `ALL_TIMEOUT` | 0/4 | `15.04s` | `> 32.1 min` |
| `79` | `+4.37` | `lr_tree_pure` | `ALL_TIMEOUT` | 0/4 | `15.06s` | `> 32.1 min` |
| `83` | `+4.42` | `lr_tree_pure` | `ALL_TIMEOUT` | 0/4 | `15.05s` | `> 32.1 min` |
| `89` | `+4.49` | `lr_tree_pure` | `ALL_TIMEOUT` | 0/4 | `15.04s` | `> 32.1 min` |
| `79` | `+4.37` | `lr_hybrid_gpu` | `UNOBSTRUCTED_LOWER_BOUND` | 3/4 | `10.04s` | `> 21.4 min` |
| `83` | `+4.42` | `lr_hybrid_gpu` | `UNOBSTRUCTED_LOWER_BOUND` | 3/4 | `5.02s` | `> 10.7 min` |
| `89` | `+4.49` | `lr_hybrid_gpu` | `UNOBSTRUCTED_LOWER_BOUND` | 3/4 | `8.38s` | `> 17.9 min` |

## 2. Stage 2 Full Closures & Scalar `1T --no-wgain` Parity

| Prime `p` | `+nats` | Engine | Verdict | Wall Time | `l1_covers` | 128-bit `l1_hash` | 2-Shard `1T` Parity |
|---:|---:|---|---|---:|---:|---|---|
| `31` | `+3.43` | `lr_tree_pure` | **`TIGHT`** | `19.96m` (`1197.5s`) | `740,681` | `cca93d63639882841d6ec6ba7816ff03` | **`2/2` MATCH** |

## 3. Updated `k = 19` Track `G_deg2` Budget (`lr-wbounds pick-primes`)

```
pick-primes k=19 B=578.9772 D_eff=95538066624000 (D=232792560 * pp_mult=410400) p_min=127 extras=[31, 37] exclude=[139, 229, 233] measured=0 model_scale=1.000e0
  Consecutive: count=94 p_max=691 log_n=582.8149 margin=+3.8377 cost=64932682.941 model
  Knapsack DP: count=94 p_max=701 log_n=582.8293 margin=+3.8521 cost=62672374.491 model (saves 3.48%)
  Dropped (p, p mod 19, model): [(691, 7, 6328923.869)]
  Added   (p, p mod 19, model): [(701, 17, 4068615.418)]
  verify_log_bound_cert_sub: PASS
  Primes: [31, 37, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 701]
```

