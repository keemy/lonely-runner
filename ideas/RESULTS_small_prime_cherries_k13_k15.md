# Small-Prime Cherry-Picking Sweep (`k = 13, 14, 15`, Track `G`)

**Script:** [`scripts/cherry_pick_k13_k15.py`](../scripts/cherry_pick_k13_k15.py) (`py_compile` PASS)  
**Machine-readable data:** [`ideas/lists/small_prime_cherries_k13_k15.json`](lists/small_prime_cherries_k13_k15.json)  
**Engines:** `lr_tree_pure` (30s cap, 8T) + Metal GPU `lr_hybrid --gpu` (20s cap), both using Wave 10 Lean-verified Concrete-`Q` schedules (`ConcreteQCertsK17` for `k = 13`, `ConcreteQCertsK12_16` for `k = 14, 15`).

---

## 1. Track `G` Impact Summary (`lr-wbounds pick-primes`, `12/12` `verify_log_bound_cert_sub: PASS`)

| `k` (`n`) | Track `G` `B_target` | Confirmed Cherries (`0` non-tight surv) | Extra Nats | `baseLcm` DP `p_max` (Model Speedup) | With Wave 11 PP Suite (`p_max`, Model Speedup) | Scalar `1T` Parity |
|---:|---:|---|---:|---|---|---:|
| **13** (`12`) | `216.5542` (`StagedCellsWSqrt13`) | **21 primes:** `17, 19, 23, 31, 37, 47, 61, 67, 71, 83, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149` | **`+89.30`** | `389 → 283` (**`7.07×`**) | `[169, 243, 512]`: `373 → 271` (**`8.23×`**) | `9/9` MATCH |
| **14** (`13`) | `263.9565` (`StagedCellsWSqrt14 G_deg2`) | **4 primes:** `19, 23, 41, 53` | **`+13.76`** | `401 → 389` (**`1.28×`**) | `[169, 243, 512]`: `419 → 373` (**`1.36×`**) | `4/4` MATCH |
| **15** (`14`) | `312.8515` (`StagedCellsWSqrt15 G_deg2`) | **12 primes:** `23, 29, 43, 59, 73, 89, 149, 157, 163, 167, 173, 179` | **`+53.73`** | `509 → 463` (**`2.18×`**) | `[243, 343, 512]`: `509 → 449` (**`2.32×`**) | `6/6` MATCH |

---

## 2. Complete Confirmed Closures (`37` Primes, `19/19` Scalar `1T --no-wgain` Parity MATCH)

### `k = 13` (`n = 12`, `Q₀ = 144`) — 21 Confirmed `TIGHT` Closures (`+89.30` nats)

| Prime `p` | Engine | Wall (s) | `l1_covers` | 128-bit `l1_hash` | `1T` Scalar Parity |
|---:|---|---:|---:|---|---|
| `17` | `lr_tree_pure` | `0.52` | `4,736` | `1337f084a33c9b23c3f5de0667cf8098` | MATCH (`3.89s`) |
| `19` | `lr_tree_pure` | `0.03` | `1,311` | `57f9e7c1cb646bdf7879f09384eac9b7` | MATCH (`0.18s`) |
| `23` | `lr_tree_pure` | `0.02` | `630` | `0b4ab7829aa64bdcf4566b1d8aa5a4cd` | MATCH (`0.09s`) |
| `31` | `lr_tree_pure` | `3.33` | `9` | `62fd1ad5a57442d90f693a8d2f65f321` | MATCH (`22.52s`) |
| `37` | `lr_tree_pure` | `0.39` | `11` | `a6bf6753f098d916cb89e90d29ba0f2d` | MATCH (`1.82s`) |
| `47` | `lr_tree_pure` | `3.39` | `261` | `5273b38782c8e5c7a116d2860aac5630` | — |
| `61` | `lr_tree_pure` | `3.19` | `1,933` | `55d9a902a3cf7a6dcbd67fa6dbecd4ff` | — |
| `67` | `lr_hybrid --gpu` | `6.99` | `10,002` | `22eaf60565b8ba55dd454fa4abb58a6d` | MATCH (`40.82s`) |
| `71` | `lr_tree_pure` | `5.83` | `16,518` | `446d420a71bb89583bfaa3d51a212194` | — |
| `83` | `lr_hybrid --gpu` | `14.71` | `64,733` | `309062c4a5f8234e60f8459635ac60ba` | — |
| `97` | `lr_hybrid --gpu` | `0.84` | `223,036` | `f7d7c91ce4bf01eca2eaf457ea6cabb1` | MATCH (`4.97s`) |
| `101` | `lr_hybrid --gpu` | `0.39` | `133,466` | `dedb2eb325b82bc4776bb120d87bbd88` | MATCH (`1.98s`) |
| `103` | `lr_hybrid --gpu` | `0.20` | `96,405` | `165ac05277af70f1d23bc92c4142cb55` | MATCH (`0.78s`) |
| `107` | `lr_hybrid --gpu` | `1.31` | `808,330` | `7c35e1762e155746340f73ccc49e5753` | — |
| `109` | `lr_hybrid --gpu` | `9.23` | `569,626` | `bdce576cc5c366dede9b170511106d41` | — |
| `113` | `lr_hybrid --gpu` | `0.26` | `380,432` | `38c4046766fb5b7b25d7e111e27fbdb6` | — |
| `127` | `lr_hybrid --gpu` | `0.16` | `262,291` | `7e7165fe2eb2d09dd846872f819c614e` | — |
| `131` | `lr_hybrid --gpu` | `0.88` | `2,272,254` | `885cadae1cb68ecaa8bf0dcbd05fa0bf` | — |
| `137` | `lr_hybrid --gpu` | `0.30` | `691,931` | `2bf1bf95db07a35ddda092f85b4963db` | — |
| `139` | `lr_hybrid --gpu` | `0.20` | `467,955` | `699651631c33a8c0ac7d991592a786c5` | — |
| `149` | `lr_hybrid --gpu` | `0.19` | `276,866` | `39af6e797cf580360e2d9a3a2fafee71` | — |

*Excluded on `k = 13`:* `29` (`surv=1024`), `41` (`surv=600`), `59` (`surv=68`), `43, 53, 73, 79, 89` (`TIMEOUT`).

### `k = 14` (`n = 13`) — 4 Confirmed `TIGHT` Closures (`+13.76` nats)

| Prime `p` | Engine | Wall (s) | `q0` | `l1_covers` | 128-bit `l1_hash` | `1T` Scalar Parity |
|---:|---|---:|---:|---:|---|---|
| `19` | `lr_tree_pure` | `1.06` | `304` | `7,986` | `3a1e1f1cf9e845b27db3a12c349e495b` | MATCH (`7.03s`) |
| `23` | `lr_tree_pure` | `0.23` | `368` | `6,713` | `fc92ff03ece570a6160d4edae46839eb` | MATCH (`1.41s`) |
| `41` | `lr_tree_pure` | `5.40` | `328` | `17` | `52311e69a4ab524a316bae114bb9144d` | MATCH (`19.64s`) |
| `53` | `lr_tree_pure` | `2.91` | `424` | `679` | `19782b63d1950557672af3675bff57a3` | MATCH (`18.01s`) |

*Excluded on `k = 14`:* `29` (`surv=1024`), `59` (`surv=216`), and `lr_hybrid --gpu` hit non-tight `SURVIVOR` on `67, 79, 83, 97, 103, 107, 109` (composite `k = 14 = 2·7` needs `c = 7` or deeper lifts for those mid-small primes); `17, 31, 37, 43, 47, 61, 71, 73, 89, 101, 113, 127` timed out at `20–30s`.

### `k = 15` (`n = 14`) — 12 Confirmed `TIGHT` Closures (`+53.73` nats)

| Prime `p` | Engine | Wall (s) | `l1_covers` | 128-bit `l1_hash` | `1T` Scalar Parity |
|---:|---|---:|---:|---|---|
| `23` | `lr_tree_pure` | `15.04` | `48,987` | `639385325f2fcf46d88a9f2d36333342` | — |
| `29` | `lr_tree_pure` | `0.01` | `148` | `36a2920c7523f8a43651298679b43699` | MATCH (`0.03s`) |
| `43` | `lr_tree_pure` | `12.19` | `17` | `9eba69b087be90f94bb767eb056e5b11` | — |
| `59` | `lr_tree_pure` | `4.21` | `1,583` | `169896d6f9b49f827c9a11b4bb4c6879` | MATCH (`25.80s`) |
| `73` | `lr_hybrid --gpu` | `16.59` | `16,052` | `6fb769d896716e52ad29071011ece3ed` | — |
| `89` | `lr_hybrid --gpu` | `1.63` | `121,569` | `2463b16d2b86b681a2e979ef60026103` | MATCH (`10.90s`) |
| `149` | `lr_hybrid --gpu` | `4.80` | `4,368,254` | `c1933c245f4a8fd323b28af223a702eb` | MATCH (`37.07s`) |
| `157` | `lr_hybrid --gpu` | `18.58` | `29,653,827` | `9559f13fa9e32abf277145faedc3cd7f` | — |
| `163` | `lr_hybrid --gpu` | `2.36` | `7,427,082` | `77285a3b3a053b38f20d432aae062d01` | MATCH (`28.06s`) |
| `167` | `lr_hybrid --gpu` | `12.59` | `33,158,026` | `e0a67334bd4a36958c5b9498f76e9e9d` | — |
| `173` | `lr_hybrid --gpu` | `2.84` | `7,808,885` | `67cc3f5b39649c82718b07b13712a218` | MATCH (`51.72s`) |
| `179` | `lr_hybrid --gpu` | `1.22` | `2,140,074` | `ca99b146e1c3aa694473603e18b9c3c8` | — |

*Excluded on `k = 15`:* `17` (`surv=1024`), `19` (`surv=25`), `31` (`surv=1024`), `47` (`surv=8`), and `37, 41, 53, 61, 67, 71, 79, 83, 97..139, 151, 181` (`TIMEOUT` at `20–30s`).
