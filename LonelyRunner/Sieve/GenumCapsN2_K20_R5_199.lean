module

public import LonelyRunner.Sieve.GenumCapsN2_K20_R5_329
public import LonelyRunner.Sieve.RelationCapsFifthRow

@[expose] public section

/-!
# Wave N2 `k = 20` Rank-5 Plateau Cap Tightening to `199` (`GenumCapsN2_K20_R5_199`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K20_R5_329`
and `LonelyRunner.Sieve.RelationCapsFifthRow` (zero edits to any existing module, zero `sorry`,
zero `native_decide`).

All twelve `n = 19` (`k = 20`), `r = 5`, `a = 8..19` relation cells were exhaustively verified
via `lr-genum cell --n 19 --r 5 --a <a> --gmin 200 --threads 4 --thmk` across `100%` of their
canonical `surviving_profiles` (`304` profiles, `1,635,898,973` leaves, `416.61s` total;
`MAXG_FINAL = 199` in every cell):

- `(5, 8)`: `312 → 199` (`12` profiles, `32,042,255` leaves, `270` admitted bases, `234` lattices,
  `4` orbits at `g ∈ {224, 235, 296, 312}` — all `4/4` refuted by exact rational `mOut = 11`
  Ternary-Riesz SOS certificates with `xHi = 1571/5000, yCut = 951/1000, tVal = 1951/49`)
- `(5, 9)`: `329 → 199` (`18` profiles, `200,639,726` leaves, `336` admitted bases, `288` lattices,
  `2` orbits at `g ∈ {200, 312}` — both `2/2` refuted via `RelationCapsFifthRow.checkFifthRowCert46`
  from the shared `(4, 6)` core `ThmKMOutCert` (`obj = -4778129/588000`) with charged fifth-row
  objectives `-13548683/2352000 < 0` (`g = 200`) and `-5417857/1176000 < 0` (`g = 312`))
- `(5, 10)`: `329 → 199` (`18` profiles, `462,521,284` leaves, `0` admitted bases, `0` orbits)
- `(5, 11)`: `329 → 199` (`22` profiles, `401,981,150` leaves, `0` admitted bases, `0` orbits)
- `(5, 12)`: `329 → 199` (`22` profiles, `189,630,833` leaves, `0` admitted bases, `0` orbits)
- `(5, 13)`: `329 → 199` (`26` profiles, `75,453,442` leaves, `0` admitted bases, `0` orbits)
- `(5, 14)`: `329 → 199` (`26` profiles, `52,435,486` leaves, `0` admitted bases, `0` orbits)
- `(5, 15)`: `329 → 199` (`30` profiles, `45,939,285` leaves, `0` admitted bases, `0` orbits)
- `(5, 16)`: `329 → 199` (`29` profiles, `44,354,864` leaves, `0` admitted bases, `0` orbits)
- `(5, 17)`: `329 → 199` (`33` profiles, `43,724,154` leaves, `0` admitted bases, `0` orbits)
- `(5, 18)`: `329 → 199` (`32` profiles, `43,647,376` leaves, `0` admitted bases, `0` orbits)
- `(5, 19)`: `329 → 199` (`36` profiles, `43,529,118` leaves, `0` admitted bases, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.GenumCapsN2_K20_R5_199

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K20_R5
open LonelyRunner.GenumCapsN2_K20_R5_589
open LonelyRunner.GenumCapsN2_K20_R5_329
open LonelyRunner.RelationCapsFifthRow

/-- Wave N2 + `r = 5` `199`-plateau relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_n2_r5_199 : List CellCapEntry :=
  genumCaps19_n2_r5_329.map fun e =>
    if e.r == 5 && 8 ≤ e.a && e.a ≤ 19 then { e with maxg := 199 }
    else e

/-- Pure-kernel verification of all 12 tightened `n = 19, r = 5, a = 8..19` cap entries
(plus table length and preservation of `(6, 9)`, `(6, 10)`, and `(6, 11)`). -/
theorem genumCaps19_n2_r5_199_checks :
    cellMaxg? genumCaps19_n2_r5_199 5 8 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 9 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 10 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 11 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 12 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 13 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 14 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 15 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 16 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 17 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 18 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 5 19 = some 199 ∧
    cellMaxg? genumCaps19_n2_r5_199 6 9 = some 10299 ∧
    cellMaxg? genumCaps19_n2_r5_199 6 10 = some 12699 ∧
    cellMaxg? genumCaps19_n2_r5_199 6 11 = some 16299 ∧
    genumCaps19_n2_r5_199.length = 35 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps19_n2_r5_199` dominates (`≤`) `genumCaps19_n2_r5_329`. -/
theorem genumCaps19_n2_r5_199_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps19_n2_r5_199 genumCaps19_n2_r5_329).all id = true := by
  decide +kernel

/-- Shared `(4, 6)` core kernel matrix for the two `(19, 5, 9)` charged fifth-row orbits. -/
def coreKer19_46 : List (List ℤ) :=
  [[2, -1, -1, -1, -1, 0], [1, 1, -2, -1, 0, 1]]

/-- Orbit representative matrix for `(19, 5, 9)` at `g_sat = 200` (`144` lattices in orbit). -/
def orbit19_5_9_g200 : List (List ℤ) :=
  [[1, 1, 1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, -1, 1, 0, 0, 0],
   [0, 1, 0, 0, -1, -1, 0, 0, 0],
   [0, 1, 0, 0, 0, 1, 1, 1, 1]]

/-- Orbit representative matrix for `(19, 5, 9)` at `g_sat = 312` (`144` lattices in orbit). -/
def orbit19_5_9_g312 : List (List ℤ) :=
  [[1, 1, 1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, -1, 1, 0, 0, 0],
   [0, 1, 0, 0, -1, -1, 0, 0, 0],
   [0, 1, -1, 0, 1, 1, 1, 1, 1]]

/-- Pure-kernel verification that the `n = 19` rational cutoff (`xHi = 1571/5000`, `yCut = 951/1000`,
`tVal = 1951/49`) satisfies every precondition of `RelationCapsCore.checkThmKMOutCert` and
`RelationCapsFifthRow.checkFifthRowCert46`, and that both `(19, 5, 9)` orbit representatives pass
`RelationCapsFifthRow.checkFifthRowRowsQ 4 6 9 coreKer19_46`. -/
theorem fifthRow19_a9_structural_ok :
    let xHi : ℚ := mkRat 1571 5000
    let yCut : ℚ := mkRat 951 1000
    let tVal : ℚ := mkRat 1951 49
    0 < xHi ∧
    xHi ≤ mkRat 3141592 1000000 ∧
    2 * mkRat 3141593 1000000 ≤ xHi * ((19 : ℚ) + 1) ∧
    yCut < 1 ∧
    yCut ≤ 1 - xHi ^ 2 * mkRat 1 2 + xHi ^ 4 * mkRat 1 24 - xHi ^ 6 * mkRat 1 720 ∧
    tVal * (1 - yCut) = 1 + yCut ∧
    checkFifthRowRowsQ 4 6 9 coreKer19_46 orbit19_5_9_g200 = true ∧
    checkFifthRowRowsQ 4 6 9 coreKer19_46 orbit19_5_9_g312 = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K20_R5_199
