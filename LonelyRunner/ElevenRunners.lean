module

public import LonelyRunner.TenRunners
public import LonelyRunner.Sieve.ExtAssemblyEleven
public import LonelyRunner.Sieve.ElevenCert
public import LonelyRunner.ElevenRunners.P031
public import LonelyRunner.ElevenRunners.P043
public import LonelyRunner.ElevenRunners.P053
public import LonelyRunner.ElevenRunners.P097
public import LonelyRunner.ElevenRunners.P103
public import LonelyRunner.ElevenRunners.P107
public import LonelyRunner.ElevenRunners.P109
public import LonelyRunner.ElevenRunners.P127
public import LonelyRunner.ElevenRunners.P131
public import LonelyRunner.ElevenRunners.P137
public import LonelyRunner.ElevenRunners.P139
public import LonelyRunner.ElevenRunners.P149
public import LonelyRunner.ElevenRunners.P151
public import LonelyRunner.ElevenRunners.P157
public import LonelyRunner.ElevenRunners.P163
public import LonelyRunner.ElevenRunners.P167
public import LonelyRunner.ElevenRunners.P173
public import LonelyRunner.ElevenRunners.P179
public import LonelyRunner.ElevenRunners.P181
public import LonelyRunner.ElevenRunners.P191
public import LonelyRunner.ElevenRunners.P193
public import LonelyRunner.ElevenRunners.P197
public import LonelyRunner.ElevenRunners.P199
public import LonelyRunner.ElevenRunners.P211
public import LonelyRunner.ElevenRunners.P223
public import LonelyRunner.ElevenRunners.P227
public import LonelyRunner.ElevenRunners.P229
public import LonelyRunner.ElevenRunners.P233
public import LonelyRunner.ElevenRunners.P239
public import LonelyRunner.ElevenRunners.P241
public import LonelyRunner.ElevenRunners.P251
public import LonelyRunner.ElevenRunners.P263

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 11` runners (`n = 10` moving, gap `1/11`)

`primesTenB` is `primesTenFast` with `19` swapped for `263`. Small primes use
`fastCoverChainSearch` on `[2,2,2,2,11]` (`ell = 176`). Primes `> 110` reuse
finished `fastTightOrbitChainSearch` shards (`ell = 16`, skip `×11`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_ten : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_nine m hlt
  · exact lonelyRunnerPosInt_nine

set_option maxRecDepth 2048 in
theorem prime_of_mem_primesTenB {p : ℕ} (hp : p ∈ primesTenB) : Nat.Prime p := by
  simp [primesTenB] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

set_option maxRecDepth 2048 in
theorem dvd_speedProd_of_mem_primesTenB {p : ℕ} (hp : p ∈ primesTenB)
    (v : Fin 10 → ℕ) (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  have hpr := prime_of_mem_primesTenB hp
  simp [primesTenB] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_31) hinj hpos hce
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_43) hinj hpos hce
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_53) hinj hpos hce
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_97) hinj hpos hce
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_103) hinj hpos hce
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_107) hinj hpos hce
  · exact dvd_speedProd_eleven_of_cover_tenEleven hpr (by omega) (by omega) posInt_lt_ten
      (by simpa [stepsTenEleven] using fastCover_ten_109) hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_127 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_131 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_137 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_139 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_149 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_151 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_157 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_163 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_167 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_173 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_179 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_181 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_191 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_193 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_197 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_199 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_211 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_223 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_227 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_229 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_233 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_239 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_241 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_251 hinj hpos hce
  · exact dvd_speedProd_eleven_of_tight_search_ten hpr (by omega) posInt_lt_ten
      fastOrbit_ten_263 hinj hpos hce

/-- **Ten moving runners, integer speeds, gap `1/11`.** -/
theorem lonelyRunnerPosInt_ten : LonelyRunnerPosInt 10 ((1 : ℝ) / ((10 : ℕ) + 1)) :=
  posInt_ten_of_primeDivs_b posInt_lt_ten fun _ hp =>
    dvd_speedProd_of_mem_primesTenB hp

/-- **Lonely Runner Conjecture for `k = 11` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_eleven : LonelyRunnerConjecture 11 := by
  apply lonelyRunnerConjecture_of_posInt 10
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_ten m hlt
  · exact lonelyRunnerPosInt_ten

theorem lonelyRunnerConjecture_le_eleven {k : ℕ} (hk : k ≤ 11) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_ten (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_eleven

end LonelyRunner
