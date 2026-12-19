import LonelyRunner.Sieve.StagedCellsN2Delta18
import LonelyRunner.Sieve.StagedCellsN2Delta19
import LonelyRunner.Sieve.StagedCellsN2Delta20
import LonelyRunner.Sieve.StagedCellsN2Delta21
import LonelyRunner.Sieve.SemiprimeDisjunction

/-!
# Pre-Flight Planned Prime Certificates (`k = 18..21`)

Directly type-checks our live / planned `k = 18..21` prime sets (and both branches of the
`k = 21` `23 * 29 = 667` semiprime disjunction via `SemiprimeDisjunction.primeCert_of_prod_le`)
against the actual `StagedCellsN2Delta{18..21}` endpoint theorems.
-/

namespace LonelyRunner.PlannedCerts

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

set_option maxRecDepth 200000

/-! ## k = 18 LIVE exact fleet set (`77` primes, `B = 466.50`, `D = 12252240`) -/

def k18_live_primes : List ℕ := [23, 29, 31, 53, 67, 71, 179, 197, 211, 227, 233, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 619, 641, 643, 647, 661, 677, 683, 701]
def k18_live_cert : W17QuarticPrimeCert :=
  ⟨12252240, (933 / 2), k18_live_primes, 467, 500, 1, 1000, 40016151640954318474655057932797858747540316317381890510061155061811047136389914273390564726968963302476215362107697434190209173785385072014100544341005453438432304010291899910246737264644314303825784240⟩

theorem k18_live_cert_ok : k18_live_cert.check = true := by native_decide

theorem k18_live_endpoint
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k18_live_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  StagedCellsN2Delta18.lonelyRunnerPosInt_N2_17_of_primeCert
    hprev hgen k18_live_cert rfl le_rfl k18_live_cert_ok hD hq

/-! ## k = 19 planned swapped-tail set (`90` primes, `p_max = 661`, `B = 532.90`, `D = 232792560`, `-3.00` nats below `535.90`) -/

def k19_planned_primes : List ℕ := [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 617, 619, 641, 643, 659, 661]
def k19_planned_cert : W17QuarticPrimeCert :=
  ⟨232792560, (5329 / 10), k19_planned_primes, 533, 100, 1, 1000, 57610618922202229739939655375050513515372317292985925243344750059115196231553969230062969116358559815114950583316130598914055794459079506820735964366982700510703176956273127434506548125043259036456222710856100310376466242922663289040⟩

theorem k19_planned_cert_ok : k19_planned_cert.check = true := by native_decide

theorem k19_planned_endpoint
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_532.genumCaps18_n2_532)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k19_planned_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19.lonelyRunnerPosInt_N2_18_of_primeCert
    hprev hgen k19_planned_cert rfl le_rfl k19_planned_cert_ok hD hq

/-! ## k = 19 planned `D_512` set (`89` primes, `p_max = 659` — retires `p = 661` via already-closed `512 = 2^9`, `B = 532.90`, `D = 7449361920`) -/

def k19_d512_primes : List ℕ := [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 617, 619, 641, 643, 659]
def k19_d512_cert : W17QuarticPrimeCert :=
  ⟨7449361920, (5329 / 10), k19_d512_primes, 533, 100, 1, 1000, 2789016347217051969255777567324684466704862561838955533717143724495743236625910764541626341487857661246109559252823266513237194285462245413409305385390993065571106902572980450687155128595135081946443459527072934844246474695197012480⟩

theorem k19_d512_cert_ok : k19_d512_cert.check = true := by native_decide

theorem k19_d512_endpoint
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 7449361920 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k19_d512_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19.lonelyRunnerPosInt_N2_18_of_primeCert_d512
    hprev hgen k19_d512_cert rfl le_rfl k19_d512_cert_ok hD hq

/-- Wave N3 `k = 19` `D_512` endpoint (`B = 532.00`, `-0.90` nats below `532.90`, `90` chunks). -/
theorem k19_n3_532_d512_endpoint
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 7449361920 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k19_d512_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19.lonelyRunnerPosInt_N3_18_of_primeCert_d512
    hprev hgen k19_d512_cert rfl
    (by norm_num [StagedCellsN3Delta19_n3_532_d512.B_target_n3_18, k19_d512_cert])
    k19_d512_cert_ok hD hq

/-! ## k = 20 planned sets (`B = 611.50`): `103p` via `529 = 23^2` (`p_max = 709`, retires `719`!) + pure-prime `103p` (`p_max = 719`, no `529`) -/

def k20_planned_primes : List ℕ := [23, 29, 31, 37, 59, 73, 79, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 709]
def k20_planned_cert : W17QuarticPrimeCert :=
  ⟨232792560, (1223 / 2), k20_planned_primes, 612, 500, 1, 1000, 37746749319940697084078782058267570382408973519620716417333326819590750496561740822622379456216836583239226463521148168363112210871750291434313422161714989857692399501236126591342658221788828495574889642943155186647068277181465811538285822967442649032384922705858160⟩

theorem k20_planned_cert_ok : k20_planned_cert.check = true := by native_decide

theorem k20_planned_endpoint
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k20_planned_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20.lonelyRunnerPosInt_N2_19_of_primeCert
    hprev hgen k20_planned_cert rfl le_rfl k20_planned_cert_ok hD hq

/-- Wave N3 `k = 20` pure `D_0` endpoint (`B = 611.00`, `-0.50` nats below `611.50`, `122` chunks). -/
theorem k20_n3_611_endpoint
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k20_planned_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20.lonelyRunnerPosInt_N3_19_of_primeCert
    hprev hgen k20_planned_cert rfl
    (by norm_num [StagedCellsN3Delta20_n3_611.B_target_n3_19, k20_planned_cert])
    k20_planned_cert_ok hD hq

def k20_pure_primes : List ℕ := [29, 31, 37, 59, 73, 79, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 709, 719]
def k20_pure_cert : W17QuarticPrimeCert :=
  ⟨232792560, (12299 / 20), k20_pure_primes, 615, 50, 1, 1000, 1179996207001624400150114969560625352389219650461186743654898347099380417696864854411543079522604587102130601185726327524046855635512541719185710892794481639464384140929946739964146576585485551666015028403309938226054003969281474717218587248417011506708033018500522480⟩

theorem k20_pure_cert_ok : k20_pure_cert.check = true := by native_decide

theorem k20_pure_endpoint
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k20_pure_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20.lonelyRunnerPosInt_N2_19_of_primeCert
    hprev hgen k20_pure_cert rfl (by norm_num [StagedCellsN2Delta20.B_target_n2_19, StagedCellsN2Delta20_611.B_target_n2_19, k20_pure_cert]) k20_pure_cert_ok hD hq

/-! ## k = 21 planned set (`B = 705.25`) + `23 * 29 = 667` semiprime disjunction (retires `829`, `p_max = 827`, both branches verified!) -/

def k21_base_primes : List ℕ := [31, 37, 41, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 827]
def k21_min_primes : List ℕ := [23, 31, 37, 41, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 827]
def k21_min_cert : W17QuarticPrimeCert :=
  ⟨232792560, (2821 / 4), k21_min_primes, 706, 750, 1, 1000, 2024492838581322290399542156656872134385926305398209716678249850624229014965288594473105574783419819620004557313596031850245976787875168818710065847772144941507504140082934596729750723460789736127661692130834524640795029106270304734835861162591520379688466573641598482911329610000223296848544522301936819120⟩

theorem k21_min_cert_ok : k21_min_cert.check = true := by native_decide

def k21_branch29_primes : List ℕ := (29 :: k21_base_primes).mergeSort (· ≤ ·)

def k21_branch29_cert : W17QuarticPrimeCert :=
  ⟨k21_min_cert.D, k21_min_cert.B_cert, k21_branch29_primes,
   k21_min_cert.m_c, k21_min_cert.k_c, k21_min_cert.c_c, k21_min_cert.d_c,
   k21_min_cert.D * k21_branch29_primes.prod⟩

/-- Branch `29 ∣ speedProd v` passes `W17QuarticPrimeCert.check = true` automatically
from `k21_min_cert_ok` via `SemiprimeDisjunction.primeCert_of_prod_le` (no second `native_decide`). -/
theorem k21_branch29_cert_ok : k21_branch29_cert.check = true := by
  have h := primeCert_of_prod_le k21_min_cert k21_min_cert_ok (29 :: k21_base_primes)
    (by native_decide)
    (by native_decide)
    (by native_decide)
    (by
      have hhead : k21_min_cert.primes = 23 :: k21_base_primes := rfl
      rw [hhead, List.prod_cons, List.prod_cons]
      exact Nat.mul_le_mul_right _ (by omega))
  exact h.2.2.2

theorem k21_branch23_endpoint
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_702.genumCaps20_n2_k21_702)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k21_min_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen k21_min_cert rfl le_rfl k21_min_cert_ok hD hq

theorem k21_branch29_endpoint
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_702.genumCaps20_n2_k21_702)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k21_branch29_cert.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen k21_branch29_cert rfl le_rfl k21_branch29_cert_ok hD hq

/-! ## k = 21 verified pure-prime base set (`116` primes, `p_max = 829`, NO `667 = 23*29`, retires top prime `839`!) -/

def k21_708_primes : List ℕ := [31, 37, 41, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 827, 829]

def k21_708_cert : W17QuarticPrimeCert :=
  ⟨232792560, (17722 / 25), k21_708_primes, 709, 120, 1, 1000, 72969763616692007771357410776893347800257952485874602396794309833368950148096706296443674847628479585434077304911787408863213685093413693509158460339265572022161779657771860029954928249956290923905719251150513953357351266482525331529518647990798712815727773458647180101456184638703700569019278651665461871760⟩

theorem k21_708_cert_ok : k21_708_cert.check = true := by native_decide

theorem k21_708_planned_endpoint
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_702.genumCaps20_n2_k21_702)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k21_708_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen k21_708_cert rfl (by norm_num [StagedCellsN2Delta21.B_target_n2_20, StagedCellsN2Delta21_705.B_target_n2_20, k21_708_cert]) k21_708_cert_ok hD hq

end LonelyRunner.PlannedCerts
