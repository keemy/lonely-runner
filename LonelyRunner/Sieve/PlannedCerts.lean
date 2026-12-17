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

/-! ## k = 19 planned swapped-tail set (`91` primes, `B = 542.00`, `D = 232792560`) -/

def k19_planned_primes : List ℕ := [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 641, 643, 659, 661, 683]
def k19_planned_cert : W17QuarticPrimeCert :=
  ⟨232792560, 542, k19_planned_primes, 542, 0, 0, 1, 103520842573942949979777660827342377459667667089742721866773976866954039669660018383148213934196933325461426589151134090226343201580828106593128381224051287841719722853542818545715738465429127253753025186088073913511195322406084734729520⟩

theorem k19_planned_cert_ok : k19_planned_cert.check = true := by native_decide

theorem k19_planned_endpoint
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k19_planned_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19.lonelyRunnerPosInt_N2_18_of_primeCert
    hprev hgen k19_planned_cert rfl le_rfl k19_planned_cert_ok hD hq

/-! ## k = 20 planned set (`105` primes, `B = 624.75`, `+31`, `Drop {701,727,733} -> Add {739,757}`) -/

def k20_planned_primes : List ℕ := [29, 31, 37, 59, 73, 79, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 709, 719, 739, 757]
def k20_planned_cert : W17QuarticPrimeCert :=
  ⟨232792560, (2499 / 4), k20_planned_primes, 625, 250, 1, 1000, 660117018109469726805177766616513716509634424519948471695654198029376691409233227449468664175774025930435207307122579322484864120185332626172027944779767302194084169271453595110962770313182083769657125234464855572233809062507350430730573734271189828117127955308617787329040⟩

theorem k20_planned_cert_ok : k20_planned_cert.check = true := by native_decide

theorem k20_planned_endpoint
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_R5.genumCaps19_n2_r5)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k20_planned_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20.lonelyRunnerPosInt_N2_19_of_primeCert
    hprev hgen k20_planned_cert rfl le_rfl k20_planned_cert_ok hD hq

/-! ## k = 21 planned set (`B = 718.75`) + `23 * 29 = 667` semiprime disjunction (both branches verified!) -/

def k21_base_primes : List ℕ := [31, 37, 41, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 827, 829, 839, 859]
def k21_min_primes : List ℕ := [23, 31, 37, 41, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 827, 829, 839, 859]
def k21_min_cert : W17QuarticPrimeCert :=
  ⟨232792560, (2875 / 4), k21_min_primes, 719, 250, 1, 1000, 1209555776991211573934976317999309691018855252134013171905357285498033222035719219464724816846295935911144273797726292239167920219391691873492112265074287851504712385506124257795316575127450222978444842710538810804067717547420117246049079239889182331875179907366671070964890195681863101187233552301280850838103986480⟩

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
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k21_min_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen k21_min_cert rfl le_rfl k21_min_cert_ok hD hq

theorem k21_branch29_endpoint
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k21_branch29_cert.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen k21_branch29_cert rfl le_rfl k21_branch29_cert_ok hD hq

/-! ## k = 21 verified `718.75` base set (drops `821, 823`, and unlocks dropping `827` on either `667 = 23*29` branch) -/

def k21_718_cert : W17QuarticPrimeCert :=
  ⟨232792560, (2875 / 4), k21_base_primes, 719, 250, 1, 1000, 52589381608313546692825057304317812652993706614522311821972055891218835740683444324553252906360692865701924947727230097355126966060508342325744011524969037021944016761135837295448546744671748825149775770023426556698596415105222488958655619125616623125007822059420481346299573725298395703792763143533950036439303760⟩

theorem k21_718_cert_ok : k21_718_cert.check = true := by native_decide

theorem k21_718_planned_endpoint
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ k21_base_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen k21_718_cert rfl le_rfl k21_718_cert_ok hD hq

end LonelyRunner.PlannedCerts
