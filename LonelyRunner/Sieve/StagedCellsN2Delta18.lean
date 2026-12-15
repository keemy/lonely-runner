module

public import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard00
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard01
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard02
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard03
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard04
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard05
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard06
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard07
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard08
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard09
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard10
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard11
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard12
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard13
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard14
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard15
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard16
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard17
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard18
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard19
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard20
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard21
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard22
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard23
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard24
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard25
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard26
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard27
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard28
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard29
public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard30

@[expose] public section

/-! # 100%-Sound Pure-Kernel Wave N2 Certificate (`k = 18`, `n = 17`, `B_target = 472.00`) -/

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5

set_option maxRecDepth 200000
set_option Elab.async false

def round_n2_17_0 : N2ShardedRound := ⟨13, (5449 / 10), 545, [shard_r0_s00, shard_r0_s01, shard_r0_s02, shard_r0_s03, shard_r0_s04, shard_r0_s05, shard_r0_s06, shard_r0_s07]⟩
theorem round_n2_17_0_cover_ok : checkWCoverQuartic 17 (round_n2_17_0.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_17_0_valid : N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 none round_n2_17_0 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_17_0_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_17_0, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r0_s00_ok
  · exact shard_r0_s01_ok
  · exact shard_r0_s02_ok
  · exact shard_r0_s03_ok
  · exact shard_r0_s04_ok
  · exact shard_r0_s05_ok
  · exact shard_r0_s06_ok
  · exact shard_r0_s07_ok

def round_n2_17_1 : N2ShardedRound := ⟨13, (5099 / 10), 510, [shard_r1_s00, shard_r1_s01, shard_r1_s02, shard_r1_s03, shard_r1_s04, shard_r1_s05, shard_r1_s06, shard_r1_s07]⟩
theorem round_n2_17_1_cover_ok : checkWCoverQuartic 17 (round_n2_17_1.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_17_1_valid : N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 545) round_n2_17_1 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_17_1_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_17_1, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r1_s00_ok
  · exact shard_r1_s01_ok
  · exact shard_r1_s02_ok
  · exact shard_r1_s03_ok
  · exact shard_r1_s04_ok
  · exact shard_r1_s05_ok
  · exact shard_r1_s06_ok
  · exact shard_r1_s07_ok

def round_n2_17_2 : N2ShardedRound := ⟨13, (4939 / 10), 494, [shard_r2_s08, shard_r2_s09, shard_r2_s10, shard_r2_s11, shard_r2_s12, shard_r2_s13]⟩
theorem round_n2_17_2_cover_ok : checkWCoverQuartic 17 (round_n2_17_2.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_17_2_valid : N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 510) round_n2_17_2 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_17_2_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_17_2, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r2_s08_ok
  · exact shard_r2_s09_ok
  · exact shard_r2_s10_ok
  · exact shard_r2_s11_ok
  · exact shard_r2_s12_ok
  · exact shard_r2_s13_ok

def round_n2_17_3 : N2ShardedRound := ⟨13, (4839 / 10), 484, [shard_r3_s14, shard_r3_s15, shard_r3_s16, shard_r3_s17, shard_r3_s18, shard_r3_s19]⟩
theorem round_n2_17_3_cover_ok : checkWCoverQuartic 17 (round_n2_17_3.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_17_3_valid : N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 494) round_n2_17_3 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_17_3_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_17_3, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r3_s14_ok
  · exact shard_r3_s15_ok
  · exact shard_r3_s16_ok
  · exact shard_r3_s17_ok
  · exact shard_r3_s18_ok
  · exact shard_r3_s19_ok

def round_n2_17_4 : N2ShardedRound := ⟨13, (47199 / 100), 472, [shard_r4_s20, shard_r4_s21, shard_r4_s22, shard_r4_s23, shard_r4_s24, shard_r4_s25, shard_r4_s26, shard_r4_s27, shard_r4_s28, shard_r4_s29, shard_r4_s30]⟩
theorem round_n2_17_4_cover_ok : checkWCoverQuartic 17 (round_n2_17_4.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_17_4_valid : N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 484) round_n2_17_4 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_17_4_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_17_4, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r4_s20_ok
  · exact shard_r4_s21_ok
  · exact shard_r4_s22_ok
  · exact shard_r4_s23_ok
  · exact shard_r4_s24_ok
  · exact shard_r4_s25_ok
  · exact shard_r4_s26_ok
  · exact shard_r4_s27_ok
  · exact shard_r4_s28_ok
  · exact shard_r4_s29_ok
  · exact shard_r4_s30_ok

def rounds_n2_17 : List N2ShardedRound := [round_n2_17_0, round_n2_17_1, round_n2_17_2, round_n2_17_3, round_n2_17_4]
theorem rounds_n2_17_valid : N2ShardedLadderValid 17 capN2_17 pddCtx_n2_17 B_target_n2_17 none rounds_n2_17 :=
  ⟨round_n2_17_0_valid, ⟨round_n2_17_1_valid, ⟨round_n2_17_2_valid, ⟨round_n2_17_3_valid, ⟨round_n2_17_4_valid, le_rfl⟩⟩⟩⟩⟩

private theorem nqFloor_n2_17_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 12252240) (hB : B_target_n2_17 ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n2_17 ≤ pc.primes.prod := by
  have hlt1 : Real.log ((12252240 * NQ_floor_n2_17 : ℕ) : ℝ) < (B_target_n2_17 : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n2_17_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n2_17 : ℝ) < Real.log ((12252240 * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log ((12252240 * NQ_floor_n2_17 : ℕ) : ℝ) < Real.log ((12252240 * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < ((12252240 * NQ_floor_n2_17 : ℕ) : ℝ) := by unfold NQ_floor_n2_17; positivity
  have hpos2 : (0 : ℝ) < ((12252240 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : ((12252240 * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n2_17 : ℝ) := by unfold B_target_n2_17; norm_num
    linarith
  have hmul_lt : ((12252240 * NQ_floor_n2_17 : ℕ) : ℝ) < ((12252240 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : 12252240 * NQ_floor_n2_17 < 12252240 * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N2_17_of_primeCert
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 12252240)
    (hB_cert : B_target_n2_17 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_of_primeCert (by omega) hprev capN2_17 (hasCapSound_capN2_17 hgen)
    rounds_n2_17 B_target_n2_17 pc facs_n2_17 hprime (hpcD ▸ facs_n2_17_ok) hB_cert
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_17_le_prod pc hpcD hB_cert hprime) rounds_n2_17_valid)
    hD hq

theorem lonelyRunnerPosInt_N2_17_of_primeCert_noImproper
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 12252240)
    (hB_cert : B_target_n2_17 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 17 → ℕ, ¬ isImproper (17 + 1) q w) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_of_primeCert_noImproper (by omega) hprev capN2_17 (hasCapSound_capN2_17 hgen)
    rounds_n2_17 B_target_n2_17 pc facs_n2_17 hprime (hpcD ▸ facs_n2_17_ok) hB_cert
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_17_le_prod pc hpcD hB_cert hprime) rounds_n2_17_valid)
    hD hnoImp

def primes_n2_17_p_gt_18 : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
def primeCert_n2_17_p_gt_18 : W17QuarticPrimeCert :=
  ⟨12252240, 472, primes_n2_17_p_gt_18, 472, 0, 0, 1, 2996316602907995349363066476295760967036032842421279600309808217017486560354469902888884659490562960769647596766118579919323637250001760696685022541452674937887534499382519879757157523817564713917718447381360⟩
theorem primeCert_n2_17_p_gt_18_ok : primeCert_n2_17_p_gt_18.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_17_p_gt_18
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_gt_18.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_gt_18 rfl le_rfl primeCert_n2_17_p_gt_18_ok hD hq

def primes_n2_17_p_ge_163 : List ℕ := [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631]
def primeCert_n2_17_p_ge_163 : W17QuarticPrimeCert :=
  ⟨12252240, 472, primes_n2_17_p_ge_163, 472, 0, 0, 1, 589711275004491569146859782577141105810780908384471038282606082468583223244454088580872705007154678606806368719067763464432111284772343763958129649098345675340094408940639559965858286891082695210582317266160⟩
theorem primeCert_n2_17_p_ge_163_ok : primeCert_n2_17_p_ge_163.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_17_p_ge_163
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_ge_163.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_ge_163 rfl le_rfl primeCert_n2_17_p_ge_163_ok hD hq

def primes_n2_17_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673]
def primeCert_n2_17_p_ge_211 : W17QuarticPrimeCert :=
  ⟨12252240, 472, primes_n2_17_p_ge_211, 472, 0, 0, 1, 136532508859934798882905508210510704814670544469634147115246792184387634815567115734959760776480024716503611377465935958377915421438843094347378590407597415749280833617525372505149903174756834099391257075120⟩
theorem primeCert_n2_17_p_ge_211_ok : primeCert_n2_17_p_ge_211.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_17_p_ge_211
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_ge_211 rfl le_rfl primeCert_n2_17_p_ge_211_ok hD hq

def primes_n2_17_p_ge_257 : List ℕ := [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]
def primeCert_n2_17_p_ge_257 : W17QuarticPrimeCert :=
  ⟨12252240, 472, primes_n2_17_p_ge_257, 472, 0, 0, 1, 1375491151480073492900916126852610091697509795164844092965839932156546117894708750780506873808629603950522095100637618634391627486178291678439163570828885398107557197897614387136102877337871078595199258875280⟩
theorem primeCert_n2_17_p_ge_257_ok : primeCert_n2_17_p_ge_257.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_17_p_ge_257
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_ge_257.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_ge_257 rfl le_rfl primeCert_n2_17_p_ge_257_ok hD hq

end LonelyRunner.StagedCellsN2Delta18
