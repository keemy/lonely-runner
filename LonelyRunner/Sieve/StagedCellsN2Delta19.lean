module

public import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard00
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard01
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard02
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard03
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard04
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard05
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard06
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard07
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard08
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard09
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard10
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard11
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard12
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard13
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard14
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard15
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard16
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard17
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard18
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard19
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard20
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard21
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard22
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard23
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard24
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard25
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard26
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard27
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard28
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard29
public import LonelyRunner.Sieve.StagedCellsN2Delta19_Shard30

@[expose] public section

/-! # 100%-Sound Pure-Kernel Wave N2 Certificate (`k = 19`, `n = 18`, `B_target = 549.00`) -/

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5

set_option maxRecDepth 200000
set_option Elab.async false

def round_n2_18_0 : N2ShardedRound := ⟨13, (6919 / 10), 692, [shard_r0_s00, shard_r0_s01, shard_r0_s02, shard_r0_s03, shard_r0_s04, shard_r0_s05, shard_r0_s06, shard_r0_s07]⟩
theorem round_n2_18_0_cover_ok : checkWCoverQuartic 18 (round_n2_18_0.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_18_0_valid : N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 none round_n2_18_0 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_18_0_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_18_0, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r0_s00_ok
  · exact shard_r0_s01_ok
  · exact shard_r0_s02_ok
  · exact shard_r0_s03_ok
  · exact shard_r0_s04_ok
  · exact shard_r0_s05_ok
  · exact shard_r0_s06_ok
  · exact shard_r0_s07_ok

def round_n2_18_1 : N2ShardedRound := ⟨13, (6349 / 10), 635, [shard_r1_s00, shard_r1_s01, shard_r1_s02, shard_r1_s03, shard_r1_s04, shard_r1_s05, shard_r1_s06, shard_r1_s07]⟩
theorem round_n2_18_1_cover_ok : checkWCoverQuartic 18 (round_n2_18_1.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_18_1_valid : N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 692) round_n2_18_1 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_18_1_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_18_1, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r1_s00_ok
  · exact shard_r1_s01_ok
  · exact shard_r1_s02_ok
  · exact shard_r1_s03_ok
  · exact shard_r1_s04_ok
  · exact shard_r1_s05_ok
  · exact shard_r1_s06_ok
  · exact shard_r1_s07_ok

def round_n2_18_2 : N2ShardedRound := ⟨13, (5919 / 10), 592, [shard_r2_s00, shard_r2_s01, shard_r2_s02, shard_r2_s03, shard_r2_s04, shard_r2_s05, shard_r2_s06, shard_r2_s07]⟩
theorem round_n2_18_2_cover_ok : checkWCoverQuartic 18 (round_n2_18_2.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_18_2_valid : N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 635) round_n2_18_2 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_18_2_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_18_2, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r2_s00_ok
  · exact shard_r2_s01_ok
  · exact shard_r2_s02_ok
  · exact shard_r2_s03_ok
  · exact shard_r2_s04_ok
  · exact shard_r2_s05_ok
  · exact shard_r2_s06_ok
  · exact shard_r2_s07_ok

def round_n2_18_3 : N2ShardedRound := ⟨13, (5719 / 10), 572, [shard_r3_s08, shard_r3_s09, shard_r3_s10, shard_r3_s11, shard_r3_s12, shard_r3_s13]⟩
theorem round_n2_18_3_cover_ok : checkWCoverQuartic 18 (round_n2_18_3.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_18_3_valid : N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 592) round_n2_18_3 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_18_3_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_18_3, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r3_s08_ok
  · exact shard_r3_s09_ok
  · exact shard_r3_s10_ok
  · exact shard_r3_s11_ok
  · exact shard_r3_s12_ok
  · exact shard_r3_s13_ok

def round_n2_18_4 : N2ShardedRound := ⟨13, (5619 / 10), 562, [shard_r4_s14, shard_r4_s15, shard_r4_s16, shard_r4_s17, shard_r4_s18, shard_r4_s19]⟩
theorem round_n2_18_4_cover_ok : checkWCoverQuartic 18 (round_n2_18_4.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_18_4_valid : N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 572) round_n2_18_4 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_18_4_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_18_4, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r4_s14_ok
  · exact shard_r4_s15_ok
  · exact shard_r4_s16_ok
  · exact shard_r4_s17_ok
  · exact shard_r4_s18_ok
  · exact shard_r4_s19_ok

def round_n2_18_5 : N2ShardedRound := ⟨13, (54899 / 100), 549, [shard_r5_s20, shard_r5_s21, shard_r5_s22, shard_r5_s23, shard_r5_s24, shard_r5_s25, shard_r5_s26, shard_r5_s27, shard_r5_s28, shard_r5_s29, shard_r5_s30]⟩
theorem round_n2_18_5_cover_ok : checkWCoverQuartic 18 (round_n2_18_5.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel
theorem round_n2_18_5_valid : N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 562) round_n2_18_5 := by
  refine ⟨by decide, by decide, by decide +kernel, round_n2_18_5_cover_ok, fun sh hsh => ?_⟩
  simp only [round_n2_18_5, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard_r5_s20_ok
  · exact shard_r5_s21_ok
  · exact shard_r5_s22_ok
  · exact shard_r5_s23_ok
  · exact shard_r5_s24_ok
  · exact shard_r5_s25_ok
  · exact shard_r5_s26_ok
  · exact shard_r5_s27_ok
  · exact shard_r5_s28_ok
  · exact shard_r5_s29_ok
  · exact shard_r5_s30_ok

def rounds_n2_18 : List N2ShardedRound := [round_n2_18_0, round_n2_18_1, round_n2_18_2, round_n2_18_3, round_n2_18_4, round_n2_18_5]
theorem rounds_n2_18_valid : N2ShardedLadderValid 18 capN2_18 pddCtx_n2_18 B_target_n2_18 none rounds_n2_18 :=
  ⟨round_n2_18_0_valid, ⟨round_n2_18_1_valid, ⟨round_n2_18_2_valid, ⟨round_n2_18_3_valid, ⟨round_n2_18_4_valid, ⟨round_n2_18_5_valid, le_rfl⟩⟩⟩⟩⟩⟩

private theorem nqFloor_n2_18_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560) (hB : B_target_n2_18 ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n2_18 ≤ pc.primes.prod := by
  have hlt1 : Real.log ((232792560 * NQ_floor_n2_18 : ℕ) : ℝ) < (B_target_n2_18 : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n2_18_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n2_18 : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log ((232792560 * NQ_floor_n2_18 : ℕ) : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < ((232792560 * NQ_floor_n2_18 : ℕ) : ℝ) := by unfold NQ_floor_n2_18; positivity
  have hpos2 : (0 : ℝ) < ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : ((232792560 * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n2_18 : ℝ) := by unfold B_target_n2_18; norm_num
    linarith
  have hmul_lt : ((232792560 * NQ_floor_n2_18 : ℕ) : ℝ) < ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : 232792560 * NQ_floor_n2_18 < 232792560 * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N2_18_of_primeCert
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_of_primeCert (by omega) hprev capN2_18 (hasCapSound_capN2_18 hgen)
    rounds_n2_18 B_target_n2_18 pc facs_n2_18 hprime (hpcD ▸ facs_n2_18_ok) hB_cert
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) rounds_n2_18_valid)
    hD hq

theorem lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper (18 + 1) q w) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_of_primeCert_noImproper (by omega) hprev capN2_18 (hasCapSound_capN2_18 hgen)
    rounds_n2_18 B_target_n2_18 pc facs_n2_18 hprime (hpcD ▸ facs_n2_18_ok) hB_cert
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) rounds_n2_18_valid)
    hD hnoImp

def primes_n2_18_p_gt_19 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587]
def primeCert_n2_18_p_gt_19 : W17QuarticPrimeCert :=
  ⟨232792560, 549, primes_n2_18_p_gt_19, 549, 0, 0, 1, 2134633647742927162356835279215165482948889295510083036793484321991573135294102196627916928246572876784339056277771133289582580966222720183491902253187548238887059263798085053676972675105525023391029163398701666569445387128745382117379774320⟩
theorem primeCert_n2_18_p_gt_19_ok : primeCert_n2_18_p_gt_19.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_18_p_gt_19
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_gt_19.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_gt_19 rfl le_rfl primeCert_n2_18_p_gt_19_ok hD hq

def primes_n2_18_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751]
def primeCert_n2_18_p_ge_211 : W17QuarticPrimeCert :=
  ⟨232792560, 549, primes_n2_18_p_ge_211, 549, 0, 0, 1, 65085134937531928967592130702240495403261780355178851729855692540003762572490748330653481765302305881771042464477062286929384205045057253932822090088634497054412578600352086064020323454193156674593892693838055425256540892789805563159558960⟩
theorem primeCert_n2_18_p_ge_211_ok : primeCert_n2_18_p_ge_211.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_18_p_ge_211
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_ge_211 rfl le_rfl primeCert_n2_18_p_ge_211_ok hD hq

def primes_n2_18_p_ge_331 : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]
def primeCert_n2_18_p_ge_331 : W17QuarticPrimeCert :=
  ⟨232792560, 549, primes_n2_18_p_ge_331, 549, 0, 0, 1, 778257329220005797644768046101107634551034579192761625120548284618696673423445206573539777646565087437341959092082811404375196716098197913283219215257309357049319965506706729211836731421685119229673064231765967309376357706112882885768511440⟩
theorem primeCert_n2_18_p_ge_331_ok : primeCert_n2_18_p_ge_331.check = true := by decide +kernel
theorem lonelyRunnerPosInt_N2_18_p_ge_331
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_ge_331.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_ge_331 rfl le_rfl primeCert_n2_18_p_ge_331_ok hD hq

end LonelyRunner.StagedCellsN2Delta19
