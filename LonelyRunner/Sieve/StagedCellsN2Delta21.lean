import LonelyRunner.Sieve.StagedCellsN2Delta21_Base
import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta21_B00
import LonelyRunner.Sieve.StagedCellsN2Delta21_B01
import LonelyRunner.Sieve.StagedCellsN2Delta21_B02a
import LonelyRunner.Sieve.StagedCellsN2Delta21_B02b
import LonelyRunner.Sieve.StagedCellsN2Delta21_B03
import LonelyRunner.Sieve.StagedCellsN2Delta21_B04a
import LonelyRunner.Sieve.StagedCellsN2Delta21_B04b
import LonelyRunner.Sieve.StagedCellsN2Delta21_B04c
import LonelyRunner.Sieve.StagedCellsN2Delta21_N05a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N05b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N06a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N06b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N07a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N07b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N08a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N08b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N08c
import LonelyRunner.Sieve.StagedCellsN2Delta21_N09a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N09b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N09c
import LonelyRunner.Sieve.StagedCellsN2Delta21_N09d
import LonelyRunner.Sieve.StagedCellsN2Delta21_N10a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N10b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N10c
import LonelyRunner.Sieve.StagedCellsN2Delta21_N10d
import LonelyRunner.Sieve.StagedCellsN2Delta21_N10e
import LonelyRunner.Sieve.StagedCellsN2Delta21_N10f
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11a
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11b
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11c
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11d
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11e
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11f
import LonelyRunner.Sieve.StagedCellsN2Delta21_N11g

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def bounds_r0 : List (ℚ × ℚ) := bounds_B00
theorem cover_r0_ok : checkWCoverQuartic 20 bounds_r0 = true := by native_decide
theorem round_r0_exists : ∃ rd : BoostedShardedRound, rd.B_round = 920 ∧ BoostedShardedRoundValid 20 capN2_20 pddCtx_n2_20 none rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r0_ok (chunk_B00_valid)

def bounds_r1 : List (ℚ × ℚ) := bounds_B01
theorem cover_r1_ok : checkWCoverQuartic 20 bounds_r1 = true := by native_decide
theorem round_r1_exists : ∃ rd : BoostedShardedRound, rd.B_round = 860 ∧ BoostedShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 920) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r1_ok (chunk_B01_valid)

def bounds_r2 : List (ℚ × ℚ) := bounds_B02a ++ bounds_B02b
theorem cover_r2_ok : checkWCoverQuartic 20 bounds_r2 = true := by native_decide
theorem round_r2_exists : ∃ rd : BoostedShardedRound, rd.B_round = 800 ∧ BoostedShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 860) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r2_ok (exists_boostedShards_append (chunk_B02a_valid) chunk_B02b_valid)

def bounds_r3 : List (ℚ × ℚ) := bounds_B03
theorem cover_r3_ok : checkWCoverQuartic 20 bounds_r3 = true := by native_decide
theorem round_r3_exists : ∃ rd : BoostedShardedRound, rd.B_round = 780 ∧ BoostedShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 800) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r3_ok (chunk_B03_valid)

def bounds_r4 : List (ℚ × ℚ) := bounds_B04a ++ bounds_B04b ++ bounds_B04c
theorem cover_r4_ok : checkWCoverQuartic 20 bounds_r4 = true := by native_decide
theorem round_r4_exists : ∃ rd : BoostedShardedRound, rd.B_round = 765 ∧ BoostedShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 780) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r4_ok (exists_boostedShards_append (exists_boostedShards_append (chunk_B04a_valid) chunk_B04b_valid) chunk_B04c_valid)

def bounds_r5 : List (ℚ × ℚ) := bounds_N05a ++ bounds_N05b
theorem cover_r5_ok : checkWCoverQuartic 20 bounds_r5 = true := by native_decide
theorem round_r5_exists : ∃ rd : N2ShardedRound, rd.B_round = 760 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 765) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r5_ok (exists_n2Shards_append (chunk_N05a_valid) chunk_N05b_valid)

def bounds_r6 : List (ℚ × ℚ) := bounds_N06a ++ bounds_N06b
theorem cover_r6_ok : checkWCoverQuartic 20 bounds_r6 = true := by native_decide
theorem round_r6_exists : ∃ rd : N2ShardedRound, rd.B_round = 755 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 760) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r6_ok (exists_n2Shards_append (chunk_N06a_valid) chunk_N06b_valid)

def bounds_r7 : List (ℚ × ℚ) := bounds_N07a ++ bounds_N07b
theorem cover_r7_ok : checkWCoverQuartic 20 bounds_r7 = true := by native_decide
theorem round_r7_exists : ∃ rd : N2ShardedRound, rd.B_round = 749 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 755) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r7_ok (exists_n2Shards_append (chunk_N07a_valid) chunk_N07b_valid)

def bounds_r8 : List (ℚ × ℚ) := bounds_N08a ++ bounds_N08b ++ bounds_N08c
theorem cover_r8_ok : checkWCoverQuartic 20 bounds_r8 = true := by native_decide
theorem round_r8_exists : ∃ rd : N2ShardedRound, rd.B_round = 743 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 749) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r8_ok (exists_n2Shards_append (exists_n2Shards_append (chunk_N08a_valid) chunk_N08b_valid) chunk_N08c_valid)

def bounds_r9 : List (ℚ × ℚ) := bounds_N09a ++ bounds_N09b ++ bounds_N09c ++ bounds_N09d
theorem cover_r9_ok : checkWCoverQuartic 20 bounds_r9 = true := by native_decide
theorem round_r9_exists : ∃ rd : N2ShardedRound, rd.B_round = 737 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 743) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r9_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N09a_valid) chunk_N09b_valid) chunk_N09c_valid) chunk_N09d_valid)

def bounds_r10 : List (ℚ × ℚ) := bounds_N10a ++ bounds_N10b ++ bounds_N10c ++ bounds_N10d ++ bounds_N10e ++ bounds_N10f
theorem cover_r10_ok : checkWCoverQuartic 20 bounds_r10 = true := by native_decide
theorem round_r10_exists : ∃ rd : N2ShardedRound, rd.B_round = 731 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 737) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r10_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N10a_valid) chunk_N10b_valid) chunk_N10c_valid) chunk_N10d_valid) chunk_N10e_valid) chunk_N10f_valid)

def bounds_r11 : List (ℚ × ℚ) := bounds_N11a ++ bounds_N11b ++ bounds_N11c ++ bounds_N11d ++ bounds_N11e ++ bounds_N11f ++ bounds_N11g
theorem cover_r11_ok : checkWCoverQuartic 20 bounds_r11 = true := by native_decide
theorem round_r11_exists : ∃ rd : N2ShardedRound, rd.B_round = 725 ∧ N2ShardedRoundValid 20 capN2_20 pddCtx_n2_20 (some 731) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r11_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N11a_valid) chunk_N11b_valid) chunk_N11c_valid) chunk_N11d_valid) chunk_N11e_valid) chunk_N11f_valid) chunk_N11g_valid)

def B_ign_n2_20 : ℚ := 765

theorem rounds_boost_20_exists :
    ∃ rds : List BoostedShardedRound,
      BoostedLadderValid 20 capN2_20 pddCtx_n2_20 B_ign_n2_20 none rds := by
  rcases round_r0_exists with ⟨r0, hr0, hv0⟩
  rcases round_r1_exists with ⟨r1, hr1, hv1⟩
  rcases round_r2_exists with ⟨r2, hr2, hv2⟩
  rcases round_r3_exists with ⟨r3, hr3, hv3⟩
  rcases round_r4_exists with ⟨r4, hr4, hv4⟩
  refine ⟨[r0, r1, r2, r3, r4], hv0, ?_⟩
  rw [hr0]; refine ⟨hv1, ?_⟩
  rw [hr1]; refine ⟨hv2, ?_⟩
  rw [hr2]; refine ⟨hv3, ?_⟩
  rw [hr3]; refine ⟨hv4, ?_⟩
  rw [hr4]; first | exact le_rfl | decide

theorem rounds_n2_20_exists :
    ∃ rds : List N2ShardedRound,
      N2ShardedLadderValid 20 capN2_20 pddCtx_n2_20 B_target_n2_20 (some B_ign_n2_20) rds := by
  rcases round_r5_exists with ⟨r5, hr5, hv5⟩
  rcases round_r6_exists with ⟨r6, hr6, hv6⟩
  rcases round_r7_exists with ⟨r7, hr7, hv7⟩
  rcases round_r8_exists with ⟨r8, hr8, hv8⟩
  rcases round_r9_exists with ⟨r9, hr9, hv9⟩
  rcases round_r10_exists with ⟨r10, hr10, hv10⟩
  rcases round_r11_exists with ⟨r11, hr11, hv11⟩
  refine ⟨[r5, r6, r7, r8, r9, r10, r11], hv5, ?_⟩
  rw [hr5]; refine ⟨hv6, ?_⟩
  rw [hr6]; refine ⟨hv7, ?_⟩
  rw [hr7]; refine ⟨hv8, ?_⟩
  rw [hr8]; refine ⟨hv9, ?_⟩
  rw [hr9]; refine ⟨hv10, ?_⟩
  rw [hr10]; refine ⟨hv11, ?_⟩
  rw [hr11]; first | exact le_rfl | decide

private theorem nqFloor_n2_20_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560) (hB : B_target_n2_20 ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n2_20 ≤ pc.primes.prod := by
  have hlt1 : Real.log ((232792560 * NQ_floor_n2_20 : ℕ) : ℝ) < (B_target_n2_20 : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n2_20_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n2_20 : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log ((232792560 * NQ_floor_n2_20 : ℕ) : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < ((232792560 * NQ_floor_n2_20 : ℕ) : ℝ) := by unfold NQ_floor_n2_20; positivity
  have hpos2 : (0 : ℝ) < ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : ((232792560 * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n2_20 : ℝ) := by unfold B_target_n2_20; norm_num
    linarith
  have hmul_lt : ((232792560 * NQ_floor_n2_20 : ℕ) : ℝ) < ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : 232792560 * NQ_floor_n2_20 < 232792560 * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N2_20_of_primeCert
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  by
  rcases rounds_boost_20_exists with ⟨rb, hrb⟩
  rcases rounds_n2_20_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_20 (hasCapSound_capN2_20 hgen)
    rb rn B_ign_n2_20 B_target_n2_20 pc facs_n2_20 hprime (hpcD ▸ facs_n2_20_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_20_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_20_le_prod pc hpcD hB_cert hprime) hrn)
    hD hq

theorem lonelyRunnerPosInt_N2_20_of_primeCert_noImproper
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 20 → ℕ, ¬ isImproper (20 + 1) q w) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  by
  rcases rounds_boost_20_exists with ⟨rb, hrb⟩
  rcases rounds_n2_20_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_20 (hasCapSound_capN2_20 hgen)
    rb rn B_ign_n2_20 B_target_n2_20 pc facs_n2_20 hprime (hpcD ▸ facs_n2_20_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_20_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_20_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

def primes_n2_20_p_gt_21 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757]
def primeCert_n2_20_p_gt_21 : W17QuarticPrimeCert :=
  ⟨232792560, 725, primes_n2_20_p_gt_21, 725, 0, 0, 1, 39619600913946178919455105740059999595296315226747670510977332247492398081675317162519530019021074280789600749000922381137189604709675208192501843472942798055796945875653815450063950307082004405682768895846269231197715437598703797285759416926013150917242411283664516212251405874646844608762699385296728994460173111280⟩
theorem primeCert_n2_20_p_gt_21_ok : primeCert_n2_20_p_gt_21.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_20_p_gt_21
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_20_p_gt_21.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  lonelyRunnerPosInt_N2_20_of_primeCert hprev hgen primeCert_n2_20_p_gt_21 rfl le_rfl primeCert_n2_20_p_gt_21_ok hD hq

def primes_n2_20_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937]
def primeCert_n2_20_p_ge_211 : W17QuarticPrimeCert :=
  ⟨232792560, 725, primes_n2_20_p_ge_211, 725, 0, 0, 1, 772726347483637766842239835403876966852326880998904076493123203412831702809320981851873760600791712999228908460285083799486576800948008523844292069797533741268025252601754287415676566458888989099984485751909429907330482028379250997095797532403155228385440478924005240712010075930715713189798702705627622259885142640⟩
theorem primeCert_n2_20_p_ge_211_ok : primeCert_n2_20_p_ge_211.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_20_p_ge_211
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_20_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  lonelyRunnerPosInt_N2_20_of_primeCert hprev hgen primeCert_n2_20_p_ge_211 rfl le_rfl primeCert_n2_20_p_ge_211_ok hD hq

def primes_n2_20_p_ge_401 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109]
def primeCert_n2_20_p_ge_401 : W17QuarticPrimeCert :=
  ⟨232792560, 725, primes_n2_20_p_ge_401, 725, 0, 0, 1, 121985289291628122446789168768396807242722673801292628962601750974120910153461747672862418295600995563667633487838237614280017507242177029085821639571259057620621251594171208305455386655023860357174085957828267297437896287062717438366036472789335685698250821597438221963348741027618657801379885932506577996139111956880⟩
theorem primeCert_n2_20_p_ge_401_ok : primeCert_n2_20_p_ge_401.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_20_p_ge_401
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_20_p_ge_401.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  lonelyRunnerPosInt_N2_20_of_primeCert hprev hgen primeCert_n2_20_p_ge_401 rfl le_rfl primeCert_n2_20_p_ge_401_ok hD hq

end LonelyRunner.StagedCellsN2Delta21
