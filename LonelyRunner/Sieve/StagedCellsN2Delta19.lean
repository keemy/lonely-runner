import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta19_B00
import LonelyRunner.Sieve.StagedCellsN2Delta19_B01
import LonelyRunner.Sieve.StagedCellsN2Delta19_B02
import LonelyRunner.Sieve.StagedCellsN2Delta19_B03
import LonelyRunner.Sieve.StagedCellsN2Delta19_B04a
import LonelyRunner.Sieve.StagedCellsN2Delta19_B04b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N05a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N05b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N05c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N06a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N06b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N06c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N07a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N07b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N07c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N08a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N08b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N08c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N08d
import LonelyRunner.Sieve.StagedCellsN2Delta19_N08e
import LonelyRunner.Sieve.StagedCellsN2Delta19_N09a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N09b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N09c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N09d
import LonelyRunner.Sieve.StagedCellsN2Delta19_N09e
import LonelyRunner.Sieve.StagedCellsN2Delta19_N09f
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10d
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10e
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10f
import LonelyRunner.Sieve.StagedCellsN2Delta19_N10g
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11a
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11b
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11c
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11d
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11e
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11f
import LonelyRunner.Sieve.StagedCellsN2Delta19_N11g

namespace LonelyRunner.StagedCellsN2Delta19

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
theorem cover_r0_ok : checkWCoverQuartic 18 bounds_r0 = true := by native_decide
theorem round_r0_exists : ∃ rd : BoostedShardedRound, rd.B_round = 692 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 none rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r0_ok (chunk_B00_valid)

def bounds_r1 : List (ℚ × ℚ) := bounds_B01
theorem cover_r1_ok : checkWCoverQuartic 18 bounds_r1 = true := by native_decide
theorem round_r1_exists : ∃ rd : BoostedShardedRound, rd.B_round = 655 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 692) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r1_ok (chunk_B01_valid)

def bounds_r2 : List (ℚ × ℚ) := bounds_B02
theorem cover_r2_ok : checkWCoverQuartic 18 bounds_r2 = true := by native_decide
theorem round_r2_exists : ∃ rd : BoostedShardedRound, rd.B_round = 615 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 655) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r2_ok (chunk_B02_valid)

def bounds_r3 : List (ℚ × ℚ) := bounds_B03
theorem cover_r3_ok : checkWCoverQuartic 18 bounds_r3 = true := by native_decide
theorem round_r3_exists : ∃ rd : BoostedShardedRound, rd.B_round = 592 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 615) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r3_ok (chunk_B03_valid)

def bounds_r4 : List (ℚ × ℚ) := bounds_B04a ++ bounds_B04b
theorem cover_r4_ok : checkWCoverQuartic 18 bounds_r4 = true := by native_decide
theorem round_r4_exists : ∃ rd : BoostedShardedRound, rd.B_round = 579 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 592) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r4_ok (exists_boostedShards_append (chunk_B04a_valid) chunk_B04b_valid)

def bounds_r5 : List (ℚ × ℚ) := bounds_N05a ++ bounds_N05b ++ bounds_N05c
theorem cover_r5_ok : checkWCoverQuartic 18 bounds_r5 = true := by native_decide
theorem round_r5_exists : ∃ rd : N2ShardedRound, rd.B_round = 576 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 579) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r5_ok (exists_n2Shards_append (exists_n2Shards_append (chunk_N05a_valid) chunk_N05b_valid) chunk_N05c_valid)

def bounds_r6 : List (ℚ × ℚ) := bounds_N06a ++ bounds_N06b ++ bounds_N06c
theorem cover_r6_ok : checkWCoverQuartic 18 bounds_r6 = true := by native_decide
theorem round_r6_exists : ∃ rd : N2ShardedRound, rd.B_round = 573 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 576) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r6_ok (exists_n2Shards_append (exists_n2Shards_append (chunk_N06a_valid) chunk_N06b_valid) chunk_N06c_valid)

def bounds_r7 : List (ℚ × ℚ) := bounds_N07a ++ bounds_N07b ++ bounds_N07c
theorem cover_r7_ok : checkWCoverQuartic 18 bounds_r7 = true := by native_decide
theorem round_r7_exists : ∃ rd : N2ShardedRound, rd.B_round = 569 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 573) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r7_ok (exists_n2Shards_append (exists_n2Shards_append (chunk_N07a_valid) chunk_N07b_valid) chunk_N07c_valid)

def bounds_r8 : List (ℚ × ℚ) := bounds_N08a ++ bounds_N08b ++ bounds_N08c ++ bounds_N08d ++ bounds_N08e
theorem cover_r8_ok : checkWCoverQuartic 18 bounds_r8 = true := by native_decide
theorem round_r8_exists : ∃ rd : N2ShardedRound, rd.B_round = 563 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 569) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r8_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N08a_valid) chunk_N08b_valid) chunk_N08c_valid) chunk_N08d_valid) chunk_N08e_valid)

def bounds_r9 : List (ℚ × ℚ) := bounds_N09a ++ bounds_N09b ++ bounds_N09c ++ bounds_N09d ++ bounds_N09e ++ bounds_N09f
theorem cover_r9_ok : checkWCoverQuartic 18 bounds_r9 = true := by native_decide
theorem round_r9_exists : ∃ rd : N2ShardedRound, rd.B_round = 555 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 563) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r9_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N09a_valid) chunk_N09b_valid) chunk_N09c_valid) chunk_N09d_valid) chunk_N09e_valid) chunk_N09f_valid)

def bounds_r10 : List (ℚ × ℚ) := bounds_N10a ++ bounds_N10b ++ bounds_N10c ++ bounds_N10d ++ bounds_N10e ++ bounds_N10f ++ bounds_N10g
theorem cover_r10_ok : checkWCoverQuartic 18 bounds_r10 = true := by native_decide
theorem round_r10_exists : ∃ rd : N2ShardedRound, rd.B_round = 548 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 555) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r10_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N10a_valid) chunk_N10b_valid) chunk_N10c_valid) chunk_N10d_valid) chunk_N10e_valid) chunk_N10f_valid) chunk_N10g_valid)

def bounds_r11 : List (ℚ × ℚ) := bounds_N11a ++ bounds_N11b ++ bounds_N11c ++ bounds_N11d ++ bounds_N11e ++ bounds_N11f ++ bounds_N11g
theorem cover_r11_ok : checkWCoverQuartic 18 bounds_r11 = true := by native_decide
theorem round_r11_exists : ∃ rd : N2ShardedRound, rd.B_round = 542 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 548) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r11_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N11a_valid) chunk_N11b_valid) chunk_N11c_valid) chunk_N11d_valid) chunk_N11e_valid) chunk_N11f_valid) chunk_N11g_valid)

def B_ign_n2_18 : ℚ := 579

theorem rounds_boost_18_exists :
    ∃ rds : List BoostedShardedRound,
      BoostedLadderValid 18 capN2_18 pddCtx_n2_18 B_ign_n2_18 none rds := by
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

theorem rounds_n2_18_exists :
    ∃ rds : List N2ShardedRound,
      N2ShardedLadderValid 18 capN2_18 pddCtx_n2_18 B_target_n2_18 (some B_ign_n2_18) rds := by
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
  by
  rcases rounds_boost_18_exists with ⟨rb, hrb⟩
  rcases rounds_n2_18_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_18 (hasCapSound_capN2_18 hgen)
    rb rn B_ign_n2_18 B_target_n2_18 pc facs_n2_18 hprime (hpcD ▸ facs_n2_18_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrn)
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
  by
  rcases rounds_boost_18_exists with ⟨rb, hrb⟩
  rcases rounds_n2_18_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_18 (hasCapSound_capN2_18 hgen)
    rb rn B_ign_n2_18 B_target_n2_18 pc facs_n2_18 hprime (hpcD ▸ facs_n2_18_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

def primes_n2_18_p_gt_19 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577]
def primeCert_n2_18_p_gt_19 : W17QuarticPrimeCert :=
  ⟨232792560, 542, primes_n2_18_p_gt_19, 542, 0, 0, 1, 3636513880311630600267181054881031487136097607342560539682256085164519821625387047066298003827211033704155121427208063525694345768692879358589271300149145211051208285857044384458215800861201061994938949571893810169412925261917175668449360⟩
theorem primeCert_n2_18_p_gt_19_ok : primeCert_n2_18_p_gt_19.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_18_p_gt_19
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_gt_19.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_gt_19 rfl le_rfl primeCert_n2_18_p_gt_19_ok hD hq

def primes_n2_18_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743]
def primeCert_n2_18_p_ge_211 : W17QuarticPrimeCert :=
  ⟨232792560, 542, primes_n2_18_p_ge_211, 542, 0, 0, 1, 86664627080601769597326405728682417314596245479599003634960975419445755755646802038153770659523709562944131111154543657695584826957466383399230479478874163854078000799403576649827328168033497569366035544391551831233742866564321655338960⟩
theorem primeCert_n2_18_p_ge_211_ok : primeCert_n2_18_p_ge_211.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_18_p_ge_211
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_ge_211 rfl le_rfl primeCert_n2_18_p_ge_211_ok hD hq

def primes_n2_18_p_ge_331 : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859]
def primeCert_n2_18_p_ge_331 : W17QuarticPrimeCert :=
  ⟨232792560, 542, primes_n2_18_p_ge_331, 542, 0, 0, 1, 901804552977990495532755557475211627521476916793466541275258730728501359702717504720208317087560935616850474034858414141802081942176359111568040805628400181980672034190853683907110928646216824136353492736692893753622662463630223506104880⟩
theorem primeCert_n2_18_p_ge_331_ok : primeCert_n2_18_p_ge_331.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_18_p_ge_331
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2.genumCaps18_n2)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_ge_331.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_ge_331 rfl le_rfl primeCert_n2_18_p_ge_331_ok hD hq

end LonelyRunner.StagedCellsN2Delta19
