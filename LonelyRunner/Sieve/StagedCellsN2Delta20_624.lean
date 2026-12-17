import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B00
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B01
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B02
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B03
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B04a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B04b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B05a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B05b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B06a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B06b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B07a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_B07b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N08a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N08b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N08c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N08d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N08e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N09a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N09b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N09c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N09d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N09e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10f
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10g
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N10h
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11f
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11g
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11h
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11i
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11j
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11k
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11l
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11m
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N11n
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12f
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12g
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12h
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12i
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12j
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N12k
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N13a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N13b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N13c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N13d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N13e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N14a
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N14b
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N14c
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N14d
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N14e
import LonelyRunner.Sieve.StagedCellsN2Delta20_624_N14f

namespace LonelyRunner.StagedCellsN2Delta20_624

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
theorem cover_r0_ok : checkWCoverQuartic 19 bounds_r0 = true := by native_decide
theorem round_r0_exists : ∃ rd : BoostedShardedRound, rd.B_round = 815 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 none rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r0_ok (chunk_B00_valid)

def bounds_r1 : List (ℚ × ℚ) := bounds_B01
theorem cover_r1_ok : checkWCoverQuartic 19 bounds_r1 = true := by native_decide
theorem round_r1_exists : ∃ rd : BoostedShardedRound, rd.B_round = 775 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 815) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r1_ok (chunk_B01_valid)

def bounds_r2 : List (ℚ × ℚ) := bounds_B02
theorem cover_r2_ok : checkWCoverQuartic 19 bounds_r2 = true := by native_decide
theorem round_r2_exists : ∃ rd : BoostedShardedRound, rd.B_round = 745 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 775) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r2_ok (chunk_B02_valid)

def bounds_r3 : List (ℚ × ℚ) := bounds_B03
theorem cover_r3_ok : checkWCoverQuartic 19 bounds_r3 = true := by native_decide
theorem round_r3_exists : ∃ rd : BoostedShardedRound, rd.B_round = 710 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 745) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r3_ok (chunk_B03_valid)

def bounds_r4 : List (ℚ × ℚ) := bounds_B04a ++ bounds_B04b
theorem cover_r4_ok : checkWCoverQuartic 19 bounds_r4 = true := by native_decide
theorem round_r4_exists : ∃ rd : BoostedShardedRound, rd.B_round = 680 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 710) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r4_ok (exists_boostedShards_append (chunk_B04a_valid) chunk_B04b_valid)

def bounds_r5 : List (ℚ × ℚ) := bounds_B05a ++ bounds_B05b
theorem cover_r5_ok : checkWCoverQuartic 19 bounds_r5 = true := by native_decide
theorem round_r5_exists : ∃ rd : BoostedShardedRound, rd.B_round = 671 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 680) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r5_ok (exists_boostedShards_append (chunk_B05a_valid) chunk_B05b_valid)

def bounds_r6 : List (ℚ × ℚ) := bounds_B06a ++ bounds_B06b
theorem cover_r6_ok : checkWCoverQuartic 19 bounds_r6 = true := by native_decide
theorem round_r6_exists : ∃ rd : BoostedShardedRound, rd.B_round = (1339 / 2) ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 671) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r6_ok (exists_boostedShards_append (chunk_B06a_valid) chunk_B06b_valid)

def bounds_r7 : List (ℚ × ℚ) := bounds_B07a ++ bounds_B07b
theorem cover_r7_ok : checkWCoverQuartic 19 bounds_r7 = true := by native_decide
theorem round_r7_exists : ∃ rd : BoostedShardedRound, rd.B_round = 669 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some (1339 / 2)) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r7_ok (exists_boostedShards_append (chunk_B07a_valid) chunk_B07b_valid)

def bounds_r8 : List (ℚ × ℚ) := bounds_N08a ++ bounds_N08b ++ bounds_N08c ++ bounds_N08d ++ bounds_N08e
theorem cover_r8_ok : checkWCoverQuartic 19 bounds_r8 = true := by native_decide
theorem round_r8_exists : ∃ rd : N2ShardedRound, rd.B_round = (1329 / 2) ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 669) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r8_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N08a_valid) chunk_N08b_valid) chunk_N08c_valid) chunk_N08d_valid) chunk_N08e_valid)

def bounds_r9 : List (ℚ × ℚ) := bounds_N09a ++ bounds_N09b ++ bounds_N09c ++ bounds_N09d ++ bounds_N09e
theorem cover_r9_ok : checkWCoverQuartic 19 bounds_r9 = true := by native_decide
theorem round_r9_exists : ∃ rd : N2ShardedRound, rd.B_round = 660 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some (1329 / 2)) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r9_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N09a_valid) chunk_N09b_valid) chunk_N09c_valid) chunk_N09d_valid) chunk_N09e_valid)

def bounds_r10 : List (ℚ × ℚ) := bounds_N10a ++ bounds_N10b ++ bounds_N10c ++ bounds_N10d ++ bounds_N10e ++ bounds_N10f ++ bounds_N10g ++ bounds_N10h
theorem cover_r10_ok : checkWCoverQuartic 19 bounds_r10 = true := by native_decide
theorem round_r10_exists : ∃ rd : N2ShardedRound, rd.B_round = 651 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 660) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r10_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N10a_valid) chunk_N10b_valid) chunk_N10c_valid) chunk_N10d_valid) chunk_N10e_valid) chunk_N10f_valid) chunk_N10g_valid) chunk_N10h_valid)

def bounds_r11 : List (ℚ × ℚ) := bounds_N11a ++ bounds_N11b ++ bounds_N11c ++ bounds_N11d ++ bounds_N11e ++ bounds_N11f ++ bounds_N11g ++ bounds_N11h ++ bounds_N11i ++ bounds_N11j ++ bounds_N11k ++ bounds_N11l ++ bounds_N11m ++ bounds_N11n
theorem cover_r11_ok : checkWCoverQuartic 19 bounds_r11 = true := by native_decide
theorem round_r11_exists : ∃ rd : N2ShardedRound, rd.B_round = 635 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 651) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r11_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N11a_valid) chunk_N11b_valid) chunk_N11c_valid) chunk_N11d_valid) chunk_N11e_valid) chunk_N11f_valid) chunk_N11g_valid) chunk_N11h_valid) chunk_N11i_valid) chunk_N11j_valid) chunk_N11k_valid) chunk_N11l_valid) chunk_N11m_valid) chunk_N11n_valid)

def bounds_r12 : List (ℚ × ℚ) := bounds_N12a ++ bounds_N12b ++ bounds_N12c ++ bounds_N12d ++ bounds_N12e ++ bounds_N12f ++ bounds_N12g ++ bounds_N12h ++ bounds_N12i ++ bounds_N12j ++ bounds_N12k
theorem cover_r12_ok : checkWCoverQuartic 19 bounds_r12 = true := by native_decide
theorem round_r12_exists : ∃ rd : N2ShardedRound, rd.B_round = 628 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 635) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r12_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N12a_valid) chunk_N12b_valid) chunk_N12c_valid) chunk_N12d_valid) chunk_N12e_valid) chunk_N12f_valid) chunk_N12g_valid) chunk_N12h_valid) chunk_N12i_valid) chunk_N12j_valid) chunk_N12k_valid)

def bounds_r13 : List (ℚ × ℚ) := bounds_N13a ++ bounds_N13b ++ bounds_N13c ++ bounds_N13d ++ bounds_N13e
theorem cover_r13_ok : checkWCoverQuartic 19 bounds_r13 = true := by native_decide
theorem round_r13_exists : ∃ rd : N2ShardedRound, rd.B_round = 626 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 628) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r13_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N13a_valid) chunk_N13b_valid) chunk_N13c_valid) chunk_N13d_valid) chunk_N13e_valid)

def bounds_r14 : List (ℚ × ℚ) := bounds_N14a ++ bounds_N14b ++ bounds_N14c ++ bounds_N14d ++ bounds_N14e ++ bounds_N14f
theorem cover_r14_ok : checkWCoverQuartic 19 bounds_r14 = true := by native_decide
theorem round_r14_exists : ∃ rd : N2ShardedRound, rd.B_round = (2499 / 4) ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 626) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r14_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N14a_valid) chunk_N14b_valid) chunk_N14c_valid) chunk_N14d_valid) chunk_N14e_valid) chunk_N14f_valid)

def B_ign_n2_19 : ℚ := 669

theorem rounds_boost_19_exists :
    ∃ rds : List BoostedShardedRound,
      BoostedLadderValid 19 capN2_19 pddCtx_n2_19 B_ign_n2_19 none rds := by
  rcases round_r0_exists with ⟨r0, hr0, hv0⟩
  rcases round_r1_exists with ⟨r1, hr1, hv1⟩
  rcases round_r2_exists with ⟨r2, hr2, hv2⟩
  rcases round_r3_exists with ⟨r3, hr3, hv3⟩
  rcases round_r4_exists with ⟨r4, hr4, hv4⟩
  rcases round_r5_exists with ⟨r5, hr5, hv5⟩
  rcases round_r6_exists with ⟨r6, hr6, hv6⟩
  rcases round_r7_exists with ⟨r7, hr7, hv7⟩
  refine ⟨[r0, r1, r2, r3, r4, r5, r6, r7], hv0, ?_⟩
  rw [hr0]; refine ⟨hv1, ?_⟩
  rw [hr1]; refine ⟨hv2, ?_⟩
  rw [hr2]; refine ⟨hv3, ?_⟩
  rw [hr3]; refine ⟨hv4, ?_⟩
  rw [hr4]; refine ⟨hv5, ?_⟩
  rw [hr5]; refine ⟨hv6, ?_⟩
  rw [hr6]; refine ⟨hv7, ?_⟩
  rw [hr7]; first | exact le_rfl | decide

theorem rounds_n2_19_exists :
    ∃ rds : List N2ShardedRound,
      N2ShardedLadderValid 19 capN2_19 pddCtx_n2_19 B_target_n2_19 (some B_ign_n2_19) rds := by
  rcases round_r8_exists with ⟨r8, hr8, hv8⟩
  rcases round_r9_exists with ⟨r9, hr9, hv9⟩
  rcases round_r10_exists with ⟨r10, hr10, hv10⟩
  rcases round_r11_exists with ⟨r11, hr11, hv11⟩
  rcases round_r12_exists with ⟨r12, hr12, hv12⟩
  rcases round_r13_exists with ⟨r13, hr13, hv13⟩
  rcases round_r14_exists with ⟨r14, hr14, hv14⟩
  refine ⟨[r8, r9, r10, r11, r12, r13, r14], hv8, ?_⟩
  rw [hr8]; refine ⟨hv9, ?_⟩
  rw [hr9]; refine ⟨hv10, ?_⟩
  rw [hr10]; refine ⟨hv11, ?_⟩
  rw [hr11]; refine ⟨hv12, ?_⟩
  rw [hr12]; refine ⟨hv13, ?_⟩
  rw [hr13]; refine ⟨hv14, ?_⟩
  rw [hr14]; first | exact le_rfl | decide

private theorem nqFloor_n2_19_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560) (hB : B_target_n2_19 ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n2_19 ≤ pc.primes.prod := by
  have hlt1 : Real.log ((232792560 * NQ_floor_n2_19 : ℕ) : ℝ) < (B_target_n2_19 : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n2_19_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n2_19 : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log ((232792560 * NQ_floor_n2_19 : ℕ) : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < ((232792560 * NQ_floor_n2_19 : ℕ) : ℝ) := by unfold NQ_floor_n2_19; positivity
  have hpos2 : (0 : ℝ) < ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : ((232792560 * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n2_19 : ℝ) := by unfold B_target_n2_19; norm_num
    linarith
  have hmul_lt : ((232792560 * NQ_floor_n2_19 : ℕ) : ℝ) < ((232792560 * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : 232792560 * NQ_floor_n2_19 < 232792560 * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N2_19_624_of_primeCert
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_R5.genumCaps19_n2_r5)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  by
  rcases rounds_boost_19_exists with ⟨rb, hrb⟩
  rcases rounds_n2_19_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_19 (hasCapSound_capN2_19 hgen)
    rb rn B_ign_n2_19 B_target_n2_19 pc facs_n2_19 hprime (hpcD ▸ facs_n2_19_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_19_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_19_le_prod pc hpcD hB_cert hprime) hrn)
    hD hq

theorem lonelyRunnerPosInt_N2_19_624_of_primeCert_noImproper
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_R5.genumCaps19_n2_r5)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 19 → ℕ, ¬ isImproper (19 + 1) q w) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  by
  rcases rounds_boost_19_exists with ⟨rb, hrb⟩
  rcases rounds_n2_19_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_19 (hasCapSound_capN2_19 hgen)
    rb rn B_ign_n2_19 B_target_n2_19 pc facs_n2_19 hprime (hpcD ▸ facs_n2_19_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_19_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_19_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

end LonelyRunner.StagedCellsN2Delta20_624
