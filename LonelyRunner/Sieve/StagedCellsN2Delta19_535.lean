import LonelyRunner.Sieve.StagedCellsN2Delta19_535_Base
import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B00
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B01
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B02
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B03a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B03b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B04a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B04b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_B05
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N06
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N07a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N07b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N07c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N08a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N08b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N09a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N09b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N10a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N10b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N11a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N11b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N12a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N12b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N12c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N12d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N13a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N13b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N13c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N13d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N13e
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N14a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N14b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N14c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N14d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N14e
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N15a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N15b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N15c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N15d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N15e
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N16a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N16b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N16c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N16d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N16e
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N16f
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17e
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17f
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N17g
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18a
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18b
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18c
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18d
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18e
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18f
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18g
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18h
import LonelyRunner.Sieve.StagedCellsN2Delta19_535_N18i

namespace LonelyRunner.StagedCellsN2Delta19_535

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
theorem round_r1_exists : ∃ rd : BoostedShardedRound, rd.B_round = 664 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 692) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r1_ok (chunk_B01_valid)

def bounds_r2 : List (ℚ × ℚ) := bounds_B02
theorem cover_r2_ok : checkWCoverQuartic 18 bounds_r2 = true := by native_decide
theorem round_r2_exists : ∃ rd : BoostedShardedRound, rd.B_round = 655 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 664) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r2_ok (chunk_B02_valid)

def bounds_r3 : List (ℚ × ℚ) := bounds_B03a ++ bounds_B03b
theorem cover_r3_ok : checkWCoverQuartic 18 bounds_r3 = true := by native_decide
theorem round_r3_exists : ∃ rd : BoostedShardedRound, rd.B_round = 618 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 655) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r3_ok (exists_boostedShards_append (chunk_B03a_valid) chunk_B03b_valid)

def bounds_r4 : List (ℚ × ℚ) := bounds_B04a ++ bounds_B04b
theorem cover_r4_ok : checkWCoverQuartic 18 bounds_r4 = true := by native_decide
theorem round_r4_exists : ∃ rd : BoostedShardedRound, rd.B_round = 592 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 618) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r4_ok (exists_boostedShards_append (chunk_B04a_valid) chunk_B04b_valid)

def bounds_r5 : List (ℚ × ℚ) := bounds_B05
theorem cover_r5_ok : checkWCoverQuartic 18 bounds_r5 = true := by native_decide
theorem round_r5_exists : ∃ rd : BoostedShardedRound, rd.B_round = 586 ∧ BoostedShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 592) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r5_ok (chunk_B05_valid)

def bounds_r6 : List (ℚ × ℚ) := bounds_N06
theorem cover_r6_ok : checkWCoverQuartic 18 bounds_r6 = true := by native_decide
theorem round_r6_exists : ∃ rd : N2ShardedRound, rd.B_round = 582 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 586) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r6_ok (chunk_N06_valid)

def bounds_r7 : List (ℚ × ℚ) := bounds_N07a ++ bounds_N07b ++ bounds_N07c
theorem cover_r7_ok : checkWCoverQuartic 18 bounds_r7 = true := by native_decide
theorem round_r7_exists : ∃ rd : N2ShardedRound, rd.B_round = 576 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 582) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r7_ok (exists_n2Shards_append (exists_n2Shards_append (chunk_N07a_valid) chunk_N07b_valid) chunk_N07c_valid)

def bounds_r8 : List (ℚ × ℚ) := bounds_N08a ++ bounds_N08b
theorem cover_r8_ok : checkWCoverQuartic 18 bounds_r8 = true := by native_decide
theorem round_r8_exists : ∃ rd : N2ShardedRound, rd.B_round = 573 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 576) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r8_ok (exists_n2Shards_append (chunk_N08a_valid) chunk_N08b_valid)

def bounds_r9 : List (ℚ × ℚ) := bounds_N09a ++ bounds_N09b
theorem cover_r9_ok : checkWCoverQuartic 18 bounds_r9 = true := by native_decide
theorem round_r9_exists : ∃ rd : N2ShardedRound, rd.B_round = 570 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 573) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r9_ok (exists_n2Shards_append (chunk_N09a_valid) chunk_N09b_valid)

def bounds_r10 : List (ℚ × ℚ) := bounds_N10a ++ bounds_N10b
theorem cover_r10_ok : checkWCoverQuartic 18 bounds_r10 = true := by native_decide
theorem round_r10_exists : ∃ rd : N2ShardedRound, rd.B_round = 567 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 570) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r10_ok (exists_n2Shards_append (chunk_N10a_valid) chunk_N10b_valid)

def bounds_r11 : List (ℚ × ℚ) := bounds_N11a ++ bounds_N11b
theorem cover_r11_ok : checkWCoverQuartic 18 bounds_r11 = true := by native_decide
theorem round_r11_exists : ∃ rd : N2ShardedRound, rd.B_round = 564 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 567) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r11_ok (exists_n2Shards_append (chunk_N11a_valid) chunk_N11b_valid)

def bounds_r12 : List (ℚ × ℚ) := bounds_N12a ++ bounds_N12b ++ bounds_N12c ++ bounds_N12d
theorem cover_r12_ok : checkWCoverQuartic 18 bounds_r12 = true := by native_decide
theorem round_r12_exists : ∃ rd : N2ShardedRound, rd.B_round = 558 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 564) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r12_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N12a_valid) chunk_N12b_valid) chunk_N12c_valid) chunk_N12d_valid)

def bounds_r13 : List (ℚ × ℚ) := bounds_N13a ++ bounds_N13b ++ bounds_N13c ++ bounds_N13d ++ bounds_N13e
theorem cover_r13_ok : checkWCoverQuartic 18 bounds_r13 = true := by native_decide
theorem round_r13_exists : ∃ rd : N2ShardedRound, rd.B_round = 552 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 558) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r13_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N13a_valid) chunk_N13b_valid) chunk_N13c_valid) chunk_N13d_valid) chunk_N13e_valid)

def bounds_r14 : List (ℚ × ℚ) := bounds_N14a ++ bounds_N14b ++ bounds_N14c ++ bounds_N14d ++ bounds_N14e
theorem cover_r14_ok : checkWCoverQuartic 18 bounds_r14 = true := by native_decide
theorem round_r14_exists : ∃ rd : N2ShardedRound, rd.B_round = 546 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 552) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r14_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N14a_valid) chunk_N14b_valid) chunk_N14c_valid) chunk_N14d_valid) chunk_N14e_valid)

def bounds_r15 : List (ℚ × ℚ) := bounds_N15a ++ bounds_N15b ++ bounds_N15c ++ bounds_N15d ++ bounds_N15e
theorem cover_r15_ok : checkWCoverQuartic 18 bounds_r15 = true := by native_decide
theorem round_r15_exists : ∃ rd : N2ShardedRound, rd.B_round = 542 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 546) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r15_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N15a_valid) chunk_N15b_valid) chunk_N15c_valid) chunk_N15d_valid) chunk_N15e_valid)

def bounds_r16 : List (ℚ × ℚ) := bounds_N16a ++ bounds_N16b ++ bounds_N16c ++ bounds_N16d ++ bounds_N16e ++ bounds_N16f
theorem cover_r16_ok : checkWCoverQuartic 18 bounds_r16 = true := by native_decide
theorem round_r16_exists : ∃ rd : N2ShardedRound, rd.B_round = 539 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 542) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r16_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N16a_valid) chunk_N16b_valid) chunk_N16c_valid) chunk_N16d_valid) chunk_N16e_valid) chunk_N16f_valid)

def bounds_r17 : List (ℚ × ℚ) := bounds_N17a ++ bounds_N17b ++ bounds_N17c ++ bounds_N17d ++ bounds_N17e ++ bounds_N17f ++ bounds_N17g
theorem cover_r17_ok : checkWCoverQuartic 18 bounds_r17 = true := by native_decide
theorem round_r17_exists : ∃ rd : N2ShardedRound, rd.B_round = 537 ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 539) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r17_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N17a_valid) chunk_N17b_valid) chunk_N17c_valid) chunk_N17d_valid) chunk_N17e_valid) chunk_N17f_valid) chunk_N17g_valid)

def bounds_r18 : List (ℚ × ℚ) := bounds_N18a ++ bounds_N18b ++ bounds_N18c ++ bounds_N18d ++ bounds_N18e ++ bounds_N18f ++ bounds_N18g ++ bounds_N18h ++ bounds_N18i
theorem cover_r18_ok : checkWCoverQuartic 18 bounds_r18 = true := by native_decide
theorem round_r18_exists : ∃ rd : N2ShardedRound, rd.B_round = (5359 / 10) ∧ N2ShardedRoundValid 18 capN2_18 pddCtx_n2_18 (some 537) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r18_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N18a_valid) chunk_N18b_valid) chunk_N18c_valid) chunk_N18d_valid) chunk_N18e_valid) chunk_N18f_valid) chunk_N18g_valid) chunk_N18h_valid) chunk_N18i_valid)

def B_ign_n2_18 : ℚ := 586

theorem rounds_boost_18_exists :
    ∃ rds : List BoostedShardedRound,
      BoostedLadderValid 18 capN2_18 pddCtx_n2_18 B_ign_n2_18 none rds := by
  rcases round_r0_exists with ⟨r0, hr0, hv0⟩
  rcases round_r1_exists with ⟨r1, hr1, hv1⟩
  rcases round_r2_exists with ⟨r2, hr2, hv2⟩
  rcases round_r3_exists with ⟨r3, hr3, hv3⟩
  rcases round_r4_exists with ⟨r4, hr4, hv4⟩
  rcases round_r5_exists with ⟨r5, hr5, hv5⟩
  refine ⟨[r0, r1, r2, r3, r4, r5], hv0, ?_⟩
  rw [hr0]; refine ⟨hv1, ?_⟩
  rw [hr1]; refine ⟨hv2, ?_⟩
  rw [hr2]; refine ⟨hv3, ?_⟩
  rw [hr3]; refine ⟨hv4, ?_⟩
  rw [hr4]; refine ⟨hv5, ?_⟩
  rw [hr5]; first | exact le_rfl | decide

theorem rounds_n2_18_exists :
    ∃ rds : List N2ShardedRound,
      N2ShardedLadderValid 18 capN2_18 pddCtx_n2_18 B_target_n2_18 (some B_ign_n2_18) rds := by
  rcases round_r6_exists with ⟨r6, hr6, hv6⟩
  rcases round_r7_exists with ⟨r7, hr7, hv7⟩
  rcases round_r8_exists with ⟨r8, hr8, hv8⟩
  rcases round_r9_exists with ⟨r9, hr9, hv9⟩
  rcases round_r10_exists with ⟨r10, hr10, hv10⟩
  rcases round_r11_exists with ⟨r11, hr11, hv11⟩
  rcases round_r12_exists with ⟨r12, hr12, hv12⟩
  rcases round_r13_exists with ⟨r13, hr13, hv13⟩
  rcases round_r14_exists with ⟨r14, hr14, hv14⟩
  rcases round_r15_exists with ⟨r15, hr15, hv15⟩
  rcases round_r16_exists with ⟨r16, hr16, hv16⟩
  rcases round_r17_exists with ⟨r17, hr17, hv17⟩
  rcases round_r18_exists with ⟨r18, hr18, hv18⟩
  refine ⟨[r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18], hv6, ?_⟩
  rw [hr6]; refine ⟨hv7, ?_⟩
  rw [hr7]; refine ⟨hv8, ?_⟩
  rw [hr8]; refine ⟨hv9, ?_⟩
  rw [hr9]; refine ⟨hv10, ?_⟩
  rw [hr10]; refine ⟨hv11, ?_⟩
  rw [hr11]; refine ⟨hv12, ?_⟩
  rw [hr12]; refine ⟨hv13, ?_⟩
  rw [hr13]; refine ⟨hv14, ?_⟩
  rw [hr14]; refine ⟨hv15, ?_⟩
  rw [hr15]; refine ⟨hv16, ?_⟩
  rw [hr16]; refine ⟨hv17, ?_⟩
  rw [hr17]; refine ⟨hv18, ?_⟩
  rw [hr18]; first | exact le_rfl | decide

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
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by
  rcases rounds_boost_18_exists with ⟨rb, hrb⟩
  rcases rounds_n2_18_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_18 (hasCapSound_capN2_18 hgen)
    rb rn B_ign_n2_18 B_target_n2_18 pc facs_n2_18 hprime (hpcD ▸ facs_n2_18_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrn)
    hD hq

theorem lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper (18 + 1) q w) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by
  rcases rounds_boost_18_exists with ⟨rb, hrb⟩
  rcases rounds_n2_18_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_18 (hasCapSound_capN2_18 hgen)
    rb rn B_ign_n2_18 B_target_n2_18 pc facs_n2_18 hprime (hpcD ▸ facs_n2_18_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_18_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

def primes_n2_18_p_gt_19 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571]
def primeCert_n2_18_p_gt_19 : W17QuarticPrimeCert :=
  ⟨232792560, (5359 / 10), primes_n2_18_p_gt_19, 536, 0, 0, 1, 6302450399153605893010712400140435852922179562118822425792471551411646137998937689889597926910244425830424820497760941985605451938809149668265634835613769863173671205991411411539368805651994908136809271355101924037110789015454377241680⟩
theorem primeCert_n2_18_p_gt_19_ok : primeCert_n2_18_p_gt_19.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_18_p_gt_19
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_gt_19.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_gt_19 rfl le_rfl primeCert_n2_18_p_gt_19_ok hD hq

def primes_n2_18_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739]
def primeCert_n2_18_p_ge_211 : W17QuarticPrimeCert :=
  ⟨232792560, (5359 / 10), primes_n2_18_p_ge_211, 536, 0, 0, 1, 116641490014268868906226656431604868525701541695288026426596198411097921609215076767367120672306473166815788844084177197436857102230775751546743579379373033450979812650610466554276350158860696594032349319504107444459950022293838028720⟩
theorem primeCert_n2_18_p_ge_211_ok : primeCert_n2_18_p_ge_211.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_18_p_ge_211
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_ge_211 rfl le_rfl primeCert_n2_18_p_ge_211_ok hD hq

def primes_n2_18_p_ge_331 : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857]
def primeCert_n2_18_p_ge_331 : W17QuarticPrimeCert :=
  ⟨232792560, (5359 / 10), primes_n2_18_p_ge_331, 536, 0, 0, 1, 1049830678670536083274453501135287110036643674963290502066657428089058625963582659744130753303330542045227559994014451853087406219064445997168848434957392528499036128278060167528650673627726221346162389681831075382564217070582332370320⟩
theorem primeCert_n2_18_p_ge_331_ok : primeCert_n2_18_p_ge_331.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_18_p_ge_331
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_18_p_ge_331.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_N2_18_of_primeCert hprev hgen primeCert_n2_18_p_ge_331 rfl le_rfl primeCert_n2_18_p_ge_331_ok hD hq

end LonelyRunner.StagedCellsN2Delta19_535
