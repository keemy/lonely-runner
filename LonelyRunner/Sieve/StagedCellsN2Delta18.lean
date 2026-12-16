import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta18_B00
import LonelyRunner.Sieve.StagedCellsN2Delta18_B01
import LonelyRunner.Sieve.StagedCellsN2Delta18_B02
import LonelyRunner.Sieve.StagedCellsN2Delta18_B03
import LonelyRunner.Sieve.StagedCellsN2Delta18_N04a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N04b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N05a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N05b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N06a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N06b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N07a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N07b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N08a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N08b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N09a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N09b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N10a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N10b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N10c
import LonelyRunner.Sieve.StagedCellsN2Delta18_N11a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N11b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N11c
import LonelyRunner.Sieve.StagedCellsN2Delta18_N11d
import LonelyRunner.Sieve.StagedCellsN2Delta18_N12a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N12b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N12c
import LonelyRunner.Sieve.StagedCellsN2Delta18_N12d
import LonelyRunner.Sieve.StagedCellsN2Delta18_N12e
import LonelyRunner.Sieve.StagedCellsN2Delta18_N12f
import LonelyRunner.Sieve.StagedCellsN2Delta18_N13a
import LonelyRunner.Sieve.StagedCellsN2Delta18_N13b
import LonelyRunner.Sieve.StagedCellsN2Delta18_N13c
import LonelyRunner.Sieve.StagedCellsN2Delta18_N13d

namespace LonelyRunner.StagedCellsN2Delta18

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
theorem cover_r0_ok : checkWCoverQuartic 17 bounds_r0 = true := by native_decide
theorem round_r0_exists : ∃ rd : BoostedShardedRound, rd.B_round = 590 ∧ BoostedShardedRoundValid 17 capN2_17 pddCtx_n2_17 none rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r0_ok (chunk_B00_valid)

def bounds_r1 : List (ℚ × ℚ) := bounds_B01
theorem cover_r1_ok : checkWCoverQuartic 17 bounds_r1 = true := by native_decide
theorem round_r1_exists : ∃ rd : BoostedShardedRound, rd.B_round = 545 ∧ BoostedShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 590) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r1_ok (chunk_B01_valid)

def bounds_r2 : List (ℚ × ℚ) := bounds_B02
theorem cover_r2_ok : checkWCoverQuartic 17 bounds_r2 = true := by native_decide
theorem round_r2_exists : ∃ rd : BoostedShardedRound, rd.B_round = 510 ∧ BoostedShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 545) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r2_ok (chunk_B02_valid)

def bounds_r3 : List (ℚ × ℚ) := bounds_B03
theorem cover_r3_ok : checkWCoverQuartic 17 bounds_r3 = true := by native_decide
theorem round_r3_exists : ∃ rd : BoostedShardedRound, rd.B_round = 503 ∧ BoostedShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 510) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r3_ok (chunk_B03_valid)

def bounds_r4 : List (ℚ × ℚ) := bounds_N04a ++ bounds_N04b
theorem cover_r4_ok : checkWCoverQuartic 17 bounds_r4 = true := by native_decide
theorem round_r4_exists : ∃ rd : N2ShardedRound, rd.B_round = 499 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 503) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r4_ok (exists_n2Shards_append (chunk_N04a_valid) chunk_N04b_valid)

def bounds_r5 : List (ℚ × ℚ) := bounds_N05a ++ bounds_N05b
theorem cover_r5_ok : checkWCoverQuartic 17 bounds_r5 = true := by native_decide
theorem round_r5_exists : ∃ rd : N2ShardedRound, rd.B_round = 496 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 499) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r5_ok (exists_n2Shards_append (chunk_N05a_valid) chunk_N05b_valid)

def bounds_r6 : List (ℚ × ℚ) := bounds_N06a ++ bounds_N06b
theorem cover_r6_ok : checkWCoverQuartic 17 bounds_r6 = true := by native_decide
theorem round_r6_exists : ∃ rd : N2ShardedRound, rd.B_round = 494 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 496) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r6_ok (exists_n2Shards_append (chunk_N06a_valid) chunk_N06b_valid)

def bounds_r7 : List (ℚ × ℚ) := bounds_N07a ++ bounds_N07b
theorem cover_r7_ok : checkWCoverQuartic 17 bounds_r7 = true := by native_decide
theorem round_r7_exists : ∃ rd : N2ShardedRound, rd.B_round = 492 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 494) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r7_ok (exists_n2Shards_append (chunk_N07a_valid) chunk_N07b_valid)

def bounds_r8 : List (ℚ × ℚ) := bounds_N08a ++ bounds_N08b
theorem cover_r8_ok : checkWCoverQuartic 17 bounds_r8 = true := by native_decide
theorem round_r8_exists : ∃ rd : N2ShardedRound, rd.B_round = 489 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 492) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r8_ok (exists_n2Shards_append (chunk_N08a_valid) chunk_N08b_valid)

def bounds_r9 : List (ℚ × ℚ) := bounds_N09a ++ bounds_N09b
theorem cover_r9_ok : checkWCoverQuartic 17 bounds_r9 = true := by native_decide
theorem round_r9_exists : ∃ rd : N2ShardedRound, rd.B_round = 486 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 489) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r9_ok (exists_n2Shards_append (chunk_N09a_valid) chunk_N09b_valid)

def bounds_r10 : List (ℚ × ℚ) := bounds_N10a ++ bounds_N10b ++ bounds_N10c
theorem cover_r10_ok : checkWCoverQuartic 17 bounds_r10 = true := by native_decide
theorem round_r10_exists : ∃ rd : N2ShardedRound, rd.B_round = 482 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 486) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r10_ok (exists_n2Shards_append (exists_n2Shards_append (chunk_N10a_valid) chunk_N10b_valid) chunk_N10c_valid)

def bounds_r11 : List (ℚ × ℚ) := bounds_N11a ++ bounds_N11b ++ bounds_N11c ++ bounds_N11d
theorem cover_r11_ok : checkWCoverQuartic 17 bounds_r11 = true := by native_decide
theorem round_r11_exists : ∃ rd : N2ShardedRound, rd.B_round = 478 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 482) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r11_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N11a_valid) chunk_N11b_valid) chunk_N11c_valid) chunk_N11d_valid)

def bounds_r12 : List (ℚ × ℚ) := bounds_N12a ++ bounds_N12b ++ bounds_N12c ++ bounds_N12d ++ bounds_N12e ++ bounds_N12f
theorem cover_r12_ok : checkWCoverQuartic 17 bounds_r12 = true := by native_decide
theorem round_r12_exists : ∃ rd : N2ShardedRound, rd.B_round = 471 ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 478) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r12_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N12a_valid) chunk_N12b_valid) chunk_N12c_valid) chunk_N12d_valid) chunk_N12e_valid) chunk_N12f_valid)

def bounds_r13 : List (ℚ × ℚ) := bounds_N13a ++ bounds_N13b ++ bounds_N13c ++ bounds_N13d
theorem cover_r13_ok : checkWCoverQuartic 17 bounds_r13 = true := by native_decide
theorem round_r13_exists : ∃ rd : N2ShardedRound, rd.B_round = (933 / 2) ∧ N2ShardedRoundValid 17 capN2_17 pddCtx_n2_17 (some 471) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r13_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N13a_valid) chunk_N13b_valid) chunk_N13c_valid) chunk_N13d_valid)

def B_ign_n2_17 : ℚ := 503

theorem rounds_boost_17_exists :
    ∃ rds : List BoostedShardedRound,
      BoostedLadderValid 17 capN2_17 pddCtx_n2_17 B_ign_n2_17 none rds := by
  rcases round_r0_exists with ⟨r0, hr0, hv0⟩
  rcases round_r1_exists with ⟨r1, hr1, hv1⟩
  rcases round_r2_exists with ⟨r2, hr2, hv2⟩
  rcases round_r3_exists with ⟨r3, hr3, hv3⟩
  refine ⟨[r0, r1, r2, r3], hv0, ?_⟩
  rw [hr0]; refine ⟨hv1, ?_⟩
  rw [hr1]; refine ⟨hv2, ?_⟩
  rw [hr2]; refine ⟨hv3, ?_⟩
  rw [hr3]; first | exact le_rfl | decide

theorem rounds_n2_17_exists :
    ∃ rds : List N2ShardedRound,
      N2ShardedLadderValid 17 capN2_17 pddCtx_n2_17 B_target_n2_17 (some B_ign_n2_17) rds := by
  rcases round_r4_exists with ⟨r4, hr4, hv4⟩
  rcases round_r5_exists with ⟨r5, hr5, hv5⟩
  rcases round_r6_exists with ⟨r6, hr6, hv6⟩
  rcases round_r7_exists with ⟨r7, hr7, hv7⟩
  rcases round_r8_exists with ⟨r8, hr8, hv8⟩
  rcases round_r9_exists with ⟨r9, hr9, hv9⟩
  rcases round_r10_exists with ⟨r10, hr10, hv10⟩
  rcases round_r11_exists with ⟨r11, hr11, hv11⟩
  rcases round_r12_exists with ⟨r12, hr12, hv12⟩
  rcases round_r13_exists with ⟨r13, hr13, hv13⟩
  refine ⟨[r4, r5, r6, r7, r8, r9, r10, r11, r12, r13], hv4, ?_⟩
  rw [hr4]; refine ⟨hv5, ?_⟩
  rw [hr5]; refine ⟨hv6, ?_⟩
  rw [hr6]; refine ⟨hv7, ?_⟩
  rw [hr7]; refine ⟨hv8, ?_⟩
  rw [hr8]; refine ⟨hv9, ?_⟩
  rw [hr9]; refine ⟨hv10, ?_⟩
  rw [hr10]; refine ⟨hv11, ?_⟩
  rw [hr11]; refine ⟨hv12, ?_⟩
  rw [hr12]; refine ⟨hv13, ?_⟩
  rw [hr13]; first | exact le_rfl | decide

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
  by
  rcases rounds_boost_17_exists with ⟨rb, hrb⟩
  rcases rounds_n2_17_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_17 (hasCapSound_capN2_17 hgen)
    rb rn B_ign_n2_17 B_target_n2_17 pc facs_n2_17 hprime (hpcD ▸ facs_n2_17_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_17_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_17_le_prod pc hpcD hB_cert hprime) hrn)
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
  by
  rcases rounds_boost_17_exists with ⟨rb, hrb⟩
  rcases rounds_n2_17_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_17 (hasCapSound_capN2_17 hgen)
    rb rn B_ign_n2_17 B_target_n2_17 pc facs_n2_17 hprime (hpcD ▸ facs_n2_17_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_17_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_17_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

def primes_n2_17_p_gt_18 : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491]
def primeCert_n2_17_p_gt_18 : W17QuarticPrimeCert :=
  ⟨12252240, (933 / 2), primes_n2_17_p_gt_18, 467, 0, 0, 1, 6004642490797585870467067086765052038148362409661882966552721877790554229167274354486742804590306534608512217968173506852351978456917356105581207497901152180135339678121282324162640328291712853542521938640⟩
theorem primeCert_n2_17_p_gt_18_ok : primeCert_n2_17_p_gt_18.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_17_p_gt_18
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_gt_18.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_gt_18 rfl le_rfl primeCert_n2_17_p_gt_18_ok hD hq

def primes_n2_17_p_ge_163 : List ℕ := [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]
def primeCert_n2_17_p_ge_163 : W17QuarticPrimeCert :=
  ⟨12252240, (933 / 2), primes_n2_17_p_ge_163, 467, 0, 0, 1, 934566204444519127015625645922569105880793832621982628023147515798071669167122168907880673545411535034558429031803111671049304730225584411978018461328598534611877034771219587901518679700606490032618569360⟩
theorem primeCert_n2_17_p_ge_163_ok : primeCert_n2_17_p_ge_163.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_17_p_ge_163
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_ge_163.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_ge_163 rfl le_rfl primeCert_n2_17_p_ge_163_ok hD hq

def primes_n2_17_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]
def primeCert_n2_17_p_ge_211 : W17QuarticPrimeCert :=
  ⟨12252240, (933 / 2), primes_n2_17_p_ge_211, 467, 0, 0, 1, 202871484190096283629874454993329427659243008127242417704675768476058892742298834673045706948707317557954846028924124752418893642554001626073370862418421122955840763176114966575259885846592621247238123440⟩
theorem primeCert_n2_17_p_ge_211_ok : primeCert_n2_17_p_ge_211.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_17_p_ge_211
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_ge_211 rfl le_rfl primeCert_n2_17_p_ge_211_ok hD hq

def primes_n2_17_p_ge_257 : List ℕ := [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
def primeCert_n2_17_p_ge_257 : W17QuarticPrimeCert :=
  ⟨12252240, (933 / 2), primes_n2_17_p_ge_257, 467, 0, 0, 1, 1892009836973966290097546254267689259556409621959895588673782575180943766017481087731096112529064104471144559973366738149094398192817457604455520730163528745677520217190666282167954439254293092978265830640⟩
theorem primeCert_n2_17_p_ge_257_ok : primeCert_n2_17_p_ge_257.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_17_p_ge_257
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_17_p_ge_257.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_N2_17_of_primeCert hprev hgen primeCert_n2_17_p_ge_257 rfl le_rfl primeCert_n2_17_p_ge_257_ok hD hq

end LonelyRunner.StagedCellsN2Delta18
