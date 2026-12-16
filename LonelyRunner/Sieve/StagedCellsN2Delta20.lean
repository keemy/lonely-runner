import LonelyRunner.Sieve.StagedCellsN2Delta20_Base
import LonelyRunner.Sieve.QuarticCertCodec
import LonelyRunner.Sieve.StagedCellsN2Delta20_B00
import LonelyRunner.Sieve.StagedCellsN2Delta20_B01
import LonelyRunner.Sieve.StagedCellsN2Delta20_B02
import LonelyRunner.Sieve.StagedCellsN2Delta20_B03
import LonelyRunner.Sieve.StagedCellsN2Delta20_B04a
import LonelyRunner.Sieve.StagedCellsN2Delta20_B04b
import LonelyRunner.Sieve.StagedCellsN2Delta20_B05a
import LonelyRunner.Sieve.StagedCellsN2Delta20_B05b
import LonelyRunner.Sieve.StagedCellsN2Delta20_B06a
import LonelyRunner.Sieve.StagedCellsN2Delta20_B06b
import LonelyRunner.Sieve.StagedCellsN2Delta20_B07a
import LonelyRunner.Sieve.StagedCellsN2Delta20_B07b
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08a
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08b
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08c
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08d
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08e
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08f
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08g
import LonelyRunner.Sieve.StagedCellsN2Delta20_N08h
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09a
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09b
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09c
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09d
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09e
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09f
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09g
import LonelyRunner.Sieve.StagedCellsN2Delta20_N09h
import LonelyRunner.Sieve.StagedCellsN2Delta20_N10a
import LonelyRunner.Sieve.StagedCellsN2Delta20_N10b
import LonelyRunner.Sieve.StagedCellsN2Delta20_N10c
import LonelyRunner.Sieve.StagedCellsN2Delta20_N10d
import LonelyRunner.Sieve.StagedCellsN2Delta20_N10e
import LonelyRunner.Sieve.StagedCellsN2Delta20_N10f

namespace LonelyRunner.StagedCellsN2Delta20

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
theorem round_r6_exists : ∃ rd : BoostedShardedRound, rd.B_round = 668 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 671) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r6_ok (exists_boostedShards_append (chunk_B06a_valid) chunk_B06b_valid)

def bounds_r7 : List (ℚ × ℚ) := bounds_B07a ++ bounds_B07b
theorem cover_r7_ok : checkWCoverQuartic 19 bounds_r7 = true := by native_decide
theorem round_r7_exists : ∃ rd : BoostedShardedRound, rd.B_round = 667 ∧ BoostedShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 668) rd :=
  exists_boostedShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r7_ok (exists_boostedShards_append (chunk_B07a_valid) chunk_B07b_valid)

def bounds_r8 : List (ℚ × ℚ) := bounds_N08a ++ bounds_N08b ++ bounds_N08c ++ bounds_N08d ++ bounds_N08e ++ bounds_N08f ++ bounds_N08g ++ bounds_N08h
theorem cover_r8_ok : checkWCoverQuartic 19 bounds_r8 = true := by native_decide
theorem round_r8_exists : ∃ rd : N2ShardedRound, rd.B_round = 651 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 667) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r8_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N08a_valid) chunk_N08b_valid) chunk_N08c_valid) chunk_N08d_valid) chunk_N08e_valid) chunk_N08f_valid) chunk_N08g_valid) chunk_N08h_valid)

def bounds_r9 : List (ℚ × ℚ) := bounds_N09a ++ bounds_N09b ++ bounds_N09c ++ bounds_N09d ++ bounds_N09e ++ bounds_N09f ++ bounds_N09g ++ bounds_N09h
theorem cover_r9_ok : checkWCoverQuartic 19 bounds_r9 = true := by native_decide
theorem round_r9_exists : ∃ rd : N2ShardedRound, rd.B_round = 635 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 651) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r9_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N09a_valid) chunk_N09b_valid) chunk_N09c_valid) chunk_N09d_valid) chunk_N09e_valid) chunk_N09f_valid) chunk_N09g_valid) chunk_N09h_valid)

def bounds_r10 : List (ℚ × ℚ) := bounds_N10a ++ bounds_N10b ++ bounds_N10c ++ bounds_N10d ++ bounds_N10e ++ bounds_N10f
theorem cover_r10_ok : checkWCoverQuartic 19 bounds_r10 = true := by native_decide
theorem round_r10_exists : ∃ rd : N2ShardedRound, rd.B_round = 628 ∧ N2ShardedRoundValid 19 capN2_19 pddCtx_n2_19 (some 635) rd :=
  exists_n2ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r10_ok (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (exists_n2Shards_append (chunk_N10a_valid) chunk_N10b_valid) chunk_N10c_valid) chunk_N10d_valid) chunk_N10e_valid) chunk_N10f_valid)

def B_ign_n2_19 : ℚ := 667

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
  refine ⟨[r8, r9, r10], hv8, ?_⟩
  rw [hr8]; refine ⟨hv9, ?_⟩
  rw [hr9]; refine ⟨hv10, ?_⟩
  rw [hr10]; first | exact le_rfl | decide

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

theorem lonelyRunnerPosInt_N2_19_of_primeCert
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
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

theorem lonelyRunnerPosInt_N2_19_of_primeCert_noImproper
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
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

def primes_n2_19_p_gt_20 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653]
def primeCert_n2_19_p_gt_20 : W17QuarticPrimeCert :=
  ⟨232792560, 628, primes_n2_19_p_gt_20, 628, 0, 0, 1, 7115741142400607473449415886045093954568088573276053217400008659152310496495365924380356792783383332477674917973882968261986228115385396781215214983387845523848506220206387722670715877908774509840244618443033661859501113696478459065759289487532319689779921214179545660389360⟩
theorem primeCert_n2_19_p_gt_20_ok : primeCert_n2_19_p_gt_20.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_19_p_gt_20
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_19_p_gt_20.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  lonelyRunnerPosInt_N2_19_of_primeCert hprev hgen primeCert_n2_19_p_gt_20 rfl le_rfl primeCert_n2_19_p_gt_20_ok hD hq

def primes_n2_19_p_ge_211 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829]
def primeCert_n2_19_p_ge_211 : W17QuarticPrimeCert :=
  ⟨232792560, 628, primes_n2_19_p_ge_211, 628, 0, 0, 1, 4248871938391396354062391165543929871953798179109877396036799456578894972208737465108474670501880034879550986505736147482620222353919166986064406239652082309961745205532898820746556875049752431320653140076808843319142603707976099223409870582754311426632145436252394010522160⟩
theorem primeCert_n2_19_p_ge_211_ok : primeCert_n2_19_p_ge_211.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_19_p_ge_211
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_19_p_ge_211.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  lonelyRunnerPosInt_N2_19_of_primeCert hprev hgen primeCert_n2_19_p_ge_211 rfl le_rfl primeCert_n2_19_p_ge_211_ok hD hq

def primes_n2_19_p_ge_347 : List ℕ := [347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967]
def primeCert_n2_19_p_ge_347 : W17QuarticPrimeCert :=
  ⟨232792560, 628, primes_n2_19_p_ge_347, 628, 0, 0, 1, 2291820539664403847815761553454486471204995394493369930808801574810812095870901684275683009969296880199221798947581981839195908849986850324962163089875525488231603748268765750693713945628881151575823162599661644589489824598130329495461746617492815726638438987485843910627920⟩
theorem primeCert_n2_19_p_ge_347_ok : primeCert_n2_19_p_ge_347.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_19_p_ge_347
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_19_p_ge_347.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  lonelyRunnerPosInt_N2_19_of_primeCert hprev hgen primeCert_n2_19_p_ge_347 rfl le_rfl primeCert_n2_19_p_ge_347_ok hD hq

end LonelyRunner.StagedCellsN2Delta20
