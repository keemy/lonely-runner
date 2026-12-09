module

public import FastGenum
public meta import FastGenum
public import LonelyRunner.Genum.OrbitsLow
public meta import LonelyRunner.Genum.OrbitsLow

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_11_2_5_0_3_5 : checkProfile 11 2 5 1 1464 1000 #[3, 5] (entries_11_2_5.map Prod.fst) = true := by native_decide
theorem p_11_2_5_0_3_3 : checkProfile 11 2 5 1 1464 1000 #[3, 3] (entries_11_2_5.map Prod.fst) = true := by native_decide
theorem p_11_2_7_0_3_5 : checkProfile 11 2 7 1 1464 1000 #[3, 5] #[] = true := by native_decide
theorem p_11_2_8_0_3_5 : checkProfile 11 2 8 1 1464 1000 #[3, 5] #[] = true := by native_decide
theorem p_11_3_4_0_3_3_3 : checkProfile 11 3 4 1 1464 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_11_3_7_97_3_5_7 : checkProfile 11 3 7 98 1464 1000 #[3, 5, 7] #[] = true := by native_decide
theorem p_11_3_9_127_3_5_9 : checkProfile 11 3 9 128 1464 1000 #[3, 5, 9] #[] = true := by native_decide
theorem p_11_3_11_157_3_5_11 : checkProfile 11 3 11 158 1464 1000 #[3, 5, 11] #[] = true := by native_decide
theorem p_11_4_7_600_5_5_5_7 : checkProfile 11 4 7 601 1464 1000 #[5, 5, 5, 7] #[] = true := by native_decide
theorem p_11_4_7_600_5_5_5_5 : checkProfile 11 4 7 601 1464 1000 #[5, 5, 5, 5] #[] = true := by native_decide
theorem p_12_2_4_0_3_3 : checkProfile 12 2 4 1 2230 1000 #[3, 3] (entries_12_2_4.map Prod.fst) = true := by native_decide
theorem p_12_2_5_0_3_3 : checkProfile 12 2 5 1 2230 1000 #[3, 3] #[] = true := by native_decide
theorem p_12_2_6_0_3_3 : checkProfile 12 2 6 1 2230 1000 #[3, 3] #[] = true := by native_decide
theorem p_12_3_4_0_3_3_3 : checkProfile 12 3 4 1 2230 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_12_3_7_60_3_3_7 : checkProfile 12 3 7 61 2230 1000 #[3, 3, 7] #[] = true := by native_decide
theorem p_12_3_7_60_3_5_5 : checkProfile 12 3 7 61 2230 1000 #[3, 5, 5] #[] = true := by native_decide
theorem p_12_3_9_75_3_3_9 : checkProfile 12 3 9 76 2230 1000 #[3, 3, 9] #[] = true := by native_decide
theorem p_12_3_11_93_3_3_11 : checkProfile 12 3 11 94 2230 1000 #[3, 3, 11] #[] = true := by native_decide
theorem p_12_4_7_470_3_5_5_7 : checkProfile 12 4 7 471 2230 1000 #[3, 5, 5, 7] #[] = true := by native_decide
theorem p_12_4_7_470_5_5_5_5 : checkProfile 12 4 7 471 2230 1000 #[5, 5, 5, 5] #[] = true := by native_decide
theorem p_12_4_8_525_3_5_7_7 : checkProfile 12 4 8 526 2230 1000 #[3, 5, 7, 7] #[] = true := by native_decide
theorem p_12_4_9_620_3_5_5_9 : checkProfile 12 4 9 621 2230 1000 #[3, 5, 5, 9] #[] = true := by native_decide
theorem p_12_4_9_620_3_7_7_7 : checkProfile 12 4 9 621 2230 1000 #[3, 7, 7, 7] #[] = true := by native_decide
theorem p_12_5_6_1785_5_5_5_5_5 : checkProfile 12 5 6 1786 2230 1000 #[5, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_12_5_6_1785_3_5_5_5_5 : checkProfile 12 5 6 1786 2230 1000 #[3, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_13_3_4_0_3_3_3 : checkProfile 13 3 4 1 3097 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_13_3_6_0_3_3_5 : checkProfile 13 3 6 1 3097 1000 #[3, 3, 5] (entries_13_3_6.map Prod.fst) = true := by native_decide
theorem p_13_3_6_0_3_3_3 : checkProfile 13 3 6 1 3097 1000 #[3, 3, 3] (entries_13_3_6.map Prod.fst) = true := by native_decide
theorem p_13_3_7_57_3_3_7 : checkProfile 13 3 7 58 3097 1000 #[3, 3, 7] #[] = true := by native_decide
theorem p_13_3_9_60_3_3_9 : checkProfile 13 3 9 61 3097 1000 #[3, 3, 9] #[] = true := by native_decide
theorem p_13_3_9_60_3_3_7 : checkProfile 13 3 9 61 3097 1000 #[3, 3, 7] #[] = true := by native_decide
theorem p_13_3_10_0_3_3_9 : checkProfile 13 3 10 1 3097 1000 #[3, 3, 9] #[] = true := by native_decide
theorem p_13_3_10_0_3_3_7 : checkProfile 13 3 10 1 3097 1000 #[3, 3, 7] #[] = true := by native_decide
theorem p_13_3_10_0_3_3_5 : checkProfile 13 3 10 1 3097 1000 #[3, 3, 5] #[] = true := by native_decide
theorem p_13_3_11_63_3_3_9 : checkProfile 13 3 11 64 3097 1000 #[3, 3, 9] #[] = true := by native_decide
theorem p_13_3_12_0_3_3_9 : checkProfile 13 3 12 1 3097 1000 #[3, 3, 9] #[] = true := by native_decide
theorem p_13_3_12_0_3_3_7 : checkProfile 13 3 12 1 3097 1000 #[3, 3, 7] #[] = true := by native_decide
theorem p_13_3_13_0_3_3_9 : checkProfile 13 3 13 1 3097 1000 #[3, 3, 9] #[] = true := by native_decide
theorem p_13_3_13_0_3_3_7 : checkProfile 13 3 13 1 3097 1000 #[3, 3, 7] #[] = true := by native_decide
theorem p_13_4_5_55_3_3_3_5 : checkProfile 13 4 5 56 3097 1000 #[3, 3, 3, 5] (entries_13_4_5.map Prod.fst) = true := by native_decide
theorem p_13_4_5_55_3_3_3_3 : checkProfile 13 4 5 56 3097 1000 #[3, 3, 3, 3] (entries_13_4_5.map Prod.fst) = true := by native_decide
theorem p_13_4_7_308_3_5_5_7 : checkProfile 13 4 7 309 3097 1000 #[3, 5, 5, 7] #[] = true := by native_decide
theorem p_13_4_7_308_3_3_5_7 : checkProfile 13 4 7 309 3097 1000 #[3, 3, 5, 7] #[] = true := by native_decide
theorem p_13_4_7_308_5_5_5_5 : checkProfile 13 4 7 309 3097 1000 #[5, 5, 5, 5] #[] = true := by native_decide
theorem p_13_4_7_308_3_5_5_5 : checkProfile 13 4 7 309 3097 1000 #[3, 5, 5, 5] #[] = true := by native_decide
theorem p_13_4_9_516_3_3_7_9 : checkProfile 13 4 9 517 3097 1000 #[3, 3, 7, 9] #[] = true := by native_decide
theorem p_13_5_6_1345_3_5_5_5_5 : checkProfile 13 5 6 1346 3097 1000 #[3, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_13_5_7_2208_5_5_5_5_7 : checkProfile 13 5 7 2209 3097 1000 #[5, 5, 5, 5, 7] #[] = true := by native_decide
theorem p_13_5_7_2208_3_5_5_5_7 : checkProfile 13 5 7 2209 3097 1000 #[3, 5, 5, 5, 7] #[] = true := by native_decide
theorem p_13_5_7_2208_5_5_5_5_5 : checkProfile 13 5 7 2209 3097 1000 #[5, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_14_3_4_0_3_3_3 : checkProfile 14 3 4 1 4066 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_14_3_5_0_3_3_5 : checkProfile 14 3 5 1 4066 1000 #[3, 3, 5] (entries_14_3_5.map Prod.fst) = true := by native_decide
theorem p_14_3_5_0_3_3_3 : checkProfile 14 3 5 1 4066 1000 #[3, 3, 3] (entries_14_3_5.map Prod.fst) = true := by native_decide
theorem p_14_3_7_0_3_3_5 : checkProfile 14 3 7 1 4066 1000 #[3, 3, 5] #[] = true := by native_decide
theorem p_14_3_7_0_3_3_3 : checkProfile 14 3 7 1 4066 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_14_3_8_0_3_3_5 : checkProfile 14 3 8 1 4066 1000 #[3, 3, 5] #[] = true := by native_decide
theorem p_14_3_8_0_3_3_3 : checkProfile 14 3 8 1 4066 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_14_3_9_0_3_3_5 : checkProfile 14 3 9 1 4066 1000 #[3, 3, 5] #[] = true := by native_decide
theorem p_14_3_9_0_3_3_3 : checkProfile 14 3 9 1 4066 1000 #[3, 3, 3] #[] = true := by native_decide
theorem p_14_3_10_0_3_3_5 : checkProfile 14 3 10 1 4066 1000 #[3, 3, 5] #[] = true := by native_decide
theorem p_14_3_11_0_3_3_5 : checkProfile 14 3 11 1 4066 1000 #[3, 3, 5] #[] = true := by native_decide
theorem p_14_4_5_0_3_3_3_5 : checkProfile 14 4 5 1 4066 1000 #[3, 3, 3, 5] (entries_14_4_5.map Prod.fst) = true := by native_decide
theorem p_14_4_5_0_3_3_3_3 : checkProfile 14 4 5 1 4066 1000 #[3, 3, 3, 3] (entries_14_4_5.map Prod.fst) = true := by native_decide
theorem p_14_4_8_315_3_3_7_7 : checkProfile 14 4 8 316 4066 1000 #[3, 3, 7, 7] #[] = true := by native_decide
theorem p_14_4_8_315_3_5_5_7 : checkProfile 14 4 8 316 4066 1000 #[3, 5, 5, 7] #[] = true := by native_decide
theorem p_14_4_8_315_5_5_5_5 : checkProfile 14 4 8 316 4066 1000 #[5, 5, 5, 5] #[] = true := by native_decide
theorem p_14_4_9_366_3_3_7_9 : checkProfile 14 4 9 367 4066 1000 #[3, 3, 7, 9] #[] = true := by native_decide
theorem p_14_4_9_366_3_3_5_9 : checkProfile 14 4 9 367 4066 1000 #[3, 3, 5, 9] #[] = true := by native_decide
theorem p_14_4_9_366_3_3_7_7 : checkProfile 14 4 9 367 4066 1000 #[3, 3, 7, 7] #[] = true := by native_decide
theorem p_14_4_9_366_5_5_5_5 : checkProfile 14 4 9 367 4066 1000 #[5, 5, 5, 5] #[] = true := by native_decide
theorem p_14_4_10_405_3_3_7_9 : checkProfile 14 4 10 406 4066 1000 #[3, 3, 7, 9] #[] = true := by native_decide
theorem p_14_4_10_405_3_3_7_7 : checkProfile 14 4 10 406 4066 1000 #[3, 3, 7, 7] #[] = true := by native_decide
theorem p_14_4_11_456_3_3_5_11 : checkProfile 14 4 11 457 4066 1000 #[3, 3, 5, 11] #[] = true := by native_decide
theorem p_14_4_11_456_3_3_7_9 : checkProfile 14 4 11 457 4066 1000 #[3, 3, 7, 9] #[] = true := by native_decide
theorem p_14_4_13_546_3_3_5_13 : checkProfile 14 4 13 547 4066 1000 #[3, 3, 5, 13] #[] = true := by native_decide
theorem p_14_5_6_945_3_5_5_5_5 : checkProfile 14 5 6 946 4066 1000 #[3, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_14_5_6_945_3_3_5_5_5 : checkProfile 14 5 6 946 4066 1000 #[3, 3, 5, 5, 5] #[] = true := by native_decide
theorem p_14_5_7_1491_3_5_5_5_7 : checkProfile 14 5 7 1492 4066 1000 #[3, 5, 5, 5, 7] #[] = true := by native_decide
theorem p_14_5_7_1491_3_3_5_5_7 : checkProfile 14 5 7 1492 4066 1000 #[3, 3, 5, 5, 7] #[] = true := by native_decide
theorem p_14_5_7_1491_5_5_5_5_5 : checkProfile 14 5 7 1492 4066 1000 #[5, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_14_5_7_1491_3_5_5_5_5 : checkProfile 14 5 7 1492 4066 1000 #[3, 5, 5, 5, 5] #[] = true := by native_decide
theorem p_14_5_8_2142_3_3_7_7_7 : checkProfile 14 5 8 2143 4066 1000 #[3, 3, 7, 7, 7] #[] = true := by native_decide
theorem p_14_5_8_2142_3_5_5_7_7 : checkProfile 14 5 8 2143 4066 1000 #[3, 5, 5, 7, 7] #[] = true := by native_decide
theorem p_14_5_8_2142_3_3_5_7_7 : checkProfile 14 5 8 2143 4066 1000 #[3, 3, 5, 7, 7] #[] = true := by native_decide
theorem p_14_5_8_2142_5_5_5_5_7 : checkProfile 14 5 8 2143 4066 1000 #[5, 5, 5, 5, 7] #[] = true := by native_decide
theorem p_14_5_8_2142_3_5_5_5_7 : checkProfile 14 5 8 2143 4066 1000 #[3, 5, 5, 5, 7] #[] = true := by native_decide
theorem p_14_5_8_2142_5_5_5_5_5 : checkProfile 14 5 8 2143 4066 1000 #[5, 5, 5, 5, 5] #[] = true := by native_decide

end LonelyRunner.Genum
