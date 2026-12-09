module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_16_6_8_10999_5_5_5_5_5_7_s0 : checkProfileTaskRange 16 6 8 11000 6308 1000 #[5, 5, 5, 5, 5, 7] 3 0 12 #[] = true := by native_decide
theorem p_16_5_13_1999_5_5_5_5_7_s30 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[5, 5, 5, 5, 7] 3 693 716 #[] = true := by native_decide
theorem p_16_5_14_1999_5_5_5_5_7_s53 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[5, 5, 5, 5, 7] 3 1013 1032 #[] = true := by native_decide
theorem p_16_6_8_10999_3_5_5_5_7_7_s13 : checkProfileTaskRange 16 6 8 11000 6308 1000 #[3, 5, 5, 5, 7, 7] 3 160 173 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_11_s13 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 11] 3 297 320 #[] = true := by native_decide
theorem p_16_5_11_1999_5_5_5_5_7_s17 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[5, 5, 5, 5, 7] 3 612 648 #[] = true := by native_decide
theorem p_16_5_12_1999_5_5_5_5_7_s31 : checkProfileTaskRange 16 5 12 2000 6308 1000 #[5, 5, 5, 5, 7] 3 833 860 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_9_s10 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 9] 3 225 247 #[] = true := by native_decide
theorem p_16_5_12_1999_3_5_5_5_11_s5 : checkProfileTaskRange 16 5 12 2000 6308 1000 #[3, 5, 5, 5, 11] 3 132 159 #[] = true := by native_decide
theorem p_16_5_15_1999_3_3_3_7_13 : checkProfile 16 5 15 2000 6308 1000 #[3, 3, 3, 7, 13] #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_11_s16 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 11] 3 269 286 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_7_s2 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 7] 3 43 64 #[] = true := by native_decide
theorem p_16_5_16_1999_3_3_5_7_9_s3 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 3, 5, 7, 9] 3 48 64 #[] = true := by native_decide
theorem p_16_5_13_1999_3_3_7_7_7_s5 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 3, 7, 7, 7] 3 97 117 #[] = true := by native_decide
theorem p_16_5_15_1999_3_3_5_7_9_s0 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 3, 5, 7, 9] 3 0 16 #[] = true := by native_decide

end LonelyRunner.Genum
