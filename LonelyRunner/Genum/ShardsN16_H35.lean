module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_16_6_8_10999_5_5_5_5_5_7_s32 : checkProfileTaskRange 16 6 8 11000 6308 1000 #[5, 5, 5, 5, 5, 7] 3 400 412 #[] = true := by native_decide
theorem p_16_5_14_1999_5_5_5_5_7_s33 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[5, 5, 5, 5, 7] 3 631 650 #[] = true := by native_decide
theorem p_16_5_16_1999_5_5_5_5_7_s33 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[5, 5, 5, 5, 7] 3 580 598 #[] = true := by native_decide
theorem p_16_5_15_1999_5_5_5_5_7_s35 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[5, 5, 5, 5, 7] 3 694 714 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_15_s3 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 15] 3 52 69 #[] = true := by native_decide
theorem p_16_5_12_1999_5_5_5_5_7_s20 : checkProfileTaskRange 16 5 12 2000 6308 1000 #[5, 5, 5, 5, 7] 3 538 564 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_13_s15 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 13] 3 292 311 #[] = true := by native_decide
theorem p_16_6_8_10999_5_5_5_5_5_5_s18 : checkProfileTaskRange 16 6 8 11000 6308 1000 #[5, 5, 5, 5, 5, 5] 3 219 231 #[] = true := by native_decide
theorem p_16_5_13_1999_3_3_5_7_11_s3 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 3, 5, 7, 11] 3 67 89 #[] = true := by native_decide
theorem p_16_5_11_1999_3_5_5_5_11_s6 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[3, 5, 5, 5, 11] 3 210 245 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_11_s12 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 11] 3 225 244 #[] = true := by native_decide
theorem p_16_5_14_1999_3_5_5_5_9_s0 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[3, 5, 5, 5, 9] 3 0 18 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_7_7_s5 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 7, 7] 3 91 110 #[] = true := by native_decide
theorem p_16_5_13_1999_3_3_5_7_13_s1 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 3, 5, 7, 13] 3 19 38 #[] = true := by native_decide
theorem p_16_5_14_1999_3_3_7_7_9_s0 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[3, 3, 7, 7, 9] 3 0 15 #[] = true := by native_decide
theorem p_16_5_9_1399_3_3_5_5_7 : checkProfile 16 5 9 1400 6308 1000 #[3, 3, 5, 5, 7] #[] = true := by native_decide

end LonelyRunner.Genum
