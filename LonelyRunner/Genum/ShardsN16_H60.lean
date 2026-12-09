module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_16_5_13_1999_5_5_5_5_7_s2 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[5, 5, 5, 5, 7] 3 46 69 #[] = true := by native_decide
theorem p_16_5_14_1999_5_5_5_5_7_s2 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[5, 5, 5, 5, 7] 3 38 57 #[] = true := by native_decide
theorem p_16_5_16_1999_5_5_5_5_7_s2 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[5, 5, 5, 5, 7] 3 35 52 #[] = true := by native_decide
theorem p_16_5_15_1999_5_5_5_5_7_s21 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[5, 5, 5, 5, 7] 3 416 436 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_13_s2 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 13] 3 34 52 #[] = true := by native_decide
theorem p_16_5_11_1999_5_5_5_5_7_s9 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[5, 5, 5, 5, 7] 3 324 360 #[] = true := by native_decide
theorem p_16_5_10_1799_5_5_5_5_7_s21 : checkProfileTaskRange 16 5 10 1800 6308 1000 #[5, 5, 5, 5, 7] 3 918 962 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_15_s6 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 15] 3 116 136 #[] = true := by native_decide
theorem p_16_5_10_1799_3_5_5_5_9_s6 : checkProfileTaskRange 16 5 10 1800 6308 1000 #[3, 5, 5, 5, 9] 3 258 301 #[] = true := by native_decide
theorem p_16_5_8_1162_5_5_5_5_5_s2 : checkProfileTaskRange 16 5 8 1163 6308 1000 #[5, 5, 5, 5, 5] 3 63 95 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_11_s6 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 11] 3 101 117 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_7_7_s1 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 7, 7] 3 16 33 #[] = true := by native_decide
theorem p_16_5_10_1799_3_3_5_9_9 : checkProfile 16 5 10 1800 6308 1000 #[3, 3, 5, 9, 9] #[] = true := by native_decide
theorem p_16_5_13_1999_3_3_7_7_7_s3 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 3, 7, 7, 7] 3 58 78 #[] = true := by native_decide
theorem p_16_5_15_1999_3_3_5_5_13_s3 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 3, 5, 5, 13] 3 48 64 #[] = true := by native_decide

end LonelyRunner.Genum
