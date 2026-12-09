module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_16_5_13_1999_5_5_5_5_7_s10 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[5, 5, 5, 5, 7] 3 231 254 #[] = true := by native_decide
theorem p_16_5_14_1999_5_5_5_5_7_s10 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[5, 5, 5, 5, 7] 3 191 210 #[] = true := by native_decide
theorem p_16_5_16_1999_5_5_5_5_7_s10 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[5, 5, 5, 5, 7] 3 175 193 #[] = true := by native_decide
theorem p_16_5_15_1999_5_5_5_5_7_s12 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[5, 5, 5, 5, 7] 3 238 257 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_13_s1 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 13] 3 17 34 #[] = true := by native_decide
theorem p_16_5_11_1999_5_5_5_5_7_s25 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[5, 5, 5, 5, 7] 3 900 936 #[] = true := by native_decide
theorem p_16_5_10_1799_5_5_5_5_7_s12 : checkProfileTaskRange 16 5 10 1800 6308 1000 #[5, 5, 5, 5, 7] 3 524 568 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_15_s11 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 15] 3 214 233 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_7_s7 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 7] 3 134 153 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_9_s0 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 9] 3 0 16 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_5_11_s7 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 5, 11] 3 117 134 #[] = true := by native_decide
theorem p_16_5_11_1999_3_5_5_5_7_s2 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[3, 5, 5, 5, 7] 3 67 101 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_7_7_s2 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 7, 7] 3 36 55 #[] = true := by native_decide
theorem p_16_5_14_1999_3_3_5_5_13_s3 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[3, 3, 5, 5, 13] 3 48 64 #[] = true := by native_decide
theorem p_16_5_13_1999_3_3_3_7_13 : checkProfile 16 5 13 2000 6308 1000 #[3, 3, 3, 7, 13] #[] = true := by native_decide

end LonelyRunner.Genum
