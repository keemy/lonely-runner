module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_16_5_13_1999_5_5_5_5_7_s0 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[5, 5, 5, 5, 7] 3 0 23 #[] = true := by native_decide
theorem p_16_5_14_1999_5_5_5_5_7_s0 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[5, 5, 5, 5, 7] 3 0 19 #[] = true := by native_decide
theorem p_16_5_16_1999_5_5_5_5_7_s0 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[5, 5, 5, 5, 7] 3 0 17 #[] = true := by native_decide
theorem p_16_5_15_1999_5_5_5_5_7_s10 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[5, 5, 5, 5, 7] 3 198 218 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_11_s9 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 11] 3 205 228 #[] = true := by native_decide
theorem p_16_5_12_1999_5_5_5_5_7_s16 : checkProfileTaskRange 16 5 12 2000 6308 1000 #[5, 5, 5, 5, 7] 3 430 457 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_13_s10 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 13] 3 194 214 #[] = true := by native_decide
theorem p_16_5_8_1162_3_5_5_5_5_s4 : checkProfileTaskRange 16 5 8 1163 6308 1000 #[3, 5, 5, 5, 5] 3 129 162 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_7_s0 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 7] 3 0 19 #[] = true := by native_decide
theorem p_16_5_14_1999_3_5_5_5_13_s5 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[3, 5, 5, 5, 13] 3 91 110 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_11_s15 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 11] 3 282 301 #[] = true := by native_decide
theorem p_16_5_14_1999_3_5_5_5_9_s11 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[3, 5, 5, 5, 9] 3 198 216 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_7_7_s8 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 7, 7] 3 146 165 #[] = true := by native_decide
theorem p_16_5_16_1999_3_3_5_7_13_s1 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 3, 5, 7, 13] 3 14 29 #[] = true := by native_decide
theorem p_16_5_16_1999_3_3_5_7_15_s1 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 3, 5, 7, 15] 3 14 29 #[] = true := by native_decide
theorem p_16_5_8_1162_3_3_3_7_7 : checkProfile 16 5 8 1163 6308 1000 #[3, 3, 3, 7, 7] #[] = true := by native_decide

end LonelyRunner.Genum
