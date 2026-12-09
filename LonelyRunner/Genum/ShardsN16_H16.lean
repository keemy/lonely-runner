module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_16_6_8_10999_5_5_5_5_5_7_s15 : checkProfileTaskRange 16 6 8 11000 6308 1000 #[5, 5, 5, 5, 5, 7] 3 187 200 #[] = true := by native_decide
theorem p_16_5_13_1999_5_5_5_5_7_s37 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[5, 5, 5, 5, 7] 3 855 878 #[] = true := by native_decide
theorem p_16_5_14_1999_5_5_5_5_7_s9 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[5, 5, 5, 5, 7] 3 172 191 #[] = true := by native_decide
theorem p_16_6_8_10999_3_5_5_5_7_7_s8 : checkProfileTaskRange 16 6 8 11000 6308 1000 #[3, 5, 5, 5, 7, 7] 3 98 111 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_11_s8 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 11] 3 182 205 #[] = true := by native_decide
theorem p_16_5_11_1999_5_5_5_5_7_s23 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[5, 5, 5, 5, 7] 3 828 864 #[] = true := by native_decide
theorem p_16_5_12_1999_5_5_5_5_7_s38 : checkProfileTaskRange 16 5 12 2000 6308 1000 #[5, 5, 5, 5, 7] 3 1022 1049 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_9_s7 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 9] 3 157 180 #[] = true := by native_decide
theorem p_16_5_15_1999_3_5_5_5_9_s10 : checkProfileTaskRange 16 5 15 2000 6308 1000 #[3, 5, 5, 5, 9] 3 192 212 #[] = true := by native_decide
theorem p_16_5_14_1999_3_5_5_7_7_s5 : checkProfileTaskRange 16 5 14 2000 6308 1000 #[3, 5, 5, 7, 7] 3 91 110 #[] = true := by native_decide
theorem p_16_5_13_1999_3_5_5_5_13_s5 : checkProfileTaskRange 16 5 13 2000 6308 1000 #[3, 5, 5, 5, 13] 3 110 132 #[] = true := by native_decide
theorem p_16_5_16_1999_3_5_5_7_7_s7 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 5, 5, 7, 7] 3 115 132 #[] = true := by native_decide
theorem p_16_5_16_1999_3_3_5_5_15_s2 : checkProfileTaskRange 16 5 16 2000 6308 1000 #[3, 3, 5, 5, 15] 3 32 48 #[] = true := by native_decide
theorem p_16_5_12_1999_3_5_5_7_7_s1 : checkProfileTaskRange 16 5 12 2000 6308 1000 #[3, 5, 5, 7, 7] 3 23 47 #[] = true := by native_decide
theorem p_16_5_11_1999_3_3_7_7_7_s0 : checkProfileTaskRange 16 5 11 2000 6308 1000 #[3, 3, 7, 7, 7] 3 0 28 #[] = true := by native_decide
theorem p_16_5_10_1799_3_3_5_5_9 : checkProfile 16 5 10 1800 6308 1000 #[3, 3, 5, 5, 9] #[] = true := by native_decide

end LonelyRunner.Genum
