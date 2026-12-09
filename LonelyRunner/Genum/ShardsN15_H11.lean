module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_13_2799_3_5_5_5_13_s7 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 5, 13] 3 213 244 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 0 30 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s11 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 332 363 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_5_s1 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 5] 3 73 147 #[] = true := by native_decide
theorem p_15_5_12_2799_3_5_5_7_7_s2 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 5, 5, 7, 7] 3 86 129 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_7_7_7_s6 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 7, 7, 7] 3 167 195 #[] = true := by native_decide
theorem p_15_5_11_2799_5_5_5_5_9_s2 : checkProfileTaskRange 15 5 11 2800 5137 1000 #[5, 5, 5, 5, 9] 3 181 272 #[] = true := by native_decide
theorem p_15_5_10_2599_5_5_5_5_9_s2 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[5, 5, 5, 5, 9] 3 271 407 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_9_9_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 9, 9] 3 43 65 #[] = true := by native_decide
theorem p_15_5_8_1530_3_3_5_7_7 : checkProfile 15 5 8 1531 5137 1000 #[3, 3, 5, 7, 7] #[] = true := by native_decide
theorem p_15_5_11_2799_3_3_5_9_11 : checkProfile 15 5 11 2800 5137 1000 #[3, 3, 5, 9, 11] #[] = true := by native_decide

end LonelyRunner.Genum
