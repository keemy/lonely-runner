module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_12_2799_5_5_5_5_9_s2 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 9] 3 90 136 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_9_s7 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 9] 3 317 363 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s10 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 302 332 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_5_s0 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 5] 3 0 73 #[] = true := by native_decide
theorem p_15_5_12_2799_3_5_5_7_7_s1 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 5, 5, 7, 7] 3 43 86 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_7_7_7_s5 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 7, 7, 7] 3 139 167 #[] = true := by native_decide
theorem p_15_5_11_2799_5_5_5_5_9_s1 : checkProfileTaskRange 15 5 11 2800 5137 1000 #[5, 5, 5, 5, 9] 3 90 181 #[] = true := by native_decide
theorem p_15_5_10_2599_5_5_5_5_9_s1 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[5, 5, 5, 5, 9] 3 135 271 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_9_9_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 9, 9] 3 21 43 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_5_7_7_s1 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 3, 5, 7, 7] 3 28 56 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_7_7_9 : checkProfile 15 5 9 1786 5137 1000 #[3, 3, 7, 7, 9] #[] = true := by native_decide

end LonelyRunner.Genum
