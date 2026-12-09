module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_13_2799_3_5_5_5_13_s6 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 5, 13] 3 183 213 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_11_s8 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 11] 3 361 407 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_11_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 11] 3 0 29 #[] = true := by native_decide
theorem p_15_5_8_1530_5_5_5_5_7_s2 : checkProfileTaskRange 15 5 8 1531 5137 1000 #[5, 5, 5, 5, 7] 3 362 543 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_5_s3 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 5] 3 221 295 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_7_s7 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 7] 3 500 571 #[] = true := by native_decide
theorem p_15_5_9_1785_3_5_5_5_9_s0 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 5, 5, 5, 9] 3 0 67 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_9_11_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 9, 11] 3 0 26 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_5_7_9_s1 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 3, 5, 7, 9] 3 50 101 #[] = true := by native_decide
theorem p_15_5_10_2599_3_5_5_7_7_s1 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[3, 5, 5, 7, 7] 3 89 179 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_5_13 : checkProfile 15 5 13 2800 5137 1000 #[3, 3, 5, 5, 13] #[] = true := by native_decide

end LonelyRunner.Genum
