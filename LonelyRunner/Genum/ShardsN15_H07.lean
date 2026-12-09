module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_13_2799_3_5_5_5_13_s3 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 5, 13] 3 91 122 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_11_s5 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 11] 3 226 271 #[] = true := by native_decide
theorem p_15_5_10_2599_5_5_5_5_7_s2 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[5, 5, 5, 5, 7] 3 316 474 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 58 87 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_5_s6 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 5] 3 443 517 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_7_7_7_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 7, 7, 7] 3 0 27 #[] = true := by native_decide
theorem p_15_5_9_1785_3_5_5_7_7_s0 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 5, 5, 7, 7] 3 0 68 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_7_7_11_s2 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 7, 7, 11] 3 78 118 #[] = true := by native_decide
theorem p_15_5_11_2799_3_3_5_7_11 : checkProfile 15 5 11 2800 5137 1000 #[3, 3, 5, 7, 11] #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_5_9_11_s0 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 5, 9, 11] 3 0 26 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_3_11_11_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 3, 11, 11] 3 9 19 #[] = true := by native_decide

end LonelyRunner.Genum
