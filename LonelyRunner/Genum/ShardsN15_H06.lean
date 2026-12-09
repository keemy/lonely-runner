module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_13_2799_3_5_5_5_13_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 5, 13] 3 61 91 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_11_s4 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 11] 3 180 226 #[] = true := by native_decide
theorem p_15_5_10_2599_5_5_5_5_7_s1 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[5, 5, 5, 5, 7] 3 158 316 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 29 58 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_5_s5 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 5] 3 369 443 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_7_s10 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 7] 3 714 786 #[] = true := by native_decide
theorem p_15_5_9_1785_3_5_5_5_9_s3 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 5, 5, 5, 9] 3 203 271 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_7_7_11_s1 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 7, 7, 11] 3 39 78 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_5_7_9_s0 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 3, 5, 7, 9] 3 0 50 #[] = true := by native_decide
theorem p_15_5_10_2599_3_5_5_7_7_s0 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[3, 5, 5, 7, 7] 3 0 89 #[] = true := by native_decide
theorem p_15_5_11_2799_3_3_7_7_7 : checkProfile 15 5 11 2800 5137 1000 #[3, 3, 7, 7, 7] #[] = true := by native_decide

end LonelyRunner.Genum
