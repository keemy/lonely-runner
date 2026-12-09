module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_12_2799_3_5_7_7_7_s2 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 5, 7, 7, 7] 3 92 138 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s4 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 121 151 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_11_s3 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 11] 3 89 119 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s8 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 232 261 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_5_7_7_s3 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 7, 7] 3 86 115 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_7_s6 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 7] 3 428 500 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_7_13_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 7, 13] 3 54 81 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_7_7_9_s2 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 7, 7, 9] 3 72 109 #[] = true := by native_decide
theorem p_15_5_11_2799_3_5_7_7_7_s1 : checkProfileTaskRange 15 5 11 2800 5137 1000 #[3, 5, 7, 7, 7] 3 76 153 #[] = true := by native_decide
theorem p_15_5_11_2799_3_3_7_7_11 : checkProfile 15 5 11 2800 5137 1000 #[3, 3, 7, 7, 11] #[] = true := by native_decide
theorem p_15_5_10_2599_3_3_7_7_9_s1 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[3, 3, 7, 7, 9] 3 51 103 #[] = true := by native_decide

end LonelyRunner.Genum
