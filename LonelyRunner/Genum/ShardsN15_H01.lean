module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_12_2799_3_5_7_7_7_s1 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 5, 7, 7, 7] 3 46 92 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s3 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 90 121 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_11_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 11] 3 59 89 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s7 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 203 232 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_5_7_7_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 7, 7] 3 57 86 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_7_s5 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 7] 3 357 428 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_7_13_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 7, 13] 3 27 54 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_7_7_9_s1 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 7, 7, 9] 3 36 72 #[] = true := by native_decide
theorem p_15_5_11_2799_3_5_7_7_7_s0 : checkProfileTaskRange 15 5 11 2800 5137 1000 #[3, 5, 7, 7, 7] 3 0 76 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_3_11_11 : checkProfile 15 5 12 2800 5137 1000 #[3, 3, 3, 11, 11] #[] = true := by native_decide
theorem p_15_5_11_2799_3_3_5_9_9_s0 : checkProfileTaskRange 15 5 11 2800 5137 1000 #[3, 3, 5, 9, 9] 3 0 32 #[] = true := by native_decide

end LonelyRunner.Genum
