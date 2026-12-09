module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_12_2799_5_5_5_5_9_s0 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 9] 3 0 45 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_9_s5 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 9] 3 226 272 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s8 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 242 272 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s12 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 348 377 #[] = true := by native_decide
theorem p_15_5_12_2799_3_5_5_7_7_s3 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 5, 5, 7, 7] 3 129 172 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_9_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 9] 3 0 27 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_9_s3 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 9] 3 82 110 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_13_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 13] 3 23 47 #[] = true := by native_decide
theorem p_15_5_9_1785_3_5_5_5_7_s1 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 5, 5, 5, 7] 3 58 116 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_7_7_7_s1 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 3, 7, 7, 7] 3 40 80 #[] = true := by native_decide
theorem p_15_5_10_2599_3_3_7_7_7 : checkProfile 15 5 10 2600 5137 1000 #[3, 3, 7, 7, 7] #[] = true := by native_decide

end LonelyRunner.Genum
