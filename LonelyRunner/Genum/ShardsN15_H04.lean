module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_13_2799_3_5_5_5_13_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 5, 13] 3 0 30 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_11_s2 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 11] 3 90 135 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_7_11_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 7, 11] 3 30 60 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s9 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 261 290 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_5_7_7_s4 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 7, 7] 3 115 144 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_7_s8 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 7] 3 571 643 #[] = true := by native_decide
theorem p_15_5_9_1785_3_5_5_5_9_s1 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 5, 5, 5, 9] 3 67 135 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_9_11_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 9, 11] 3 26 53 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_7_7_7 : checkProfile 15 5 12 2800 5137 1000 #[3, 3, 7, 7, 7] #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_5_9_11_s1 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 5, 9, 11] 3 26 53 #[] = true := by native_decide
theorem p_15_5_10_2599_3_5_7_7_7_s0 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[3, 5, 7, 7, 7] 3 0 49 #[] = true := by native_decide

end LonelyRunner.Genum
