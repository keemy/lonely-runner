module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_12_2799_3_5_7_7_7_s0 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 5, 7, 7, 7] 3 0 46 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s2 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 60 90 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_7_7_11_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 7, 7, 11] 3 29 59 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s6 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 174 203 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_5_7_7_s1 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 7, 7] 3 28 57 #[] = true := by native_decide
theorem p_15_5_9_1785_5_5_5_5_7_s4 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[5, 5, 5, 5, 7] 3 285 357 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_7_13_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 7, 13] 3 0 27 #[] = true := by native_decide
theorem p_15_5_12_2799_3_3_7_7_9_s0 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[3, 3, 7, 7, 9] 3 0 36 #[] = true := by native_decide
theorem p_15_5_9_1785_3_5_5_5_7_s2 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 5, 5, 5, 7] 3 116 174 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_5_7_7_s0 : checkProfileTaskRange 15 5 9 1786 5137 1000 #[3, 3, 5, 7, 7] 3 0 28 #[] = true := by native_decide
theorem p_15_5_8_1530_3_5_5_5_5 : checkProfile 15 5 8 1531 5137 1000 #[3, 5, 5, 5, 5] #[] = true := by native_decide

end LonelyRunner.Genum
