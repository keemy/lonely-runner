module

public import FastGenum
public meta import FastGenum

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

theorem p_15_5_12_2799_5_5_5_5_9_s3 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 9] 3 136 181 #[] = true := by native_decide
theorem p_15_5_12_2799_5_5_5_5_11_s0 : checkProfileTaskRange 15 5 12 2800 5137 1000 #[5, 5, 5, 5, 11] 3 0 45 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_9_s6 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 9] 3 181 211 #[] = true := by native_decide
theorem p_15_5_13_2799_5_5_5_5_11_s10 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[5, 5, 5, 5, 11] 3 290 319 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_5_7_7_s5 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 5, 7, 7] 3 144 173 #[] = true := by native_decide
theorem p_15_5_13_2799_3_5_7_7_7_s4 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 5, 7, 7, 7] 3 111 139 #[] = true := by native_decide
theorem p_15_5_11_2799_5_5_5_5_9_s0 : checkProfileTaskRange 15 5 11 2800 5137 1000 #[5, 5, 5, 5, 9] 3 0 90 #[] = true := by native_decide
theorem p_15_5_10_2599_5_5_5_5_9_s0 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[5, 5, 5, 5, 9] 3 0 135 #[] = true := by native_decide
theorem p_15_5_13_2799_3_3_5_9_9_s0 : checkProfileTaskRange 15 5 13 2800 5137 1000 #[3, 3, 5, 9, 9] 3 0 21 #[] = true := by native_decide
theorem p_15_5_9_1785_3_3_5_5_9 : checkProfile 15 5 9 1786 5137 1000 #[3, 3, 5, 5, 9] #[] = true := by native_decide
theorem p_15_5_10_2599_3_3_7_7_9_s0 : checkProfileTaskRange 15 5 10 2600 5137 1000 #[3, 3, 7, 7, 9] 3 0 51 #[] = true := by native_decide
theorem p_15_5_10_2599_3_3_5_9_9 : checkProfile 15 5 10 2600 5137 1000 #[3, 3, 5, 9, 9] #[] = true := by native_decide

end LonelyRunner.Genum
