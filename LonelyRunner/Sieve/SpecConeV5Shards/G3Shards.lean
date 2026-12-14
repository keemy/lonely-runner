module

public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem g3v5_0_ok : exactGram3_v5 13 32000 7581 1000 [3, 3, 5, 7, 11, 13] true = true := by decide +kernel
theorem g3v5_1_ok : exactGram3_v5 14 35000 7581 1000 [3, 3, 5, 7, 13, 13] true = true := by decide +kernel
theorem g3v5_2_ok : exactGram3_v5 13 24800 8956 1000 [3, 3, 5, 7, 9, 13] true = true := by decide +kernel
theorem g3v5_3_ok : exactGram3_v5 13 23737 10431 1000 [3, 3, 3, 7, 11, 13] true = true := by decide +kernel
theorem g3v5_4_ok : exactGram3_v5 14 23737 10431 1000 [3, 3, 3, 7, 11, 13] true = true := by decide +kernel
theorem g3v5_5_ok : exactGram3_v5 15 27389 10431 1000 [3, 3, 3, 7, 13, 15] true = true := by decide +kernel
theorem g3v5_6_ok : exactGram3_v5 15 27389 10431 1000 [3, 3, 3, 7, 11, 15] true = true := by decide +kernel
theorem g3v5_7_ok : exactGram3_v5 15 27389 10431 1000 [3, 3, 3, 7, 13, 13] true = true := by decide +kernel
theorem g3v5_8_ok : exactGram3_v5 16 27389 10431 1000 [3, 3, 3, 7, 13, 15] true = true := by decide +kernel
theorem g3v5_9_ok : exactGram3_v5 16 27389 10431 1000 [3, 3, 3, 7, 11, 15] true = true := by decide +kernel
theorem g3v5_10_ok : exactGram3_v5 16 27389 10431 1000 [3, 3, 3, 7, 13, 13] true = true := by decide +kernel
theorem g3v5_11_ok : exactGram3_v5 17 31042 10431 1000 [3, 3, 3, 7, 13, 17] true = true := by decide +kernel
theorem g3v5_12_ok : exactGram3_v5 17 31042 10431 1000 [3, 3, 3, 7, 11, 17] true = true := by decide +kernel
theorem g3v5_13_ok : exactGram3_v5 17 31042 10431 1000 [3, 3, 3, 7, 13, 15] true = true := by decide +kernel
theorem g3v5_14_ok : exactGram3_v5 17 31042 10431 1000 [3, 3, 3, 7, 11, 15] true = true := by decide +kernel
theorem g3v5_15_ok : exactGram3_v5 17 31042 10431 1000 [3, 3, 3, 7, 13, 13] true = true := by decide +kernel
theorem g3v5_16_ok : exactGram3_v5 16 595000 10431 1000 [3, 3, 3, 7, 15, 15, 15] true = true := by decide +kernel
theorem g3v5_17_ok : exactGram3_v5 14 21000 12008 1000 [3, 3, 3, 5, 13, 13] true = true := by decide +kernel
theorem g3v5_18_ok : exactGram3_v5 14 21000 12008 1000 [3, 3, 3, 7, 9, 13] true = true := by decide +kernel
theorem g3v5_19_ok : exactGram3_v5 15 23708 12008 1000 [3, 3, 3, 5, 13, 15] true = true := by decide +kernel
theorem g3v5_20_ok : exactGram3_v5 15 23708 12008 1000 [3, 3, 3, 7, 9, 15] true = true := by decide +kernel
theorem g3v5_21_ok : exactGram3_v5 16 23708 12008 1000 [3, 3, 3, 5, 13, 15] true = true := by decide +kernel
theorem g3v5_22_ok : exactGram3_v5 16 23708 12008 1000 [3, 3, 3, 7, 9, 15] true = true := by decide +kernel
theorem g3v5_23_ok : exactGram3_v5 17 26869 12008 1000 [3, 3, 3, 5, 13, 17] true = true := by decide +kernel
theorem g3v5_24_ok : exactGram3_v5 17 26869 12008 1000 [3, 3, 3, 7, 9, 17] true = true := by decide +kernel
theorem g3v5_25_ok : exactGram3_v5 18 26500 12008 1000 [3, 3, 3, 7, 9, 17] true = true := by decide +kernel

end LonelyRunner.RelationCapsSpecConeV5
