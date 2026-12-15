module

public import LonelyRunner.Sieve.StagedCellsN2Delta18_Shard18_Head

@[expose] public section

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def cell_r3_s18_1_l0_i1_c9 : QuarticCellChainN2Cert := ⟨.vor2D, 11, 12, 205094381560, 5, 6, ⟨(86251 / 160), ⟨11, 5, 205094381560, (4741782101667200 : ℚ) / 6489, [(20 : ℚ) / 632043, (5 : ℚ) / 34992, (4 : ℚ) / 10935, (80 : ℚ) / 107163, (500 : ℚ) / 369603], [3164, 14288, 36579, 74652, 135280], [3164, 35196336, 784561525776, 29870610970869648, 1810995401941885018944], (86251 : ℚ) / 160, ⟨1078, 18, (11 : ℚ) / 80⟩⟩⟩, [], [⟨⟨(52313 / 111), ⟨11, 5, 205094381560, (4741782101667200 : ℚ) / 6489, [(3721 : ℚ) / 9765625, (40401 : ℚ) / 25000000, (2411809 : ℚ) / 625000000, (1 : ℚ) / 227, (1 : ℚ) / 212], [38103, 146501, 254900, 363299, 471698], [38103, 4130288994, 447719196660606, 48532313198813029794, 5260854218438133616639806], (52313 : ℚ) / 111, ⟨942, 18, (64 : ℚ) / 111⟩⟩⟩, [⟨0, 0, [(14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(10, .ign (.rhoT3wPdd 64 ⟨17, 494, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(9, .ign (.rhoT3wPdd 16 ⟨24, 494, 0, 0, 1⟩)), (10, .ign (.rhoT3wPdd 256 ⟨17, 494, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16))]⟩, ⟨4, 4, [(9, .ign (.rhoT3wDmax 16)), (10, .ign (.rhoT3wPdd 256 ⟨17, 494, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem cell_r3_s18_1_l0_i1_c9_ok : checkQuarticCellChainN2 17 (31 / 10) 4 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s18_1_l0_i1 rpp_r3_s18_1_l0_i1 cell_r3_s18_1_l0_i1_c9 = true := by decide +kernel
def cell_r3_s18_1_l0_i1_c10 : QuarticCellChainN2Cert := ⟨.vor2D, 12, 13, 23298085122481, 4, 7, ⟨(63091 / 121), ⟨12, 4, 23298085122481, (538651728031760720 : ℚ) / 3567, [(20 : ℚ) / 632043, (5 : ℚ) / 34992, (4 : ℚ) / 10935, (80 : ℚ) / 107163], [3164, 14288, 36579, 74652], [3164, 35196336, 784561525776, 29870610970869648], (63091 : ℚ) / 121, ⟨1042, 18, (100 : ℚ) / 121⟩⟩⟩, [], [⟨⟨(17674 / 39), ⟨12, 4, 23298085122481, (538651728031760720 : ℚ) / 3567, [(3721 : ℚ) / 9765625, (40401 : ℚ) / 25000000, (2411809 : ℚ) / 625000000, (1 : ℚ) / 227], [38103, 161604, 301066, 440528], [38103, 4705758603, 656274506291586, 91525355196437166732], (17674 : ℚ) / 39, ⟨906, 18, (14 : ℚ) / 39⟩⟩⟩, [⟨0, 0, [(14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(10, .ign (.rhoT3wPdd 64 ⟨17, 494, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16))]⟩, ⟨3, 3, [(9, .ign (.rhoT3wPdd 16 ⟨24, 494, 0, 0, 1⟩)), (10, .ign (.rhoT3wPdd 256 ⟨17, 494, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem cell_r3_s18_1_l0_i1_c10_ok : checkQuarticCellChainN2 17 (31 / 10) 4 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s18_1_l0_i1 rpp_r3_s18_1_l0_i1 cell_r3_s18_1_l0_i1_c10 = true := by decide +kernel
def cell_r3_s18_1_l0_i1_c11 : QuarticCellChainN2Cert := ⟨.vor2D, 13, 14, 396067447082177, 3, 8, ⟨(58523 / 121), ⟨13, 3, 396067447082177, (228926984413498306 : ℚ) / 49, [(20 : ℚ) / 632043, (5 : ℚ) / 34992, (4 : ℚ) / 10935], [3164, 14288, 36579], [3164, 35196336, 784561525776], (58523 : ℚ) / 121, ⟨967, 18, (39 : ℚ) / 121⟩⟩⟩, [], []⟩
theorem cell_r3_s18_1_l0_i1_c11_ok : checkQuarticCellChainN2 17 (31 / 10) 4 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s18_1_l0_i1 rpp_r3_s18_1_l0_i1 cell_r3_s18_1_l0_i1_c11 = true := by decide +kernel
def ov_r3_s18_1_l0_i1 : QuarticCellChainN2Cert := ⟨.vor2D, 13, 14, 9904578032905937, 3, 8, ⟨(63878 / 125), ⟨13, 3, 9904578032905937, (5724846103019631586 : ℚ) / 49, [(20 : ℚ) / 632043, (5 : ℚ) / 34992, (4 : ℚ) / 10935], [3164, 14288, 36579], [3164, 35196336, 784561525776], (63878 : ℚ) / 125, ⟨1022, 18, (6 : ℚ) / 125⟩⟩⟩, [], [⟨⟨(21140 / 47), ⟨13, 3, 9904578032905937, (5724846103019631586 : ℚ) / 49, [(3721 : ℚ) / 9765625, (40401 : ℚ) / 25000000, (2411809 : ℚ) / 625000000], [38103, 161604, 385889], [38103, 4705758603, 1055431068273855], (21140 : ℚ) / 47, ⟨899, 18, (27 : ℚ) / 47⟩⟩⟩, [⟨0, 0, [(14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16)), (16, .ign (.wComplDmax 16))]⟩, ⟨1, 1, [(11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16)), (15, .ign (.wComplDmax 16))]⟩, ⟨2, 2, [(10, .ign (.rhoT3wPdd 64 ⟨17, 494, 0, 0, 1⟩)), (11, .ign (.wComplDmax 16)), (12, .ign (.wComplDmax 16)), (13, .ign (.wComplDmax 16)), (14, .ign (.wComplDmax 16))]⟩]⟩]⟩
theorem ov_r3_s18_1_l0_i1_ok : checkQuarticCellChainN2 17 (31 / 10) 4 (some 494) (4839 / 10) 484 none [] pddCtx_n2_17 hw_r3_s18_1_l0_i1 rpp_r3_s18_1_l0_i1 ov_r3_s18_1_l0_i1 = true := by decide +kernel

end LonelyRunner.StagedCellsN2Delta18
