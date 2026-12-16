
import LonelyRunner.Sieve.StagedCellsN2Delta19_Base


namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def calc_s10_0 : QuarticCalcNegCert := ⟨(2439 : ℚ) / 50000, (4881 : ℚ) / 100000, 8, (9251 : ℚ) / 12500, (18503 : ℚ) / 25000, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s10_1 : QuarticCalcNegCert := ⟨(953 : ℚ) / 10000, (9533 : ℚ) / 100000, 8, (8913 : ℚ) / 12500, (35653 : ℚ) / 50000, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s10_2 : QuarticCalcNegCert := ⟨(559 : ℚ) / 4000, (6989 : ℚ) / 50000, 8, (34773 : ℚ) / 50000, (1391 : ℚ) / 2000, 4, (48907 : ℚ) / 50000, (4891 : ℚ) / 5000, 4⟩
def calc_s10_3 : QuarticCalcNegCert := ⟨(18231 : ℚ) / 100000, (9117 : ℚ) / 50000, 8, (2133 : ℚ) / 3125, (34129 : ℚ) / 50000, 4, (47199 : ℚ) / 50000, (47201 : ℚ) / 50000, 4⟩
def calc_s10_4 : QuarticCalcNegCert := ⟨(22313 : ℚ) / 100000, (5579 : ℚ) / 25000, 8, (33621 : ℚ) / 50000, (16811 : ℚ) / 25000, 4, (22971 : ℚ) / 25000, (5743 : ℚ) / 6250, 4⟩
def calc_s10_5 : QuarticCalcPosCert := ⟨(0 : ℚ), (0 : ℚ), 1, false, (4 : ℚ) / 5, (4 : ℚ) / 5, 4⟩
def lmin_s10_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s10_1 : LagrangeMinCert := ⟨(61 : ℚ) / 4, (49 : ℚ) / 64, (99 : ℚ) / 128, 4, (5 : ℚ) / 108⟩
def lmin_s10_2 : LagrangeMinCert := ⟨(63 : ℚ) / 4, (49 : ℚ) / 64, (99 : ℚ) / 128, 4, (3 : ℚ) / 67⟩
def lmin_s10_3 : LagrangeMinCert := ⟨(17 : ℚ), (97 : ℚ) / 128, (49 : ℚ) / 64, 4, (5 : ℚ) / 121⟩
def lmin_s10_4 : LagrangeMinCert := ⟨(79 : ℚ) / 4, (95 : ℚ) / 128, (3 : ℚ) / 4, 4, (3 : ℚ) / 85⟩
def lmin_s10_5 : LagrangeMinCert := ⟨(21 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 4, (5 : ℚ) / 151⟩
def lmin_s10_6 : LagrangeMinCert := ⟨(22 : ℚ), (93 : ℚ) / 128, (47 : ℚ) / 64, 4, (3 : ℚ) / 95⟩
def lmin_s10_7 : LagrangeMinCert := ⟨(24 : ℚ), (23 : ℚ) / 32, (93 : ℚ) / 128, 4, (3 : ℚ) / 104⟩
def lmin_s10_8 : LagrangeMinCert := ⟨(27 : ℚ), (91 : ℚ) / 128, (23 : ℚ) / 32, 4, (4 : ℚ) / 157⟩
def lmin_s10_9 : LagrangeMinCert := ⟨(30 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (4 : ℚ) / 175⟩
def lmin_s10_10 : LagrangeMinCert := ⟨(39 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (3 : ℚ) / 173⟩
def lmin_s10_11 : LagrangeMinCert := ⟨(40 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (1 : ℚ) / 59⟩
def lmin_s10_12 : LagrangeMinCert := ⟨(42 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (1 : ℚ) / 62⟩
def lmin_s10_13 : LagrangeMinCert := ⟨(45 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 200⟩
def lmin_s10_14 : LagrangeMinCert := ⟨(48 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (2 : ℚ) / 143⟩
def lmin_s10_15 : LagrangeMinCert := ⟨(49 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (1 : ℚ) / 73⟩
def lmin_s10_16 : LagrangeMinCert := ⟨(62 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (2 : ℚ) / 187⟩
def lmin_s10_17 : LagrangeMinCert := ⟨(65 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (1 : ℚ) / 98⟩
def lmin_s10_18 : LagrangeMinCert := ⟨(74 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (1 : ℚ) / 112⟩
def lmin_s10_19 : LagrangeMinCert := ⟨(78 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (1 : ℚ) / 118⟩
def lmin_s10_20 : LagrangeMinCert := ⟨(80 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (2 : ℚ) / 243⟩
def lmin_s10_21 : LagrangeMinCert := ⟨(85 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (2 : ℚ) / 259⟩
def lmin_s10_22 : LagrangeMinCert := ⟨(87 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (2 : ℚ) / 265⟩
def lmin_s10_23 : LagrangeMinCert := ⟨(93 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 142⟩
def lmin_s10_24 : LagrangeMinCert := ⟨(94 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (2 : ℚ) / 287⟩
def lmin_s10_25 : LagrangeMinCert := ⟨(96 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 147⟩
def lmin_s10_26 : LagrangeMinCert := ⟨(109 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 168⟩
def lmin_s10_27 : LagrangeMinCert := ⟨(115 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 177⟩
def lmin_s10_28 : LagrangeMinCert := ⟨(130 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 201⟩
def lmin_s10_29 : LagrangeMinCert := ⟨(141 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 218⟩
def lmin_s10_30 : LagrangeMinCert := ⟨(159 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 247⟩
def lmin_s10_31 : LagrangeMinCert := ⟨(164 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 256⟩
def lmin_s10_32 : LagrangeMinCert := ⟨(177 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 276⟩
def lmin_s10_33 : LagrangeMinCert := ⟨(191 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 299⟩
def lmin_s10_34 : LagrangeMinCert := ⟨(196 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 306⟩
def lmin_s10_35 : LagrangeMinCert := ⟨(210 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 330⟩
def lmin_s10_36 : LagrangeMinCert := ⟨(250 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 394⟩
def lmin_s10_37 : LagrangeMinCert := ⟨(260 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 411⟩
def lmin_s10_38 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s10_39 : LagrangeMinCert := ⟨(280 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 442⟩
def lmin_s10_40 : LagrangeMinCert := ⟨(300 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 475⟩
def lmin_s10_41 : LagrangeMinCert := ⟨(320 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 510⟩
def lmin_s10_42 : LagrangeMinCert := ⟨(330 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 525⟩
def lmin_s10_43 : LagrangeMinCert := ⟨(350 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 556⟩
def lmin_s10_44 : LagrangeMinCert := ⟨(370 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 590⟩
def lmin_s10_45 : LagrangeMinCert := ⟨(450 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 720⟩
def lmin_s10_46 : LagrangeMinCert := ⟨(470 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 755⟩
def lmin_s10_47 : LagrangeMinCert := ⟨(490 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 786⟩
def lmin_s10_48 : LagrangeMinCert := ⟨(530 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 854⟩
def lmin_s10_49 : LagrangeMinCert := ⟨(540 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 869⟩
def lmin_s10_50 : LagrangeMinCert := ⟨(580 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 939⟩
def lmin_s10_51 : LagrangeMinCert := ⟨(630 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1017⟩
def lmin_s10_52 : LagrangeMinCert := ⟨(730 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1182⟩
def lmin_s10_53 : LagrangeMinCert := ⟨(780 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1268⟩
def lmin_s10_54 : LagrangeMinCert := ⟨(790 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1284⟩
def lmin_s10_55 : LagrangeMinCert := ⟨(840 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1365⟩
def lmin_s10_56 : LagrangeMinCert := ⟨(850 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1381⟩
def lmin_s10_57 : LagrangeMinCert := ⟨(890 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1451⟩
def lmin_s10_58 : LagrangeMinCert := ⟨(900 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1467⟩
def lmin_s10_59 : LagrangeMinCert := ⟨(910 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1483⟩
def lmin_s10_60 : LagrangeMinCert := ⟨(990 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1622⟩
def lmin_s10_61 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s10_62 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s10_63 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s10_64 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s10_65 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s10_66 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s10_67 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s10_68 : LagrangeMinCert := ⟨(2000 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3327⟩
def lmin_s10_69 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s10_70 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s10_71 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s10_72 : LagrangeMinCert := ⟨(2800 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4671⟩
def lmin_s10_73 : LagrangeMinCert := ⟨(2900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4829⟩
def lmin_s10_74 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s10_75 : LagrangeMinCert := ⟨(3100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 5162⟩
def lmin_s10_76 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s10_77 : LagrangeMinCert := ⟨(3600 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 6007⟩
def lmin_s10_78 : LagrangeMinCert := ⟨(3700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6223⟩
def lmin_s10_79 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s10_80 : LagrangeMinCert := ⟨(3900 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6531⟩
def lmin_s10_81 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s10_82 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s10_83 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s10_84 : LagrangeMinCert := ⟨(4800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8043⟩
def lmin_s10_85 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s10_86 : LagrangeMinCert := ⟨(5500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9244⟩
def lmin_s10_87 : LagrangeMinCert := ⟨(5800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9736⟩
def lmin_s10_88 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s10_89 : LagrangeMinCert := ⟨(7000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11773⟩
def lmin_s10_90 : LagrangeMinCert := ⟨(7100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11945⟩
def lmin_s10_91 : LagrangeMinCert := ⟨(7700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13000⟩
def lmin_s10_92 : LagrangeMinCert := ⟨(8300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13982⟩
def lmin_s10_93 : LagrangeMinCert := ⟨(8700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14793⟩
def lmin_s10_94 : LagrangeMinCert := ⟨(8800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14943⟩
def lmin_s10_95 : LagrangeMinCert := ⟨(8900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15095⟩
def lmin_s10_96 : LagrangeMinCert := ⟨(9500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16040⟩
def lmin_s10_97 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s10_98 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s10_99 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s10_100 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s10_101 : LagrangeMinCert := ⟨(18000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 30483⟩
def lmin_s10_102 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s10_103 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s10_104 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s10_105 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s10_106 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s10_107 : LagrangeMinCert := ⟨(36000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 61486⟩
def lmin_s10_108 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s10_109 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s10_110 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s10_111 : LagrangeMinCert := ⟨(42000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 72467⟩
def lmin_s10_112 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s10_113 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s10_114 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s10_115 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s10_116 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s10_117 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s10_118 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s10_119 : LagrangeMinCert := ⟨(59000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 100296⟩
def lmin_s10_120 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s10_121 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s10_122 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s10_123 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s10_124 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s10_125 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s10_126 : LagrangeMinCert := ⟨(70000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 119812⟩
def lmin_s10_127 : LagrangeMinCert := ⟨(74000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 125807⟩
def lmin_s10_128 : LagrangeMinCert := ⟨(78000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 132101⟩
def lmin_s10_129 : LagrangeMinCert := ⟨(79000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 133724⟩
def lmin_s10_130 : LagrangeMinCert := ⟨(80000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 135366⟩
def lmin_s10_131 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s10_132 : LagrangeMinCert := ⟨(86000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 147978⟩
def lmin_s10_133 : LagrangeMinCert := ⟨(88000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 150824⟩
def lmin_s10_134 : LagrangeMinCert := ⟨(92000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 156683⟩
def lmin_s10_135 : LagrangeMinCert := ⟨(93000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 158183⟩
def lmin_s10_136 : LagrangeMinCert := ⟨(96000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 162770⟩
def lmin_s10_137 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s10_138 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s10_139 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s10_140 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s10_141 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s10_142 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s10_143 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s10_144 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s10_145 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s10_146 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s10_147 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s10_148 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s10_149 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s10_150 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s10_151 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s10_152 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s10_153 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s10_154 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s10_155 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s10_156 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s10_157 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s10_158 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s10_159 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s10_160 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s10_161 : LagrangeMinCert := ⟨(480000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 926842⟩
def lmin_s10_162 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s10_163 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s10_164 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s10_165 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s10_166 : LagrangeMinCert := ⟨(630000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1218181⟩
def lmin_s10_167 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s10_168 : LagrangeMinCert := ⟨(650000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1255580⟩
def lmin_s10_169 : LagrangeMinCert := ⟨(690000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1341732⟩
def lmin_s10_170 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s10_171 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s10_172 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s10_173 : LagrangeMinCert := ⟨(930000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1795946⟩
def lmin_s10_174 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s10_175 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s10_176 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s10_177 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s10_178 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s10_179 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s10_180 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s10_181 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s10_182 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s10_183 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s10_184 : LagrangeMinCert := ⟨(2500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4817793⟩
def lmin_s10_185 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s10_186 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s10_187 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s10_188 : LagrangeMinCert := ⟨(3900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7476687⟩
def lmin_s10_189 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s10_190 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s10_191 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s10_192 : LagrangeMinCert := ⟨(4300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8288795⟩
def lmin_s10_193 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s10_194 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s10_195 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s10_196 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s10_197 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s10_198 : LagrangeMinCert := ⟨(5600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10717382⟩
def lmin_s10_199 : LagrangeMinCert := ⟨(5900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11265800⟩
def lmin_s10_200 : LagrangeMinCert := ⟨(6000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11454770⟩
def lmin_s10_201 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s10_202 : LagrangeMinCert := ⟨(6400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12325428⟩
def lmin_s10_203 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s10_204 : LagrangeMinCert := ⟨(7800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15035524⟩
def lmin_s10_205 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s10_206 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s10_207 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s10_208 : LagrangeMinCert := ⟨(9900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18994720⟩
def lmin_s10_209 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s10_210 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s10_211 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s10_212 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s10_213 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s10_214 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s10_215 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s10_216 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s10_217 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s10_218 : LagrangeMinCert := ⟨(28000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 52479804⟩
def lmin_s10_219 : LagrangeMinCert := ⟨(29000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 54177302⟩
def lmin_s10_220 : LagrangeMinCert := ⟨(33000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 62500840⟩
def lmin_s10_221 : LagrangeMinCert := ⟨(34000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 64041900⟩
def lmin_s10_222 : LagrangeMinCert := ⟨(46000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 85778650⟩
def lmin_s10_223 : LagrangeMinCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 106987956⟩
def lmin_s10_224 : LagrangeMinCert := ⟨(70000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 128092098⟩
def lmin_s10_225 : LagrangeMinCert := ⟨(73000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 133525688⟩
def lmin_s10_226 : LagrangeMinCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 144865806⟩
def lmin_s10_227 : LagrangeMinCert := ⟨(89000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 162202334⟩
def lmin_s10_228 : LagrangeMinCert := ⟨(92000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 167280485⟩
def lmin_s10_229 : LagrangeMinCert := ⟨(110000000 : ℚ), (1001 : ℚ) / 10000, (501 : ℚ) / 5000, 4, (1 : ℚ) / 268300490⟩
def lmin_s10_230 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s10_231 : LagrangeMinCert := ⟨(140000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 342323935⟩
def lmin_s10_232 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s10_233 : LagrangeMinCert := ⟨(220000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 540332998⟩
def lmin_s10_234 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s10_235 : LagrangeMinCert := ⟨(240000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 589938856⟩
def lmin_s10_236 : LagrangeMinCert := ⟨(330000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 813543949⟩
def lmin_s10_237 : LagrangeMinCert := ⟨(960000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 2387676074⟩
def lmin_s10_238 : LagrangeMinCert := ⟨(1100000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 2738683982⟩
def lmin_s10_239 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s10_240 : LagrangeMinCert := ⟨(4000000000 : ℚ), (159 : ℚ) / 2500, (637 : ℚ) / 10000, 4, (1 : ℚ) / 10044993250⟩
def lmin_s10_241 : LagrangeMinCert := ⟨(5200000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 13078463504⟩
def lmin_s10_242 : LagrangeMinCert := ⟨(5900000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 14849806378⟩
def lmin_s10_243 : LagrangeMinCert := ⟨(15000000000 : ℚ), (269 : ℚ) / 5000, (539 : ℚ) / 10000, 4, (1 : ℚ) / 37931352379⟩
def lmin_s10_244 : LagrangeMinCert := ⟨(17000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 43012403291⟩
def lmin_s10_245 : LagrangeMinCert := ⟨(82000000000 : ℚ), (217 : ℚ) / 5000, (87 : ℚ) / 2000, 4, (1 : ℚ) / 208693952774⟩
def lmin_s10_246 : LagrangeMinCert := ⟨(110000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 280158087159⟩
def lmin_s10_247 : LagrangeMinCert := ⟨(270000000000 : ℚ), (187 : ℚ) / 5000, (3 : ℚ) / 80, 4, (1 : ℚ) / 689065192150⟩
def lmin_s10_248 : LagrangeMinCert := ⟨(1500000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 3836049565714⟩
def lmin_s10_249 : LagrangeMinCert := ⟨(4700000000000 : ℚ), (261 : ℚ) / 10000, (131 : ℚ) / 5000, 4, (1 : ℚ) / 12016566120176⟩
def lmout_s10_0 : LagrangeMoutCert := ⟨(0 : ℚ), (51 : ℚ) / 64, (103 : ℚ) / 128, 1, (57050252665013607584529809145856 : ℚ) / 12375453605252259389115787506103515625⟩
def lmout_s10_1 : LagrangeMoutCert := ⟨(61 : ℚ) / 4, (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 296034⟩
def lmout_s10_2 : LagrangeMoutCert := ⟨(63 : ℚ) / 4, (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 297472⟩
def lmout_s10_3 : LagrangeMoutCert := ⟨(17 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 301098⟩
def lmout_s10_4 : LagrangeMoutCert := ⟨(79 : ℚ) / 4, (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 308529⟩
def lmout_s10_5 : LagrangeMoutCert := ⟨(21 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 311664⟩
def lmout_s10_6 : LagrangeMoutCert := ⟨(22 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 314138⟩
def lmout_s10_7 : LagrangeMoutCert := ⟨(24 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 318931⟩
def lmout_s10_8 : LagrangeMoutCert := ⟨(27 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 325767⟩
def lmout_s10_9 : LagrangeMoutCert := ⟨(30 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 332097⟩
def lmout_s10_10 : LagrangeMoutCert := ⟨(39 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 349334⟩
def lmout_s10_11 : LagrangeMoutCert := ⟨(40 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 351145⟩
def lmout_s10_12 : LagrangeMoutCert := ⟨(42 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 354690⟩
def lmout_s10_13 : LagrangeMoutCert := ⟨(45 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 359654⟩
def lmout_s10_14 : LagrangeMoutCert := ⟨(48 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 364689⟩
def lmout_s10_15 : LagrangeMoutCert := ⟨(49 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 366203⟩
def lmout_s10_16 : LagrangeMoutCert := ⟨(62 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 385380⟩
def lmout_s10_17 : LagrangeMoutCert := ⟨(65 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 389610⟩
def lmout_s10_18 : LagrangeMoutCert := ⟨(74 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 401343⟩
def lmout_s10_19 : LagrangeMoutCert := ⟨(78 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 406221⟩
def lmout_s10_20 : LagrangeMoutCert := ⟨(80 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 408611⟩
def lmout_s10_21 : LagrangeMoutCert := ⟨(85 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 414647⟩
def lmout_s10_22 : LagrangeMoutCert := ⟨(87 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 417104⟩
def lmout_s10_23 : LagrangeMoutCert := ⟨(93 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 423673⟩
def lmout_s10_24 : LagrangeMoutCert := ⟨(94 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 424778⟩
def lmout_s10_25 : LagrangeMoutCert := ⟨(96 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 426996⟩
def lmout_s10_26 : LagrangeMoutCert := ⟨(109 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 440705⟩
def lmout_s10_27 : LagrangeMoutCert := ⟨(115 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 446850⟩
def lmout_s10_28 : LagrangeMoutCert := ⟨(130 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 461131⟩
def lmout_s10_29 : LagrangeMoutCert := ⟨(141 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 471246⟩
def lmout_s10_30 : LagrangeMoutCert := ⟨(159 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 486996⟩
def lmout_s10_31 : LagrangeMoutCert := ⟨(164 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 490876⟩
def lmout_s10_32 : LagrangeMoutCert := ⟨(177 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 501108⟩
def lmout_s10_33 : LagrangeMoutCert := ⟨(191 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 512118⟩
def lmout_s10_34 : LagrangeMoutCert := ⟨(196 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 515702⟩
def lmout_s10_35 : LagrangeMoutCert := ⟨(210 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 525871⟩
def lmout_s10_36 : LagrangeMoutCert := ⟨(250 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 553275⟩
def lmout_s10_37 : LagrangeMoutCert := ⟨(260 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 560035⟩
def lmout_s10_38 : LagrangeMoutCert := ⟨(270 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 566059⟩
def lmout_s10_39 : LagrangeMoutCert := ⟨(280 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 572148⟩
def lmout_s10_40 : LagrangeMoutCert := ⟨(300 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 584937⟩
def lmout_s10_41 : LagrangeMoutCert := ⟨(320 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 595963⟩
def lmout_s10_42 : LagrangeMoutCert := ⟨(330 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 601553⟩
def lmout_s10_43 : LagrangeMoutCert := ⟨(350 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 612892⟩
def lmout_s10_44 : LagrangeMoutCert := ⟨(370 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 623672⟩
def lmout_s10_45 : LagrangeMoutCert := ⟨(450 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 663790⟩
def lmout_s10_46 : LagrangeMoutCert := ⟨(470 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 673224⟩
def lmout_s10_47 : LagrangeMoutCert := ⟨(490 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 683639⟩
def lmout_s10_48 : LagrangeMoutCert := ⟨(530 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 700554⟩
def lmout_s10_49 : LagrangeMoutCert := ⟨(540 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 704847⟩
def lmout_s10_50 : LagrangeMoutCert := ⟨(580 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 723308⟩
def lmout_s10_51 : LagrangeMoutCert := ⟨(630 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 742642⟩
def lmout_s10_52 : LagrangeMoutCert := ⟨(730 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 781729⟩
def lmout_s10_53 : LagrangeMoutCert := ⟨(780 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 799684⟩
def lmout_s10_54 : LagrangeMoutCert := ⟨(790 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 803324⟩
def lmout_s10_55 : LagrangeMoutCert := ⟨(840 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 822136⟩
def lmout_s10_56 : LagrangeMoutCert := ⟨(850 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 825347⟩
def lmout_s10_57 : LagrangeMoutCert := ⟨(890 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 838317⟩
def lmout_s10_58 : LagrangeMoutCert := ⟨(900 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 841591⟩
def lmout_s10_59 : LagrangeMoutCert := ⟨(910 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 844878⟩
def lmout_s10_60 : LagrangeMoutCert := ⟨(990 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 872753⟩
def lmout_s10_61 : LagrangeMoutCert := ⟨(1000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 875668⟩
def lmout_s10_62 : LagrangeMoutCert := ⟨(1100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 905365⟩
def lmout_s10_63 : LagrangeMoutCert := ⟨(1300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 963755⟩
def lmout_s10_64 : LagrangeMoutCert := ⟨(1400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 991557⟩
def lmout_s10_65 : LagrangeMoutCert := ⟨(1500 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1018453⟩
def lmout_s10_66 : LagrangeMoutCert := ⟨(1600 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1043368⟩
def lmout_s10_67 : LagrangeMoutCert := ⟨(1900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1116137⟩
def lmout_s10_68 : LagrangeMoutCert := ⟨(2000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1139215⟩
def lmout_s10_69 : LagrangeMoutCert := ⟨(2100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1164037⟩
def lmout_s10_70 : LagrangeMoutCert := ⟨(2500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1250459⟩
def lmout_s10_71 : LagrangeMoutCert := ⟨(2700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1287273⟩
def lmout_s10_72 : LagrangeMoutCert := ⟨(2800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1306085⟩
def lmout_s10_73 : LagrangeMoutCert := ⟨(2900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1325171⟩
def lmout_s10_74 : LagrangeMoutCert := ⟨(3000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1344536⟩
def lmout_s10_75 : LagrangeMoutCert := ⟨(3100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1366179⟩
def lmout_s10_76 : LagrangeMoutCert := ⟨(3300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1399759⟩
def lmout_s10_77 : LagrangeMoutCert := ⟨(3600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1451682⟩
def lmout_s10_78 : LagrangeMoutCert := ⟨(3700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1474497⟩
def lmout_s10_79 : LagrangeMoutCert := ⟨(3800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1489490⟩
def lmout_s10_80 : LagrangeMoutCert := ⟨(3900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1504636⟩
def lmout_s10_81 : LagrangeMoutCert := ⟨(4200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1551003⟩
def lmout_s10_82 : LagrangeMoutCert := ⟨(4300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1566774⟩
def lmout_s10_83 : LagrangeMoutCert := ⟨(4400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1582705⟩
def lmout_s10_84 : LagrangeMoutCert := ⟨(4800 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1646869⟩
def lmout_s10_85 : LagrangeMoutCert := ⟨(5200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1703093⟩
def lmout_s10_86 : LagrangeMoutCert := ⟨(5500 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1746515⟩
def lmout_s10_87 : LagrangeMoutCert := ⟨(5800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1792982⟩
def lmout_s10_88 : LagrangeMoutCert := ⟨(6400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1869095⟩
def lmout_s10_89 : LagrangeMoutCert := ⟨(7000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1955309⟩
def lmout_s10_90 : LagrangeMoutCert := ⟨(7100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1966472⟩
def lmout_s10_91 : LagrangeMoutCert := ⟨(7700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2034796⟩
def lmout_s10_92 : LagrangeMoutCert := ⟨(8300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2105494⟩
def lmout_s10_93 : LagrangeMoutCert := ⟨(8700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2162475⟩
def lmout_s10_94 : LagrangeMoutCert := ⟨(8800 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2172559⟩
def lmout_s10_95 : LagrangeMoutCert := ⟨(8900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2182690⟩
def lmout_s10_96 : LagrangeMoutCert := ⟨(9500 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2244474⟩
def lmout_s10_97 : LagrangeMoutCert := ⟨(10000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2297294⟩
def lmout_s10_98 : LagrangeMoutCert := ⟨(11000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2414481⟩
def lmout_s10_99 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2794892⟩
def lmout_s10_100 : LagrangeMoutCert := ⟨(17000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2971003⟩
def lmout_s10_101 : LagrangeMoutCert := ⟨(18000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3065703⟩
def lmout_s10_102 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3141861⟩
def lmout_s10_103 : LagrangeMoutCert := ⟨(25000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3606274⟩
def lmout_s10_104 : LagrangeMoutCert := ⟨(26000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3677577⟩
def lmout_s10_105 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4033436⟩
def lmout_s10_106 : LagrangeMoutCert := ⟨(33000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4160559⟩
def lmout_s10_107 : LagrangeMoutCert := ⟨(36000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4391688⟩
def lmout_s10_108 : LagrangeMoutCert := ⟨(37000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4445621⟩
def lmout_s10_109 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4611425⟩
def lmout_s10_110 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4668055⟩
def lmout_s10_111 : LagrangeMoutCert := ⟨(42000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4725380⟩
def lmout_s10_112 : LagrangeMoutCert := ⟨(46000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4961797⟩
def lmout_s10_113 : LagrangeMoutCert := ⟨(48000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5108722⟩
def lmout_s10_114 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5157629⟩
def lmout_s10_115 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5256851⟩
def lmout_s10_116 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5307174⟩
def lmout_s10_117 : LagrangeMoutCert := ⟨(56000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5513327⟩
def lmout_s10_118 : LagrangeMoutCert := ⟨(57000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5566103⟩
def lmout_s10_119 : LagrangeMoutCert := ⟨(59000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5673174⟩
def lmout_s10_120 : LagrangeMoutCert := ⟨(60000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5727479⟩
def lmout_s10_121 : LagrangeMoutCert := ⟨(62000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5878720⟩
def lmout_s10_122 : LagrangeMoutCert := ⟨(63000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5922240⟩
def lmout_s10_123 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6054741⟩
def lmout_s10_124 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6144716⟩
def lmout_s10_125 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6190204⟩
def lmout_s10_126 : LagrangeMoutCert := ⟨(70000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6236027⟩
def lmout_s10_127 : LagrangeMoutCert := ⟨(74000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6422736⟩
def lmout_s10_128 : LagrangeMoutCert := ⟨(78000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6615027⟩
def lmout_s10_129 : LagrangeMoutCert := ⟨(79000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6663992⟩
def lmout_s10_130 : LagrangeMoutCert := ⟨(80000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6785816⟩
def lmout_s10_131 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6980578⟩
def lmout_s10_132 : LagrangeMoutCert := ⟨(86000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7020195⟩
def lmout_s10_133 : LagrangeMoutCert := ⟨(88000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7100105⟩
def lmout_s10_134 : LagrangeMoutCert := ⟨(92000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7262662⟩
def lmout_s10_135 : LagrangeMoutCert := ⟨(93000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7303879⟩
def lmout_s10_136 : LagrangeMoutCert := ⟨(96000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7428937⟩
def lmout_s10_137 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 9200713⟩
def lmout_s10_138 : LagrangeMoutCert := ⟨(120000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 9666596⟩
def lmout_s10_139 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 10141252⟩
def lmout_s10_140 : LagrangeMoutCert := ⟨(140000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 10587263⟩
def lmout_s10_141 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 11041202⟩
def lmout_s10_142 : LagrangeMoutCert := ⟨(160000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 11461463⟩
def lmout_s10_143 : LagrangeMoutCert := ⟨(170000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 11912512⟩
def lmout_s10_144 : LagrangeMoutCert := ⟨(180000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 12304317⟩
def lmout_s10_145 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 13134156⟩
def lmout_s10_146 : LagrangeMoutCert := ⟨(230000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 14313240⟩
def lmout_s10_147 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 14662128⟩
def lmout_s10_148 : LagrangeMoutCert := ⟨(250000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 15019957⟩
def lmout_s10_149 : LagrangeMoutCert := ⟨(260000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 15386140⟩
def lmout_s10_150 : LagrangeMoutCert := ⟨(270000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 15793881⟩
def lmout_s10_151 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 16123979⟩
def lmout_s10_152 : LagrangeMoutCert := ⟨(290000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 16460965⟩
def lmout_s10_153 : LagrangeMoutCert := ⟨(300000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 16805563⟩
def lmout_s10_154 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17540864⟩
def lmout_s10_155 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18173900⟩
def lmout_s10_156 : LagrangeMoutCert := ⟨(350000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18498727⟩
def lmout_s10_157 : LagrangeMoutCert := ⟨(360000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18829358⟩
def lmout_s10_158 : LagrangeMoutCert := ⟨(370000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19232870⟩
def lmout_s10_159 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20125848⟩
def lmout_s10_160 : LagrangeMoutCert := ⟨(440000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 21448538⟩
def lmout_s10_161 : LagrangeMoutCert := ⟨(480000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22581566⟩
def lmout_s10_162 : LagrangeMoutCert := ⟨(490000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22873926⟩
def lmout_s10_163 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24126113⟩
def lmout_s10_164 : LagrangeMoutCert := ⟨(580000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25478824⟩
def lmout_s10_165 : LagrangeMoutCert := ⟨(590000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25758208⟩
def lmout_s10_166 : LagrangeMoutCert := ⟨(630000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26966395⟩
def lmout_s10_167 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 27215912⟩
def lmout_s10_168 : LagrangeMoutCert := ⟨(650000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 27467736⟩
def lmout_s10_169 : LagrangeMoutCert := ⟨(690000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28499606⟩
def lmout_s10_170 : LagrangeMoutCert := ⟨(700000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28763364⟩
def lmout_s10_171 : LagrangeMoutCert := ⟨(710000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 29029563⟩
def lmout_s10_172 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 30205002⟩
def lmout_s10_173 : LagrangeMoutCert := ⟨(930000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 34704883⟩
def lmout_s10_174 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 38818998⟩
def lmout_s10_175 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 40984208⟩
def lmout_s10_176 : LagrangeMoutCert := ⟨(1300000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 2, (1 : ℚ) / 43465843⟩
def lmout_s10_177 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 45471816⟩
def lmout_s10_178 : LagrangeMoutCert := ⟨(1500000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 47569102⟩
def lmout_s10_179 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 49923464⟩
def lmout_s10_180 : LagrangeMoutCert := ⟨(1900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 2, (1 : ℚ) / 56226640⟩
def lmout_s10_181 : LagrangeMoutCert := ⟨(2200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 61657379⟩
def lmout_s10_182 : LagrangeMoutCert := ⟨(2300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 63581218⟩
def lmout_s10_183 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 65792732⟩
def lmout_s10_184 : LagrangeMoutCert := ⟨(2500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 67470233⟩
def lmout_s10_185 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 69190500⟩
def lmout_s10_186 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 76658367⟩
def lmout_s10_187 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 78247851⟩
def lmout_s10_188 : LagrangeMoutCert := ⟨(3900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 91741242⟩
def lmout_s10_189 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 93280237⟩
def lmout_s10_190 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 94845046⟩
def lmout_s10_191 : LagrangeMoutCert := ⟨(4200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 96436100⟩
def lmout_s10_192 : LagrangeMoutCert := ⟨(4300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 98053840⟩
def lmout_s10_193 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 106221196⟩
def lmout_s10_194 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 109108039⟩
def lmout_s10_195 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 110580745⟩
def lmout_s10_196 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 112073327⟩
def lmout_s10_197 : LagrangeMoutCert := ⟨(5500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 117921721⟩
def lmout_s10_198 : LagrangeMoutCert := ⟨(5600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 119198153⟩
def lmout_s10_199 : LagrangeMoutCert := ⟨(5900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 123100879⟩
def lmout_s10_200 : LagrangeMoutCert := ⟨(6000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 124429977⟩
def lmout_s10_201 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 125773422⟩
def lmout_s10_202 : LagrangeMoutCert := ⟨(6400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 129891401⟩
def lmout_s10_203 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 132711342⟩
def lmout_s10_204 : LagrangeMoutCert := ⟨(7800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 149810261⟩
def lmout_s10_205 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 156350040⟩
def lmout_s10_206 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 167392823⟩
def lmout_s10_207 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 169669118⟩
def lmout_s10_208 : LagrangeMoutCert := ⟨(9900000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 177882654⟩
def lmout_s10_209 : LagrangeMoutCert := ⟨(11000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 191600201⟩
def lmout_s10_210 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 205354042⟩
def lmout_s10_211 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 216527167⟩
def lmout_s10_212 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 252743890⟩
def lmout_s10_213 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 263384970⟩
def lmout_s10_214 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 298989323⟩
def lmout_s10_215 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 318645420⟩
def lmout_s10_216 : LagrangeMoutCert := ⟨(24000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 339593496⟩
def lmout_s10_217 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 372651259⟩
def lmout_s10_218 : LagrangeMoutCert := ⟨(28000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 381839872⟩
def lmout_s10_219 : LagrangeMoutCert := ⟨(29000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 391255015⟩
def lmout_s10_220 : LagrangeMoutCert := ⟨(33000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 437082966⟩
def lmout_s10_221 : LagrangeMoutCert := ⟨(34000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 445226935⟩
def lmout_s10_222 : LagrangeMoutCert := ⟨(46000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 558482874⟩
def lmout_s10_223 : LagrangeMoutCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 650386254⟩
def lmout_s10_224 : LagrangeMoutCert := ⟨(70000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 761073874⟩
def lmout_s10_225 : LagrangeMoutCert := ⟨(73000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 784902582⟩
def lmout_s10_226 : LagrangeMoutCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 826286124⟩
def lmout_s10_227 : LagrangeMoutCert := ⟨(89000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 919682687⟩
def lmout_s10_228 : LagrangeMoutCert := ⟨(92000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 940710720⟩
def lmout_s10_229 : LagrangeMoutCert := ⟨(110000000 : ℚ), (973 : ℚ) / 10000, (487 : ℚ) / 5000, 4, (1 : ℚ) / 1462050364⟩
def lmout_s10_230 : LagrangeMoutCert := ⟨(120000000 : ℚ), (963 : ℚ) / 10000, (241 : ℚ) / 2500, 4, (1 : ℚ) / 1568703992⟩
def lmout_s10_231 : LagrangeMoutCert := ⟨(140000000 : ℚ), (189 : ℚ) / 2000, (473 : ℚ) / 5000, 4, (1 : ℚ) / 1777830732⟩
def lmout_s10_232 : LagrangeMoutCert := ⟨(190000000 : ℚ), (91 : ℚ) / 1000, (911 : ℚ) / 10000, 4, (1 : ℚ) / 2281369530⟩
def lmout_s10_233 : LagrangeMoutCert := ⟨(220000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 2573313280⟩
def lmout_s10_234 : LagrangeMoutCert := ⟨(230000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 2669156175⟩
def lmout_s10_235 : LagrangeMoutCert := ⟨(240000000 : ℚ), (221 : ℚ) / 2500, (177 : ℚ) / 2000, 4, (1 : ℚ) / 2764431966⟩
def lmout_s10_236 : LagrangeMoutCert := ⟨(330000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 3597987445⟩
def lmout_s10_237 : LagrangeMoutCert := ⟨(960000000 : ℚ), (149 : ℚ) / 2000, (373 : ℚ) / 5000, 4, (1 : ℚ) / 8827685301⟩
def lmout_s10_238 : LagrangeMoutCert := ⟨(1100000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 9912437768⟩
def lmout_s10_239 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (711 : ℚ) / 10000, (89 : ℚ) / 1250, 4, (1 : ℚ) / 12179882426⟩
def lmout_s10_240 : LagrangeMoutCert := ⟨(4000000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 30188331370⟩
def lmout_s10_241 : LagrangeMoutCert := ⟨(5200000000 : ℚ), (151 : ℚ) / 2500, (121 : ℚ) / 2000, 4, (1 : ℚ) / 37973123388⟩
def lmout_s10_242 : LagrangeMoutCert := ⟨(5900000000 : ℚ), (119 : ℚ) / 2000, (149 : ℚ) / 2500, 4, (1 : ℚ) / 42420588686⟩
def lmout_s10_243 : LagrangeMoutCert := ⟨(15000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 96817420801⟩
def lmout_s10_244 : LagrangeMoutCert := ⟨(17000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 108241630112⟩
def lmout_s10_245 : LagrangeMoutCert := ⟨(82000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 446891056253⟩
def lmout_s10_246 : LagrangeMoutCert := ⟨(110000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 584032261232⟩
def lmout_s10_247 : LagrangeMoutCert := ⟨(270000000000 : ℚ), (37 : ℚ) / 1000, (371 : ℚ) / 10000, 4, (1 : ℚ) / 1330542960419⟩
def lmout_s10_248 : LagrangeMoutCert := ⟨(1500000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 6534775817910⟩
def lmout_s10_249 : LagrangeMoutCert := ⟨(4700000000000 : ℚ), (259 : ℚ) / 10000, (13 : ℚ) / 500, 4, (1 : ℚ) / 19090146359791⟩

def hw_r1_s10_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (574461 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨6, (289013 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨7, (29967 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 11 10 5549 2000 199829 100000 1311 1250 calc_s10_1)⟩, ⟨8, (80091 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 47919 20000 200141 100000 53571 50000 calc_s10_2)⟩, ⟨9, (8575 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 47919 20000 200141 100000 53571 50000 calc_s10_2)⟩, ⟨10, (23219 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 1041 500 200399 100000 54421 50000 calc_s10_3)⟩, ⟨11, (1261 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 1041 500 200399 100000 54421 50000 calc_s10_3)⟩, ⟨12, (687 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 40123 20000 2203 2000 calc_s10_4)⟩, ⟨13, (943 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 40123 20000 2203 2000 calc_s10_4)⟩]
theorem hw_r1_s10_0_l0_i0_ok : hw_r1_s10_0_l0_i0.all (QuarticHWEntryIgnition.check 18 (19 / 5) (93 / 20) none) = true := by native_decide
def rpp_r1_s10_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (28 / 3125), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e0 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (1841 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e1 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (2841 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e2 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (39 / 1000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e3 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (31 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e4 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (591 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e5 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (701 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e6 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (33 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e7 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (241 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e8 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e9 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (651 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e10 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (1517 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e11 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (701 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e12 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (33 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e13 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (963 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (69 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (7 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (8 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (19 : ℚ) / 250⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e14 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e15 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (651 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e16 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (1517 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e17 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (14 / 125), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (8 : ℚ) / 125⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (4 : ℚ) / 25⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e18 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (1301 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (17 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (23 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (139 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (69 : ℚ) / 500⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e19 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (1517 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(0 : ℚ), (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e20 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3253 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e21 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (51 / 1250), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e22 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (31 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e23 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (591 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e24 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (701 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e25 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (33 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e26 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (241 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e27 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e28 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (651 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e29 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (591 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e30 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (701 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e31 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (33 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e32 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (241 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e33 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e34 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (651 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e35 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (241 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e36 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e37 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (651 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e38 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (651 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e39 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (31 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e40 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (591 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e41 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (701 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e42 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (33 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e43 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (241 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e44 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e45 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (33 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e46 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (241 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e47 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (1121 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e48 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (2441 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e49 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (3253 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e50 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (51 / 1250), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e51 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (31 / 625), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e52 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (591 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e53 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (701 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e54 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (33 / 400), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e55 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (241 / 2500), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e56 = true := by native_decide
def rpp_r1_s10_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s10_0_l0_i0_e0, rpp_r1_s10_0_l0_i0_e1, rpp_r1_s10_0_l0_i0_e2, rpp_r1_s10_0_l0_i0_e3, rpp_r1_s10_0_l0_i0_e4, rpp_r1_s10_0_l0_i0_e5, rpp_r1_s10_0_l0_i0_e6, rpp_r1_s10_0_l0_i0_e7, rpp_r1_s10_0_l0_i0_e8, rpp_r1_s10_0_l0_i0_e9, rpp_r1_s10_0_l0_i0_e10, rpp_r1_s10_0_l0_i0_e11, rpp_r1_s10_0_l0_i0_e12, rpp_r1_s10_0_l0_i0_e13, rpp_r1_s10_0_l0_i0_e14, rpp_r1_s10_0_l0_i0_e15, rpp_r1_s10_0_l0_i0_e16, rpp_r1_s10_0_l0_i0_e17, rpp_r1_s10_0_l0_i0_e18, rpp_r1_s10_0_l0_i0_e19, rpp_r1_s10_0_l0_i0_e20, rpp_r1_s10_0_l0_i0_e21, rpp_r1_s10_0_l0_i0_e22, rpp_r1_s10_0_l0_i0_e23, rpp_r1_s10_0_l0_i0_e24, rpp_r1_s10_0_l0_i0_e25, rpp_r1_s10_0_l0_i0_e26, rpp_r1_s10_0_l0_i0_e27, rpp_r1_s10_0_l0_i0_e28, rpp_r1_s10_0_l0_i0_e29, rpp_r1_s10_0_l0_i0_e30, rpp_r1_s10_0_l0_i0_e31, rpp_r1_s10_0_l0_i0_e32, rpp_r1_s10_0_l0_i0_e33, rpp_r1_s10_0_l0_i0_e34, rpp_r1_s10_0_l0_i0_e35, rpp_r1_s10_0_l0_i0_e36, rpp_r1_s10_0_l0_i0_e37, rpp_r1_s10_0_l0_i0_e38, rpp_r1_s10_0_l0_i0_e39, rpp_r1_s10_0_l0_i0_e40, rpp_r1_s10_0_l0_i0_e41, rpp_r1_s10_0_l0_i0_e42, rpp_r1_s10_0_l0_i0_e43, rpp_r1_s10_0_l0_i0_e44, rpp_r1_s10_0_l0_i0_e45, rpp_r1_s10_0_l0_i0_e46, rpp_r1_s10_0_l0_i0_e47, rpp_r1_s10_0_l0_i0_e48, rpp_r1_s10_0_l0_i0_e49, rpp_r1_s10_0_l0_i0_e50, rpp_r1_s10_0_l0_i0_e51, rpp_r1_s10_0_l0_i0_e52, rpp_r1_s10_0_l0_i0_e53, rpp_r1_s10_0_l0_i0_e54, rpp_r1_s10_0_l0_i0_e55, rpp_r1_s10_0_l0_i0_e56]
theorem rpp_r1_s10_0_l0_i0_ok : rpp_r1_s10_0_l0_i0.all (QuarticRppEntryIgnition.check 18 (19 / 5) (93 / 20) none) = true := by
  simp only [rpp_r1_s10_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s10_0_l0_i0_e0_ok, rpp_r1_s10_0_l0_i0_e1_ok, rpp_r1_s10_0_l0_i0_e2_ok, rpp_r1_s10_0_l0_i0_e3_ok, rpp_r1_s10_0_l0_i0_e4_ok, rpp_r1_s10_0_l0_i0_e5_ok, rpp_r1_s10_0_l0_i0_e6_ok, rpp_r1_s10_0_l0_i0_e7_ok, rpp_r1_s10_0_l0_i0_e8_ok, rpp_r1_s10_0_l0_i0_e9_ok, rpp_r1_s10_0_l0_i0_e10_ok, rpp_r1_s10_0_l0_i0_e11_ok, rpp_r1_s10_0_l0_i0_e12_ok, rpp_r1_s10_0_l0_i0_e13_ok, rpp_r1_s10_0_l0_i0_e14_ok, rpp_r1_s10_0_l0_i0_e15_ok, rpp_r1_s10_0_l0_i0_e16_ok, rpp_r1_s10_0_l0_i0_e17_ok, rpp_r1_s10_0_l0_i0_e18_ok, rpp_r1_s10_0_l0_i0_e19_ok, rpp_r1_s10_0_l0_i0_e20_ok, rpp_r1_s10_0_l0_i0_e21_ok, rpp_r1_s10_0_l0_i0_e22_ok, rpp_r1_s10_0_l0_i0_e23_ok, rpp_r1_s10_0_l0_i0_e24_ok, rpp_r1_s10_0_l0_i0_e25_ok, rpp_r1_s10_0_l0_i0_e26_ok, rpp_r1_s10_0_l0_i0_e27_ok, rpp_r1_s10_0_l0_i0_e28_ok, rpp_r1_s10_0_l0_i0_e29_ok, rpp_r1_s10_0_l0_i0_e30_ok, rpp_r1_s10_0_l0_i0_e31_ok, rpp_r1_s10_0_l0_i0_e32_ok, rpp_r1_s10_0_l0_i0_e33_ok, rpp_r1_s10_0_l0_i0_e34_ok, rpp_r1_s10_0_l0_i0_e35_ok, rpp_r1_s10_0_l0_i0_e36_ok, rpp_r1_s10_0_l0_i0_e37_ok, rpp_r1_s10_0_l0_i0_e38_ok, rpp_r1_s10_0_l0_i0_e39_ok, rpp_r1_s10_0_l0_i0_e40_ok, rpp_r1_s10_0_l0_i0_e41_ok, rpp_r1_s10_0_l0_i0_e42_ok, rpp_r1_s10_0_l0_i0_e43_ok, rpp_r1_s10_0_l0_i0_e44_ok, rpp_r1_s10_0_l0_i0_e45_ok, rpp_r1_s10_0_l0_i0_e46_ok, rpp_r1_s10_0_l0_i0_e47_ok, rpp_r1_s10_0_l0_i0_e48_ok, rpp_r1_s10_0_l0_i0_e49_ok, rpp_r1_s10_0_l0_i0_e50_ok, rpp_r1_s10_0_l0_i0_e51_ok, rpp_r1_s10_0_l0_i0_e52_ok, rpp_r1_s10_0_l0_i0_e53_ok, rpp_r1_s10_0_l0_i0_e54_ok, rpp_r1_s10_0_l0_i0_e55_ok, rpp_r1_s10_0_l0_i0_e56_ok]
def hw_r1_s10_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (702959 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨6, (353661 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨7, (44482 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨8, (22393 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 75953 20000 49853 25000 25617 25000 calc_s10_0)⟩, ⟨9, (11647 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 200141 100000 53571 50000 calc_s10_2)⟩, ⟨10, 1247, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 200141 100000 53571 50000 calc_s10_2)⟩, ⟨11, (13351 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 200141 100000 53571 50000 calc_s10_2)⟩, ⟨12, (3589 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 200399 100000 54421 50000 calc_s10_3)⟩, ⟨13, (1949 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 200399 100000 54421 50000 calc_s10_3)⟩]
theorem hw_r1_s10_1_l0_i0_ok : hw_r1_s10_1_l0_i0.all (QuarticHWEntryIgnition.check 18 (93 / 20) (57 / 10) none) = true := by native_decide
def rpp_r1_s10_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (89 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e0 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (91 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e1 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (141 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e2 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (387 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e3 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (1 / 20), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e4 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (599 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e5 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (703 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e6 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (821 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e7 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e8 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e9 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (259 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e10 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (377 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e11 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (703 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e12 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (821 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (1 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e13 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (1 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e14 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e15 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (259 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e16 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (377 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e17 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(3 : ℚ) / 20, (9 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e18 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (647 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (5 : ℚ) / 16384, (17 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e19 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (377 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(0 : ℚ), (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e20 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (41 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e21 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (207 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e22 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (503 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e23 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (599 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e24 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (703 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e25 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (821 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e26 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e27 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e28 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (259 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e29 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (599 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e30 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (703 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e31 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (821 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e32 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e33 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e34 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (259 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e35 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e36 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e37 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (259 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e38 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (259 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e39 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (503 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e40 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (599 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e41 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (703 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e42 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (821 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e43 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e44 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e45 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (821 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e46 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (479 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e47 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (223 / 2000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e48 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (49 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e49 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (41 / 1250), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e50 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (207 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e51 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (503 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e52 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (599 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e53 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (703 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e54 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (821 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e55 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (479 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e56 = true := by native_decide
def rpp_r1_s10_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s10_1_l0_i0_e0, rpp_r1_s10_1_l0_i0_e1, rpp_r1_s10_1_l0_i0_e2, rpp_r1_s10_1_l0_i0_e3, rpp_r1_s10_1_l0_i0_e4, rpp_r1_s10_1_l0_i0_e5, rpp_r1_s10_1_l0_i0_e6, rpp_r1_s10_1_l0_i0_e7, rpp_r1_s10_1_l0_i0_e8, rpp_r1_s10_1_l0_i0_e9, rpp_r1_s10_1_l0_i0_e10, rpp_r1_s10_1_l0_i0_e11, rpp_r1_s10_1_l0_i0_e12, rpp_r1_s10_1_l0_i0_e13, rpp_r1_s10_1_l0_i0_e14, rpp_r1_s10_1_l0_i0_e15, rpp_r1_s10_1_l0_i0_e16, rpp_r1_s10_1_l0_i0_e17, rpp_r1_s10_1_l0_i0_e18, rpp_r1_s10_1_l0_i0_e19, rpp_r1_s10_1_l0_i0_e20, rpp_r1_s10_1_l0_i0_e21, rpp_r1_s10_1_l0_i0_e22, rpp_r1_s10_1_l0_i0_e23, rpp_r1_s10_1_l0_i0_e24, rpp_r1_s10_1_l0_i0_e25, rpp_r1_s10_1_l0_i0_e26, rpp_r1_s10_1_l0_i0_e27, rpp_r1_s10_1_l0_i0_e28, rpp_r1_s10_1_l0_i0_e29, rpp_r1_s10_1_l0_i0_e30, rpp_r1_s10_1_l0_i0_e31, rpp_r1_s10_1_l0_i0_e32, rpp_r1_s10_1_l0_i0_e33, rpp_r1_s10_1_l0_i0_e34, rpp_r1_s10_1_l0_i0_e35, rpp_r1_s10_1_l0_i0_e36, rpp_r1_s10_1_l0_i0_e37, rpp_r1_s10_1_l0_i0_e38, rpp_r1_s10_1_l0_i0_e39, rpp_r1_s10_1_l0_i0_e40, rpp_r1_s10_1_l0_i0_e41, rpp_r1_s10_1_l0_i0_e42, rpp_r1_s10_1_l0_i0_e43, rpp_r1_s10_1_l0_i0_e44, rpp_r1_s10_1_l0_i0_e45, rpp_r1_s10_1_l0_i0_e46, rpp_r1_s10_1_l0_i0_e47, rpp_r1_s10_1_l0_i0_e48, rpp_r1_s10_1_l0_i0_e49, rpp_r1_s10_1_l0_i0_e50, rpp_r1_s10_1_l0_i0_e51, rpp_r1_s10_1_l0_i0_e52, rpp_r1_s10_1_l0_i0_e53, rpp_r1_s10_1_l0_i0_e54, rpp_r1_s10_1_l0_i0_e55, rpp_r1_s10_1_l0_i0_e56]
theorem rpp_r1_s10_1_l0_i0_ok : rpp_r1_s10_1_l0_i0.all (QuarticRppEntryIgnition.check 18 (93 / 20) (57 / 10) none) = true := by
  simp only [rpp_r1_s10_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s10_1_l0_i0_e0_ok, rpp_r1_s10_1_l0_i0_e1_ok, rpp_r1_s10_1_l0_i0_e2_ok, rpp_r1_s10_1_l0_i0_e3_ok, rpp_r1_s10_1_l0_i0_e4_ok, rpp_r1_s10_1_l0_i0_e5_ok, rpp_r1_s10_1_l0_i0_e6_ok, rpp_r1_s10_1_l0_i0_e7_ok, rpp_r1_s10_1_l0_i0_e8_ok, rpp_r1_s10_1_l0_i0_e9_ok, rpp_r1_s10_1_l0_i0_e10_ok, rpp_r1_s10_1_l0_i0_e11_ok, rpp_r1_s10_1_l0_i0_e12_ok, rpp_r1_s10_1_l0_i0_e13_ok, rpp_r1_s10_1_l0_i0_e14_ok, rpp_r1_s10_1_l0_i0_e15_ok, rpp_r1_s10_1_l0_i0_e16_ok, rpp_r1_s10_1_l0_i0_e17_ok, rpp_r1_s10_1_l0_i0_e18_ok, rpp_r1_s10_1_l0_i0_e19_ok, rpp_r1_s10_1_l0_i0_e20_ok, rpp_r1_s10_1_l0_i0_e21_ok, rpp_r1_s10_1_l0_i0_e22_ok, rpp_r1_s10_1_l0_i0_e23_ok, rpp_r1_s10_1_l0_i0_e24_ok, rpp_r1_s10_1_l0_i0_e25_ok, rpp_r1_s10_1_l0_i0_e26_ok, rpp_r1_s10_1_l0_i0_e27_ok, rpp_r1_s10_1_l0_i0_e28_ok, rpp_r1_s10_1_l0_i0_e29_ok, rpp_r1_s10_1_l0_i0_e30_ok, rpp_r1_s10_1_l0_i0_e31_ok, rpp_r1_s10_1_l0_i0_e32_ok, rpp_r1_s10_1_l0_i0_e33_ok, rpp_r1_s10_1_l0_i0_e34_ok, rpp_r1_s10_1_l0_i0_e35_ok, rpp_r1_s10_1_l0_i0_e36_ok, rpp_r1_s10_1_l0_i0_e37_ok, rpp_r1_s10_1_l0_i0_e38_ok, rpp_r1_s10_1_l0_i0_e39_ok, rpp_r1_s10_1_l0_i0_e40_ok, rpp_r1_s10_1_l0_i0_e41_ok, rpp_r1_s10_1_l0_i0_e42_ok, rpp_r1_s10_1_l0_i0_e43_ok, rpp_r1_s10_1_l0_i0_e44_ok, rpp_r1_s10_1_l0_i0_e45_ok, rpp_r1_s10_1_l0_i0_e46_ok, rpp_r1_s10_1_l0_i0_e47_ok, rpp_r1_s10_1_l0_i0_e48_ok, rpp_r1_s10_1_l0_i0_e49_ok, rpp_r1_s10_1_l0_i0_e50_ok, rpp_r1_s10_1_l0_i0_e51_ok, rpp_r1_s10_1_l0_i0_e52_ok, rpp_r1_s10_1_l0_i0_e53_ok, rpp_r1_s10_1_l0_i0_e54_ok, rpp_r1_s10_1_l0_i0_e55_ok, rpp_r1_s10_1_l0_i0_e56_ok]
def hw_r1_s10_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (215423 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨6, 21676, QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨7, (109053 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨8, (10973 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨9, (11041 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨10, (13887 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 99383 50000 1 1 calc_s10_5)⟩, ⟨11, (14229 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 11 10 8681 2500 199829 100000 1311 1250 calc_s10_1)⟩, ⟨12, (1513 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 200141 100000 53571 50000 calc_s10_2)⟩, ⟨13, (405 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 200141 100000 53571 50000 calc_s10_2)⟩]
theorem hw_r1_s10_2_l0_i0_ok : hw_r1_s10_2_l0_i0.all (QuarticHWEntryIgnition.check 18 (57 / 10) 7 none) = true := by native_decide
def rpp_r1_s10_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (11 / 1250), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e0 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (181 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (1 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e1 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (7 / 250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (1 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e2 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (77 / 2000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (1 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e3 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (497 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (1 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e4 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (607 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e5 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (89 / 1250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e6 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (827 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e7 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e8 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e9 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e10 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (1499 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e11 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (89 / 1250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (1 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e12 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (827 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (1 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e13 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (1 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e14 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e15 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e16 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (1499 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e17 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e18 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(7 : ℚ) / 10, (4 : ℚ), (1 : ℚ)⟩], [⟨(7 : ℚ) / 10, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e19 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (1499 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(7 : ℚ) / 10, (4 : ℚ), (0 : ℚ)⟩], [⟨(7 : ℚ) / 10, (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e20 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (331 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e21 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (209 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e22 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (51 / 1000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e23 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (607 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e24 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (89 / 1250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e25 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (827 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e26 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e27 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e28 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e29 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (607 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e30 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (89 / 1250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e31 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (827 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e32 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e33 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e34 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e35 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e36 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e37 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e38 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1287 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e39 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (51 / 1000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e40 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (607 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e41 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (89 / 1250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e42 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (827 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e43 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e44 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e45 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (827 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e46 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (239 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e47 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (277 / 2500), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e48 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (123 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e49 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (331 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e50 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (209 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e51 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (51 / 1000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e52 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (607 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e53 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (89 / 1250), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e54 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (827 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e55 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (239 / 2500), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e56 = true := by native_decide
def rpp_r1_s10_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s10_2_l0_i0_e0, rpp_r1_s10_2_l0_i0_e1, rpp_r1_s10_2_l0_i0_e2, rpp_r1_s10_2_l0_i0_e3, rpp_r1_s10_2_l0_i0_e4, rpp_r1_s10_2_l0_i0_e5, rpp_r1_s10_2_l0_i0_e6, rpp_r1_s10_2_l0_i0_e7, rpp_r1_s10_2_l0_i0_e8, rpp_r1_s10_2_l0_i0_e9, rpp_r1_s10_2_l0_i0_e10, rpp_r1_s10_2_l0_i0_e11, rpp_r1_s10_2_l0_i0_e12, rpp_r1_s10_2_l0_i0_e13, rpp_r1_s10_2_l0_i0_e14, rpp_r1_s10_2_l0_i0_e15, rpp_r1_s10_2_l0_i0_e16, rpp_r1_s10_2_l0_i0_e17, rpp_r1_s10_2_l0_i0_e18, rpp_r1_s10_2_l0_i0_e19, rpp_r1_s10_2_l0_i0_e20, rpp_r1_s10_2_l0_i0_e21, rpp_r1_s10_2_l0_i0_e22, rpp_r1_s10_2_l0_i0_e23, rpp_r1_s10_2_l0_i0_e24, rpp_r1_s10_2_l0_i0_e25, rpp_r1_s10_2_l0_i0_e26, rpp_r1_s10_2_l0_i0_e27, rpp_r1_s10_2_l0_i0_e28, rpp_r1_s10_2_l0_i0_e29, rpp_r1_s10_2_l0_i0_e30, rpp_r1_s10_2_l0_i0_e31, rpp_r1_s10_2_l0_i0_e32, rpp_r1_s10_2_l0_i0_e33, rpp_r1_s10_2_l0_i0_e34, rpp_r1_s10_2_l0_i0_e35, rpp_r1_s10_2_l0_i0_e36, rpp_r1_s10_2_l0_i0_e37, rpp_r1_s10_2_l0_i0_e38, rpp_r1_s10_2_l0_i0_e39, rpp_r1_s10_2_l0_i0_e40, rpp_r1_s10_2_l0_i0_e41, rpp_r1_s10_2_l0_i0_e42, rpp_r1_s10_2_l0_i0_e43, rpp_r1_s10_2_l0_i0_e44, rpp_r1_s10_2_l0_i0_e45, rpp_r1_s10_2_l0_i0_e46, rpp_r1_s10_2_l0_i0_e47, rpp_r1_s10_2_l0_i0_e48, rpp_r1_s10_2_l0_i0_e49, rpp_r1_s10_2_l0_i0_e50, rpp_r1_s10_2_l0_i0_e51, rpp_r1_s10_2_l0_i0_e52, rpp_r1_s10_2_l0_i0_e53, rpp_r1_s10_2_l0_i0_e54, rpp_r1_s10_2_l0_i0_e55, rpp_r1_s10_2_l0_i0_e56]
theorem rpp_r1_s10_2_l0_i0_ok : rpp_r1_s10_2_l0_i0.all (QuarticRppEntryIgnition.check 18 (57 / 10) 7 none) = true := by
  simp only [rpp_r1_s10_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s10_2_l0_i0_e0_ok, rpp_r1_s10_2_l0_i0_e1_ok, rpp_r1_s10_2_l0_i0_e2_ok, rpp_r1_s10_2_l0_i0_e3_ok, rpp_r1_s10_2_l0_i0_e4_ok, rpp_r1_s10_2_l0_i0_e5_ok, rpp_r1_s10_2_l0_i0_e6_ok, rpp_r1_s10_2_l0_i0_e7_ok, rpp_r1_s10_2_l0_i0_e8_ok, rpp_r1_s10_2_l0_i0_e9_ok, rpp_r1_s10_2_l0_i0_e10_ok, rpp_r1_s10_2_l0_i0_e11_ok, rpp_r1_s10_2_l0_i0_e12_ok, rpp_r1_s10_2_l0_i0_e13_ok, rpp_r1_s10_2_l0_i0_e14_ok, rpp_r1_s10_2_l0_i0_e15_ok, rpp_r1_s10_2_l0_i0_e16_ok, rpp_r1_s10_2_l0_i0_e17_ok, rpp_r1_s10_2_l0_i0_e18_ok, rpp_r1_s10_2_l0_i0_e19_ok, rpp_r1_s10_2_l0_i0_e20_ok, rpp_r1_s10_2_l0_i0_e21_ok, rpp_r1_s10_2_l0_i0_e22_ok, rpp_r1_s10_2_l0_i0_e23_ok, rpp_r1_s10_2_l0_i0_e24_ok, rpp_r1_s10_2_l0_i0_e25_ok, rpp_r1_s10_2_l0_i0_e26_ok, rpp_r1_s10_2_l0_i0_e27_ok, rpp_r1_s10_2_l0_i0_e28_ok, rpp_r1_s10_2_l0_i0_e29_ok, rpp_r1_s10_2_l0_i0_e30_ok, rpp_r1_s10_2_l0_i0_e31_ok, rpp_r1_s10_2_l0_i0_e32_ok, rpp_r1_s10_2_l0_i0_e33_ok, rpp_r1_s10_2_l0_i0_e34_ok, rpp_r1_s10_2_l0_i0_e35_ok, rpp_r1_s10_2_l0_i0_e36_ok, rpp_r1_s10_2_l0_i0_e37_ok, rpp_r1_s10_2_l0_i0_e38_ok, rpp_r1_s10_2_l0_i0_e39_ok, rpp_r1_s10_2_l0_i0_e40_ok, rpp_r1_s10_2_l0_i0_e41_ok, rpp_r1_s10_2_l0_i0_e42_ok, rpp_r1_s10_2_l0_i0_e43_ok, rpp_r1_s10_2_l0_i0_e44_ok, rpp_r1_s10_2_l0_i0_e45_ok, rpp_r1_s10_2_l0_i0_e46_ok, rpp_r1_s10_2_l0_i0_e47_ok, rpp_r1_s10_2_l0_i0_e48_ok, rpp_r1_s10_2_l0_i0_e49_ok, rpp_r1_s10_2_l0_i0_e50_ok, rpp_r1_s10_2_l0_i0_e51_ok, rpp_r1_s10_2_l0_i0_e52_ok, rpp_r1_s10_2_l0_i0_e53_ok, rpp_r1_s10_2_l0_i0_e54_ok, rpp_r1_s10_2_l0_i0_e55_ok, rpp_r1_s10_2_l0_i0_e56_ok]
end LonelyRunner.StagedCellsN2Delta19
