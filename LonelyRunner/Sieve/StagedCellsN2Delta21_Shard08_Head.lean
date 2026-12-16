
import LonelyRunner.Sieve.StagedCellsN2Delta21_Base


namespace LonelyRunner.StagedCellsN2Delta21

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
set_option linter.all false

def calc_s08_0 : QuarticCalcNegCert := ⟨(18231 : ℚ) / 100000, (9117 : ℚ) / 50000, 8, (30881 : ℚ) / 50000, (30883 : ℚ) / 50000, 4, (46539 : ℚ) / 50000, (46541 : ℚ) / 50000, 4⟩
def calc_s08_1 : QuarticCalcNegCert := ⟨(5247 : ℚ) / 20000, (13119 : ℚ) / 50000, 8, (30301 : ℚ) / 50000, (15151 : ℚ) / 25000, 4, (11083 : ℚ) / 12500, (22167 : ℚ) / 25000, 4⟩
def calc_s08_2 : QuarticCalcNegCert := ⟨(30009 : ℚ) / 100000, (7503 : ℚ) / 25000, 8, (3007 : ℚ) / 5000, (30071 : ℚ) / 50000, 4, (8709 : ℚ) / 10000, (21773 : ℚ) / 25000, 4⟩
def calc_s08_3 : QuarticCalcNegCert := ⟨(16823 : ℚ) / 50000, (33649 : ℚ) / 100000, 8, (29867 : ℚ) / 50000, (7467 : ℚ) / 12500, 4, (21443 : ℚ) / 25000, (42887 : ℚ) / 50000, 4⟩
def calc_s08_4 : QuarticCalcNegCert := ⟨(8109 : ℚ) / 20000, (10137 : ℚ) / 25000, 8, (29523 : ℚ) / 50000, (7381 : ℚ) / 12500, 4, (20917 : ℚ) / 25000, (8367 : ℚ) / 10000, 4⟩
def calc_s08_5 : QuarticCalcNegCert := ⟨(46999 : ℚ) / 100000, (23501 : ℚ) / 50000, 8, (14621 : ℚ) / 25000, (29243 : ℚ) / 50000, 4, (41019 : ℚ) / 50000, (41021 : ℚ) / 50000, 4⟩
def calc_s08_6 : QuarticCalcNegCert := ⟨(1399 : ℚ) / 2500, (55963 : ℚ) / 100000, 8, (28899 : ℚ) / 50000, (289 : ℚ) / 500, 4, (20039 : ℚ) / 25000, (501 : ℚ) / 625, 4⟩
def calc_s08_7 : QuarticCalcNegCert := ⟨(8023 : ℚ) / 12500, (64187 : ℚ) / 100000, 8, (14311 : ℚ) / 25000, (28623 : ℚ) / 50000, 4, (7871 : ℚ) / 10000, (9839 : ℚ) / 12500, 4⟩
def calc_s08_8 : QuarticCalcNegCert := ⟨(4637 : ℚ) / 6250, (14839 : ℚ) / 20000, 8, (7081 : ℚ) / 12500, (1133 : ℚ) / 2000, 4, (7721 : ℚ) / 10000, (19303 : ℚ) / 25000, 4⟩
def lmin_s08_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s08_1 : LagrangeMinCert := ⟨(1 : ℚ) / 4, (1 : ℚ), (1 : ℚ), 2, (23 : ℚ) / 26⟩
def lmin_s08_2 : LagrangeMinCert := ⟨(1 : ℚ) / 2, (1 : ℚ), (1 : ℚ), 2, (18 : ℚ) / 23⟩
def lmin_s08_3 : LagrangeMinCert := ⟨(1 : ℚ), (1 : ℚ), (1 : ℚ), 2, (14 : ℚ) / 23⟩
def lmin_s08_4 : LagrangeMinCert := ⟨(3 : ℚ) / 2, (1 : ℚ), (1 : ℚ), 4, (9 : ℚ) / 19⟩
def lmin_s08_5 : LagrangeMinCert := ⟨(2 : ℚ), (1 : ℚ), (1 : ℚ), 4, (7 : ℚ) / 19⟩
def lmin_s08_6 : LagrangeMinCert := ⟨(5 : ℚ) / 2, (125 : ℚ) / 128, (63 : ℚ) / 64, 4, (9 : ℚ) / 29⟩
def lmin_s08_7 : LagrangeMinCert := ⟨(13 : ℚ) / 4, (15 : ℚ) / 16, (121 : ℚ) / 128, 4, (4 : ℚ) / 17⟩
def lmin_s08_8 : LagrangeMinCert := ⟨(4 : ℚ), (117 : ℚ) / 128, (59 : ℚ) / 64, 4, (7 : ℚ) / 37⟩
def lmin_s08_9 : LagrangeMinCert := ⟨(5 : ℚ), (57 : ℚ) / 64, (115 : ℚ) / 128, 4, (10 : ℚ) / 67⟩
def lmin_s08_10 : LagrangeMinCert := ⟨(21 : ℚ) / 4, (113 : ℚ) / 128, (57 : ℚ) / 64, 4, (16 : ℚ) / 113⟩
def lmin_s08_11 : LagrangeMinCert := ⟨(25 : ℚ) / 4, (55 : ℚ) / 64, (111 : ℚ) / 128, 4, (13 : ℚ) / 110⟩
def lmin_s08_12 : LagrangeMinCert := ⟨(13 : ℚ) / 2, (55 : ℚ) / 64, (111 : ℚ) / 128, 4, (6 : ℚ) / 53⟩
def lmin_s08_13 : LagrangeMinCert := ⟨(8 : ℚ), (107 : ℚ) / 128, (27 : ℚ) / 32, 4, (1 : ℚ) / 11⟩
def lmin_s08_14 : LagrangeMinCert := ⟨(10 : ℚ), (13 : ℚ) / 16, (105 : ℚ) / 128, 4, (7 : ℚ) / 97⟩
def lmin_s08_15 : LagrangeMinCert := ⟨(30 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (4 : ℚ) / 175⟩
def lmin_s08_16 : LagrangeMinCert := ⟨(46 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 205⟩
def lmin_s08_17 : LagrangeMinCert := ⟨(48 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (2 : ℚ) / 143⟩
def lmin_s08_18 : LagrangeMinCert := ⟨(49 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (1 : ℚ) / 73⟩
def lmin_s08_19 : LagrangeMinCert := ⟨(52 : ℚ), (83 : ℚ) / 128, (21 : ℚ) / 32, 4, (3 : ℚ) / 233⟩
def lmin_s08_20 : LagrangeMinCert := ⟨(61 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (1 : ℚ) / 92⟩
def lmin_s08_21 : LagrangeMinCert := ⟨(72 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (1 : ℚ) / 109⟩
def lmin_s08_22 : LagrangeMinCert := ⟨(77 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (1 : ℚ) / 117⟩
def lmin_s08_23 : LagrangeMinCert := ⟨(82 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (1 : ℚ) / 125⟩
def lmin_s08_24 : LagrangeMinCert := ⟨(95 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 145⟩
def lmin_s08_25 : LagrangeMinCert := ⟨(126 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 194⟩
def lmin_s08_26 : LagrangeMinCert := ⟨(130 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 201⟩
def lmin_s08_27 : LagrangeMinCert := ⟨(152 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 236⟩
def lmin_s08_28 : LagrangeMinCert := ⟨(156 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 242⟩
def lmin_s08_29 : LagrangeMinCert := ⟨(160 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 249⟩
def lmin_s08_30 : LagrangeMinCert := ⟨(179 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 279⟩
def lmin_s08_31 : LagrangeMinCert := ⟨(198 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 310⟩
def lmin_s08_32 : LagrangeMinCert := ⟨(250 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 394⟩
def lmin_s08_33 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s08_34 : LagrangeMinCert := ⟨(290 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 460⟩
def lmin_s08_35 : LagrangeMinCert := ⟨(330 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 525⟩
def lmin_s08_36 : LagrangeMinCert := ⟨(340 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 540⟩
def lmin_s08_37 : LagrangeMinCert := ⟨(350 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 556⟩
def lmin_s08_38 : LagrangeMinCert := ⟨(400 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 638⟩
def lmin_s08_39 : LagrangeMinCert := ⟨(410 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 657⟩
def lmin_s08_40 : LagrangeMinCert := ⟨(440 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 704⟩
def lmin_s08_41 : LagrangeMinCert := ⟨(470 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 755⟩
def lmin_s08_42 : LagrangeMinCert := ⟨(480 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 770⟩
def lmin_s08_43 : LagrangeMinCert := ⟨(520 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 839⟩
def lmin_s08_44 : LagrangeMinCert := ⟨(540 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 869⟩
def lmin_s08_45 : LagrangeMinCert := ⟨(550 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 885⟩
def lmin_s08_46 : LagrangeMinCert := ⟨(560 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 901⟩
def lmin_s08_47 : LagrangeMinCert := ⟨(590 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 954⟩
def lmin_s08_48 : LagrangeMinCert := ⟨(650 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1050⟩
def lmin_s08_49 : LagrangeMinCert := ⟨(680 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1103⟩
def lmin_s08_50 : LagrangeMinCert := ⟨(770 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1253⟩
def lmin_s08_51 : LagrangeMinCert := ⟨(810 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1316⟩
def lmin_s08_52 : LagrangeMinCert := ⟨(860 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1406⟩
def lmin_s08_53 : LagrangeMinCert := ⟨(900 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1467⟩
def lmin_s08_54 : LagrangeMinCert := ⟨(910 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1483⟩
def lmin_s08_55 : LagrangeMinCert := ⟨(920 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1499⟩
def lmin_s08_56 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s08_57 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s08_58 : LagrangeMinCert := ⟨(1200 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 4, (1 : ℚ) / 1967⟩
def lmin_s08_59 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s08_60 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s08_61 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s08_62 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s08_63 : LagrangeMinCert := ⟨(1700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2824⟩
def lmin_s08_64 : LagrangeMinCert := ⟨(1800 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2977⟩
def lmin_s08_65 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s08_66 : LagrangeMinCert := ⟨(2000 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3327⟩
def lmin_s08_67 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s08_68 : LagrangeMinCert := ⟨(2200 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3643⟩
def lmin_s08_69 : LagrangeMinCert := ⟨(2300 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3841⟩
def lmin_s08_70 : LagrangeMinCert := ⟨(2400 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3993⟩
def lmin_s08_71 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s08_72 : LagrangeMinCert := ⟨(2600 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4317⟩
def lmin_s08_73 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s08_74 : LagrangeMinCert := ⟨(2800 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4671⟩
def lmin_s08_75 : LagrangeMinCert := ⟨(2900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4829⟩
def lmin_s08_76 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s08_77 : LagrangeMinCert := ⟨(3100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 5162⟩
def lmin_s08_78 : LagrangeMinCert := ⟨(3200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5361⟩
def lmin_s08_79 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s08_80 : LagrangeMinCert := ⟨(3400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5675⟩
def lmin_s08_81 : LagrangeMinCert := ⟨(3500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5838⟩
def lmin_s08_82 : LagrangeMinCert := ⟨(3600 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 6007⟩
def lmin_s08_83 : LagrangeMinCert := ⟨(3700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6223⟩
def lmin_s08_84 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s08_85 : LagrangeMinCert := ⟨(3900 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6531⟩
def lmin_s08_86 : LagrangeMinCert := ⟨(4000 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6691⟩
def lmin_s08_87 : LagrangeMinCert := ⟨(4100 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6854⟩
def lmin_s08_88 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s08_89 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s08_90 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s08_91 : LagrangeMinCert := ⟨(4500 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7564⟩
def lmin_s08_92 : LagrangeMinCert := ⟨(4600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7720⟩
def lmin_s08_93 : LagrangeMinCert := ⟨(4700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7880⟩
def lmin_s08_94 : LagrangeMinCert := ⟨(4900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8209⟩
def lmin_s08_95 : LagrangeMinCert := ⟨(5100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8628⟩
def lmin_s08_96 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s08_97 : LagrangeMinCert := ⟨(5300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8931⟩
def lmin_s08_98 : LagrangeMinCert := ⟨(5400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9086⟩
def lmin_s08_99 : LagrangeMinCert := ⟨(5500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9244⟩
def lmin_s08_100 : LagrangeMinCert := ⟨(5800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9736⟩
def lmin_s08_101 : LagrangeMinCert := ⟨(6000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10183⟩
def lmin_s08_102 : LagrangeMinCert := ⟨(6100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10332⟩
def lmin_s08_103 : LagrangeMinCert := ⟨(6200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10483⟩
def lmin_s08_104 : LagrangeMinCert := ⟨(6300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10636⟩
def lmin_s08_105 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s08_106 : LagrangeMinCert := ⟨(6500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10949⟩
def lmin_s08_107 : LagrangeMinCert := ⟨(6600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11109⟩
def lmin_s08_108 : LagrangeMinCert := ⟨(6700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11272⟩
def lmin_s08_109 : LagrangeMinCert := ⟨(6800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11436⟩
def lmin_s08_110 : LagrangeMinCert := ⟨(6900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11603⟩
def lmin_s08_111 : LagrangeMinCert := ⟨(7000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11773⟩
def lmin_s08_112 : LagrangeMinCert := ⟨(7100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11945⟩
def lmin_s08_113 : LagrangeMinCert := ⟨(7300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12383⟩
def lmin_s08_114 : LagrangeMinCert := ⟨(7400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12535⟩
def lmin_s08_115 : LagrangeMinCert := ⟨(7500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12688⟩
def lmin_s08_116 : LagrangeMinCert := ⟨(7600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12843⟩
def lmin_s08_117 : LagrangeMinCert := ⟨(7900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13319⟩
def lmin_s08_118 : LagrangeMinCert := ⟨(8000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13482⟩
def lmin_s08_119 : LagrangeMinCert := ⟨(8100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13646⟩
def lmin_s08_120 : LagrangeMinCert := ⟨(8400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14153⟩
def lmin_s08_121 : LagrangeMinCert := ⟨(8600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14644⟩
def lmin_s08_122 : LagrangeMinCert := ⟨(8700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14793⟩
def lmin_s08_123 : LagrangeMinCert := ⟨(9100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15404⟩
def lmin_s08_124 : LagrangeMinCert := ⟨(9400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15878⟩
def lmin_s08_125 : LagrangeMinCert := ⟨(9500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16040⟩
def lmin_s08_126 : LagrangeMinCert := ⟨(9600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16203⟩
def lmin_s08_127 : LagrangeMinCert := ⟨(9700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16368⟩
def lmin_s08_128 : LagrangeMinCert := ⟨(9800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16534⟩
def lmin_s08_129 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s08_130 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s08_131 : LagrangeMinCert := ⟨(12000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 20273⟩
def lmin_s08_132 : LagrangeMinCert := ⟨(13000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 22104⟩
def lmin_s08_133 : LagrangeMinCert := ⟨(14000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 23690⟩
def lmin_s08_134 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s08_135 : LagrangeMinCert := ⟨(16000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 27203⟩
def lmin_s08_136 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s08_137 : LagrangeMinCert := ⟨(18000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 30483⟩
def lmin_s08_138 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s08_139 : LagrangeMinCert := ⟨(20000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 33971⟩
def lmin_s08_140 : LagrangeMinCert := ⟨(21000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 35589⟩
def lmin_s08_141 : LagrangeMinCert := ⟨(22000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 37283⟩
def lmin_s08_142 : LagrangeMinCert := ⟨(23000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 39352⟩
def lmin_s08_143 : LagrangeMinCert := ⟨(24000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 40868⟩
def lmin_s08_144 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s08_145 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s08_146 : LagrangeMinCert := ⟨(27000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 45777⟩
def lmin_s08_147 : LagrangeMinCert := ⟨(28000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 48026⟩
def lmin_s08_148 : LagrangeMinCert := ⟨(29000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 49516⟩
def lmin_s08_149 : LagrangeMinCert := ⟨(30000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 51052⟩
def lmin_s08_150 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s08_151 : LagrangeMinCert := ⟨(32000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 54269⟩
def lmin_s08_152 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s08_153 : LagrangeMinCert := ⟨(34000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 58541⟩
def lmin_s08_154 : LagrangeMinCert := ⟨(35000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 59995⟩
def lmin_s08_155 : LagrangeMinCert := ⟨(36000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 61486⟩
def lmin_s08_156 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s08_157 : LagrangeMinCert := ⟨(38000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 64579⟩
def lmin_s08_158 : LagrangeMinCert := ⟨(39000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 66183⟩
def lmin_s08_159 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s08_160 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s08_161 : LagrangeMinCert := ⟨(42000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 72467⟩
def lmin_s08_162 : LagrangeMinCert := ⟨(43000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 73900⟩
def lmin_s08_163 : LagrangeMinCert := ⟨(44000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 75361⟩
def lmin_s08_164 : LagrangeMinCert := ⟨(45000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 76852⟩
def lmin_s08_165 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s08_166 : LagrangeMinCert := ⟨(47000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 79921⟩
def lmin_s08_167 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s08_168 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s08_169 : LagrangeMinCert := ⟨(50000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 84756⟩
def lmin_s08_170 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s08_171 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s08_172 : LagrangeMinCert := ⟨(53000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 91380⟩
def lmin_s08_173 : LagrangeMinCert := ⟨(54000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 92809⟩
def lmin_s08_174 : LagrangeMinCert := ⟨(55000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 94260⟩
def lmin_s08_175 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s08_176 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s08_177 : LagrangeMinCert := ⟨(58000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 98752⟩
def lmin_s08_178 : LagrangeMinCert := ⟨(59000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 100296⟩
def lmin_s08_179 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s08_180 : LagrangeMinCert := ⟨(61000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 103457⟩
def lmin_s08_181 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s08_182 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s08_183 : LagrangeMinCert := ⟨(64000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 108386⟩
def lmin_s08_184 : LagrangeMinCert := ⟨(65000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 110081⟩
def lmin_s08_185 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s08_186 : LagrangeMinCert := ⟨(67000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 115504⟩
def lmin_s08_187 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s08_188 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s08_189 : LagrangeMinCert := ⟨(70000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 119812⟩
def lmin_s08_190 : LagrangeMinCert := ⟨(71000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 121283⟩
def lmin_s08_191 : LagrangeMinCert := ⟨(72000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 122773⟩
def lmin_s08_192 : LagrangeMinCert := ⟨(73000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 124280⟩
def lmin_s08_193 : LagrangeMinCert := ⟨(74000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 125807⟩
def lmin_s08_194 : LagrangeMinCert := ⟨(75000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 127352⟩
def lmin_s08_195 : LagrangeMinCert := ⟨(76000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 128916⟩
def lmin_s08_196 : LagrangeMinCert := ⟨(77000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 130499⟩
def lmin_s08_197 : LagrangeMinCert := ⟨(78000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 132101⟩
def lmin_s08_198 : LagrangeMinCert := ⟨(79000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 133724⟩
def lmin_s08_199 : LagrangeMinCert := ⟨(80000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 135366⟩
def lmin_s08_200 : LagrangeMinCert := ⟨(81000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 137028⟩
def lmin_s08_201 : LagrangeMinCert := ⟨(82000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 138711⟩
def lmin_s08_202 : LagrangeMinCert := ⟨(83000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 140414⟩
def lmin_s08_203 : LagrangeMinCert := ⟨(84000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 142139⟩
def lmin_s08_204 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s08_205 : LagrangeMinCert := ⟨(86000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 147978⟩
def lmin_s08_206 : LagrangeMinCert := ⟨(87000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 149394⟩
def lmin_s08_207 : LagrangeMinCert := ⟨(88000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 150824⟩
def lmin_s08_208 : LagrangeMinCert := ⟨(89000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 152268⟩
def lmin_s08_209 : LagrangeMinCert := ⟨(91000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 155198⟩
def lmin_s08_210 : LagrangeMinCert := ⟨(92000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 156683⟩
def lmin_s08_211 : LagrangeMinCert := ⟨(93000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 158183⟩
def lmin_s08_212 : LagrangeMinCert := ⟨(94000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 159698⟩
def lmin_s08_213 : LagrangeMinCert := ⟨(95000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 161227⟩
def lmin_s08_214 : LagrangeMinCert := ⟨(97000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 164328⟩
def lmin_s08_215 : LagrangeMinCert := ⟨(98000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 165901⟩
def lmin_s08_216 : LagrangeMinCert := ⟨(99000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 167490⟩
def lmin_s08_217 : LagrangeMinCert := ⟨(100000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 169093⟩
def lmin_s08_218 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s08_219 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s08_220 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s08_221 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s08_222 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s08_223 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s08_224 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s08_225 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s08_226 : LagrangeMinCert := ⟨(190000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 366434⟩
def lmin_s08_227 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s08_228 : LagrangeMinCert := ⟨(210000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 406535⟩
def lmin_s08_229 : LagrangeMinCert := ⟨(220000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 424404⟩
def lmin_s08_230 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s08_231 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s08_232 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s08_233 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s08_234 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s08_235 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s08_236 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s08_237 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s08_238 : LagrangeMinCert := ⟨(310000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 597872⟩
def lmin_s08_239 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s08_240 : LagrangeMinCert := ⟨(330000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 638763⟩
def lmin_s08_241 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s08_242 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s08_243 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s08_244 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s08_245 : LagrangeMinCert := ⟨(380000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 736316⟩
def lmin_s08_246 : LagrangeMinCert := ⟨(390000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 754266⟩
def lmin_s08_247 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s08_248 : LagrangeMinCert := ⟨(410000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 791488⟩
def lmin_s08_249 : LagrangeMinCert := ⟨(420000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 810782⟩
def lmin_s08_250 : LagrangeMinCert := ⟨(430000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 835765⟩
def lmin_s08_251 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s08_252 : LagrangeMinCert := ⟨(450000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 871070⟩
def lmin_s08_253 : LagrangeMinCert := ⟨(460000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 889277⟩
def lmin_s08_254 : LagrangeMinCert := ⟨(470000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 907865⟩
def lmin_s08_255 : LagrangeMinCert := ⟨(480000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 926842⟩
def lmin_s08_256 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s08_257 : LagrangeMinCert := ⟨(500000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 972474⟩
def lmin_s08_258 : LagrangeMinCert := ⟨(510000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 989854⟩
def lmin_s08_259 : LagrangeMinCert := ⟨(520000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1007545⟩
def lmin_s08_260 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s08_261 : LagrangeMinCert := ⟨(540000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1043880⟩
def lmin_s08_262 : LagrangeMinCert := ⟨(550000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1062536⟩
def lmin_s08_263 : LagrangeMinCert := ⟨(560000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1081525⟩
def lmin_s08_264 : LagrangeMinCert := ⟨(570000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1100853⟩
def lmin_s08_265 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s08_266 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s08_267 : LagrangeMinCert := ⟨(600000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1164159⟩
def lmin_s08_268 : LagrangeMinCert := ⟨(610000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1181895⟩
def lmin_s08_269 : LagrangeMinCert := ⟨(620000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1199901⟩
def lmin_s08_270 : LagrangeMinCert := ⟨(630000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1218181⟩
def lmin_s08_271 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s08_272 : LagrangeMinCert := ⟨(650000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1255580⟩
def lmin_s08_273 : LagrangeMinCert := ⟨(660000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1274708⟩
def lmin_s08_274 : LagrangeMinCert := ⟨(670000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1294127⟩
def lmin_s08_275 : LagrangeMinCert := ⟨(680000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1324584⟩
def lmin_s08_276 : LagrangeMinCert := ⟨(690000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1341732⟩
def lmin_s08_277 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s08_278 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s08_279 : LagrangeMinCert := ⟨(720000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1394520⟩
def lmin_s08_280 : LagrangeMinCert := ⟨(730000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1412573⟩
def lmin_s08_281 : LagrangeMinCert := ⟨(740000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1430860⟩
def lmin_s08_282 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s08_283 : LagrangeMinCert := ⟨(760000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1468147⟩
def lmin_s08_284 : LagrangeMinCert := ⟨(770000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1487153⟩
def lmin_s08_285 : LagrangeMinCert := ⟨(780000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1506405⟩
def lmin_s08_286 : LagrangeMinCert := ⟨(790000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1525906⟩
def lmin_s08_287 : LagrangeMinCert := ⟨(800000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1558572⟩
def lmin_s08_288 : LagrangeMinCert := ⟨(810000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1575661⟩
def lmin_s08_289 : LagrangeMinCert := ⟨(820000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1592938⟩
def lmin_s08_290 : LagrangeMinCert := ⟨(830000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1610404⟩
def lmin_s08_291 : LagrangeMinCert := ⟨(840000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1628061⟩
def lmin_s08_292 : LagrangeMinCert := ⟨(850000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1645912⟩
def lmin_s08_293 : LagrangeMinCert := ⟨(860000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1663958⟩
def lmin_s08_294 : LagrangeMinCert := ⟨(870000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1682203⟩
def lmin_s08_295 : LagrangeMinCert := ⟨(880000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1700647⟩
def lmin_s08_296 : LagrangeMinCert := ⟨(890000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1719294⟩
def lmin_s08_297 : LagrangeMinCert := ⟨(900000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1738144⟩
def lmin_s08_298 : LagrangeMinCert := ⟨(920000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1776468⟩
def lmin_s08_299 : LagrangeMinCert := ⟨(930000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1795946⟩
def lmin_s08_300 : LagrangeMinCert := ⟨(940000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1832534⟩
def lmin_s08_301 : LagrangeMinCert := ⟨(950000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1849493⟩
def lmin_s08_302 : LagrangeMinCert := ⟨(960000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1866608⟩
def lmin_s08_303 : LagrangeMinCert := ⟨(970000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1883883⟩
def lmin_s08_304 : LagrangeMinCert := ⟨(980000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1901316⟩
def lmin_s08_305 : LagrangeMinCert := ⟨(990000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1918912⟩
def lmin_s08_306 : LagrangeMinCert := ⟨(1000000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1936670⟩
def lmin_s08_307 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s08_308 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s08_309 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s08_310 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s08_311 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s08_312 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s08_313 : LagrangeMinCert := ⟨(1700000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3285866⟩
def lmin_s08_314 : LagrangeMinCert := ⟨(1800000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3469027⟩
def lmin_s08_315 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s08_316 : LagrangeMinCert := ⟨(2000000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3869565⟩
def lmin_s08_317 : LagrangeMinCert := ⟨(2100000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4048027⟩
def lmin_s08_318 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s08_319 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s08_320 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s08_321 : LagrangeMinCert := ⟨(2500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4817793⟩
def lmin_s08_322 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s08_323 : LagrangeMinCert := ⟨(2700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5191014⟩
def lmin_s08_324 : LagrangeMinCert := ⟨(2800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5433943⟩
def lmin_s08_325 : LagrangeMinCert := ⟨(2900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5603486⟩
def lmin_s08_326 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s08_327 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s08_328 : LagrangeMinCert := ⟨(3200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6144505⟩
def lmin_s08_329 : LagrangeMinCert := ⟨(3300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6336208⟩
def lmin_s08_330 : LagrangeMinCert := ⟨(3400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6592372⟩
def lmin_s08_331 : LagrangeMinCert := ⟨(3500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6760447⟩
def lmin_s08_332 : LagrangeMinCert := ⟨(3600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6932806⟩
def lmin_s08_333 : LagrangeMinCert := ⟨(3700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7109557⟩
def lmin_s08_334 : LagrangeMinCert := ⟨(3800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7290812⟩
def lmin_s08_335 : LagrangeMinCert := ⟨(3900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7476687⟩
def lmin_s08_336 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s08_337 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s08_338 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s08_339 : LagrangeMinCert := ⟨(4300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8288795⟩
def lmin_s08_340 : LagrangeMinCert := ⟨(4400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8460649⟩
def lmin_s08_341 : LagrangeMinCert := ⟨(4500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8636065⟩
def lmin_s08_342 : LagrangeMinCert := ⟨(4600000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8815117⟩
def lmin_s08_343 : LagrangeMinCert := ⟨(4700000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8997880⟩
def lmin_s08_344 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s08_345 : LagrangeMinCert := ⟨(4900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9374846⟩
def lmin_s08_346 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s08_347 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s08_348 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s08_349 : LagrangeMinCert := ⟨(5300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10195652⟩
def lmin_s08_350 : LagrangeMinCert := ⟨(5400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10366678⟩
def lmin_s08_351 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s08_352 : LagrangeMinCert := ⟨(5600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10717382⟩
def lmin_s08_353 : LagrangeMinCert := ⟨(5700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10897157⟩
def lmin_s08_354 : LagrangeMinCert := ⟨(5800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11079946⟩
def lmin_s08_355 : LagrangeMinCert := ⟨(5900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11265800⟩
def lmin_s08_356 : LagrangeMinCert := ⟨(6000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11454770⟩
def lmin_s08_357 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s08_358 : LagrangeMinCert := ⟨(6200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 11999328⟩
def lmin_s08_359 : LagrangeMinCert := ⟨(6300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12161286⟩
def lmin_s08_360 : LagrangeMinCert := ⟨(6400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12325428⟩
def lmin_s08_361 : LagrangeMinCert := ⟨(6500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12491786⟩
def lmin_s08_362 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s08_363 : LagrangeMinCert := ⟨(6700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12831265⟩
def lmin_s08_364 : LagrangeMinCert := ⟨(6800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13004447⟩
def lmin_s08_365 : LagrangeMinCert := ⟨(6900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13179966⟩
def lmin_s08_366 : LagrangeMinCert := ⟨(7000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13357853⟩
def lmin_s08_367 : LagrangeMinCert := ⟨(7100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13538139⟩
def lmin_s08_368 : LagrangeMinCert := ⟨(7200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13720858⟩
def lmin_s08_369 : LagrangeMinCert := ⟨(7300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13906042⟩
def lmin_s08_370 : LagrangeMinCert := ⟨(7400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14093725⟩
def lmin_s08_371 : LagrangeMinCert := ⟨(7500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14283939⟩
def lmin_s08_372 : LagrangeMinCert := ⟨(7600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14716048⟩
def lmin_s08_373 : LagrangeMinCert := ⟨(7700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14874929⟩
def lmin_s08_374 : LagrangeMinCert := ⟨(7800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15035524⟩
def lmin_s08_375 : LagrangeMinCert := ⟨(7900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15197853⟩
def lmin_s08_376 : LagrangeMinCert := ⟨(8000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15361934⟩
def lmin_s08_377 : LagrangeMinCert := ⟨(8100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15527785⟩
def lmin_s08_378 : LagrangeMinCert := ⟨(8200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15695427⟩
def lmin_s08_379 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s08_380 : LagrangeMinCert := ⟨(8400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16036157⟩
def lmin_s08_381 : LagrangeMinCert := ⟨(8500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16209285⟩
def lmin_s08_382 : LagrangeMinCert := ⟨(8600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16384282⟩
def lmin_s08_383 : LagrangeMinCert := ⟨(8700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16561167⟩
def lmin_s08_384 : LagrangeMinCert := ⟨(8800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16739961⟩
def lmin_s08_385 : LagrangeMinCert := ⟨(8900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16920684⟩
def lmin_s08_386 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s08_387 : LagrangeMinCert := ⟨(9100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17288003⟩
def lmin_s08_388 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s08_389 : LagrangeMinCert := ⟨(9300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17663291⟩
def lmin_s08_390 : LagrangeMinCert := ⟨(9400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17853978⟩
def lmin_s08_391 : LagrangeMinCert := ⟨(9500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18356430⟩
def lmin_s08_392 : LagrangeMinCert := ⟨(9600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18513963⟩
def lmin_s08_393 : LagrangeMinCert := ⟨(9700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18672848⟩
def lmin_s08_394 : LagrangeMinCert := ⟨(9800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18833096⟩
def lmin_s08_395 : LagrangeMinCert := ⟨(9900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18994720⟩
def lmin_s08_396 : LagrangeMinCert := ⟨(10000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 19157729⟩
def lmin_s08_397 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s08_398 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s08_399 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s08_400 : LagrangeMinCert := ⟨(14000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 26456926⟩
def lmin_s08_401 : LagrangeMinCert := ⟨(15000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 28305209⟩
def lmin_s08_402 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s08_403 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s08_404 : LagrangeMinCert := ⟨(18000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 33869477⟩
def lmin_s08_405 : LagrangeMinCert := ⟨(19000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 35712112⟩
def lmin_s08_406 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s08_407 : LagrangeMinCert := ⟨(21000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 39689529⟩
def lmin_s08_408 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s08_409 : LagrangeMinCert := ⟨(23000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 43101709⟩
def lmin_s08_410 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s08_411 : LagrangeMinCert := ⟨(25000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 47699722⟩
def lmin_s08_412 : LagrangeMinCert := ⟨(26000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 49242651⟩
def lmin_s08_413 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s08_414 : LagrangeMinCert := ⟨(28000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 52479804⟩
def lmin_s08_415 : LagrangeMinCert := ⟨(29000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 54177302⟩
def lmin_s08_416 : LagrangeMinCert := ⟨(30000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 55929684⟩
def lmin_s08_417 : LagrangeMinCert := ⟨(31000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 57738724⟩
def lmin_s08_418 : LagrangeMinCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 60996854⟩
def lmin_s08_419 : LagrangeMinCert := ⟨(33000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 62500840⟩
def lmin_s08_420 : LagrangeMinCert := ⟨(34000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 64041900⟩
def lmin_s08_421 : LagrangeMinCert := ⟨(35000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 65620947⟩
def lmin_s08_422 : LagrangeMinCert := ⟨(36000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 67238914⟩
def lmin_s08_423 : LagrangeMinCert := ⟨(37000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 68896761⟩
def lmin_s08_424 : LagrangeMinCert := ⟨(38000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 70595469⟩
def lmin_s08_425 : LagrangeMinCert := ⟨(39000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 72336044⟩
def lmin_s08_426 : LagrangeMinCert := ⟨(40000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 74119515⟩
def lmin_s08_427 : LagrangeMinCert := ⟨(41000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 75946939⟩
def lmin_s08_428 : LagrangeMinCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 79672826⟩
def lmin_s08_429 : LagrangeMinCert := ⟨(43000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 81157288⟩
def lmin_s08_430 : LagrangeMinCert := ⟨(44000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 82669402⟩
def lmin_s08_431 : LagrangeMinCert := ⟨(45000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 84209681⟩
def lmin_s08_432 : LagrangeMinCert := ⟨(46000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 85778650⟩
def lmin_s08_433 : LagrangeMinCert := ⟨(47000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 87376843⟩
def lmin_s08_434 : LagrangeMinCert := ⟨(48000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 89004803⟩
def lmin_s08_435 : LagrangeMinCert := ⟨(49000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 90663083⟩
def lmin_s08_436 : LagrangeMinCert := ⟨(50000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 92352248⟩
def lmin_s08_437 : LagrangeMinCert := ⟨(51000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 94072872⟩
def lmin_s08_438 : LagrangeMinCert := ⟨(52000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 95825540⟩
def lmin_s08_439 : LagrangeMinCert := ⟨(53000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 97610847⟩
def lmin_s08_440 : LagrangeMinCert := ⟨(54000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 99429401⟩
def lmin_s08_441 : LagrangeMinCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 104065238⟩
def lmin_s08_442 : LagrangeMinCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 105516480⟩
def lmin_s08_443 : LagrangeMinCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 106987956⟩
def lmin_s08_444 : LagrangeMinCert := ⟨(58000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 108479947⟩
def lmin_s08_445 : LagrangeMinCert := ⟨(59000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 109992740⟩
def lmin_s08_446 : LagrangeMinCert := ⟨(60000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 111526622⟩
def lmin_s08_447 : LagrangeMinCert := ⟨(61000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 113081889⟩
def lmin_s08_448 : LagrangeMinCert := ⟨(62000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 114658838⟩
def lmin_s08_449 : LagrangeMinCert := ⟨(63000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 116257771⟩
def lmin_s08_450 : LagrangeMinCert := ⟨(64000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 117878993⟩
def lmin_s08_451 : LagrangeMinCert := ⟨(65000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 119522816⟩
def lmin_s08_452 : LagrangeMinCert := ⟨(66000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 121189554⟩
def lmin_s08_453 : LagrangeMinCert := ⟨(67000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 122879525⟩
def lmin_s08_454 : LagrangeMinCert := ⟨(68000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 124593053⟩
def lmin_s08_455 : LagrangeMinCert := ⟨(69000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 126330467⟩
def lmin_s08_456 : LagrangeMinCert := ⟨(70000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 128092098⟩
def lmin_s08_457 : LagrangeMinCert := ⟨(71000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 129878283⟩
def lmin_s08_458 : LagrangeMinCert := ⟨(72000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 131689364⟩
def lmin_s08_459 : LagrangeMinCert := ⟨(73000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 133525688⟩
def lmin_s08_460 : LagrangeMinCert := ⟨(74000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 139031800⟩
def lmin_s08_461 : LagrangeMinCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 140467903⟩
def lmin_s08_462 : LagrangeMinCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 141918835⟩
def lmin_s08_463 : LagrangeMinCert := ⟨(77000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 143384752⟩
def lmin_s08_464 : LagrangeMinCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 144865806⟩
def lmin_s08_465 : LagrangeMinCert := ⟨(79000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 146362154⟩
def lmin_s08_466 : LagrangeMinCert := ⟨(80000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 147873954⟩
def lmin_s08_467 : LagrangeMinCert := ⟨(81000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 149401366⟩
def lmin_s08_468 : LagrangeMinCert := ⟨(82000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 150944549⟩
def lmin_s08_469 : LagrangeMinCert := ⟨(83000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 152503668⟩
def lmin_s08_470 : LagrangeMinCert := ⟨(84000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 154078886⟩
def lmin_s08_471 : LagrangeMinCert := ⟨(85000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 155670369⟩
def lmin_s08_472 : LagrangeMinCert := ⟨(86000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 157278285⟩
def lmin_s08_473 : LagrangeMinCert := ⟨(87000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 158902803⟩
def lmin_s08_474 : LagrangeMinCert := ⟨(88000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 160544095⟩
def lmin_s08_475 : LagrangeMinCert := ⟨(89000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 162202334⟩
def lmin_s08_476 : LagrangeMinCert := ⟨(90000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 163877694⟩
def lmin_s08_477 : LagrangeMinCert := ⟨(91000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 165570351⟩
def lmin_s08_478 : LagrangeMinCert := ⟨(92000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 167280485⟩
def lmin_s08_479 : LagrangeMinCert := ⟨(94000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 170753903⟩
def lmin_s08_480 : LagrangeMinCert := ⟨(95000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 172517553⟩
def lmin_s08_481 : LagrangeMinCert := ⟨(96000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 174299411⟩
def lmin_s08_482 : LagrangeMinCert := ⟨(97000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 176099665⟩
def lmin_s08_483 : LagrangeMinCert := ⟨(98000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 177918504⟩
def lmin_s08_484 : LagrangeMinCert := ⟨(99000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 185340535⟩
def lmin_s08_485 : LagrangeMinCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 186742455⟩
def lmin_s08_486 : LagrangeMinCert := ⟨(110000000 : ℚ), (1001 : ℚ) / 10000, (501 : ℚ) / 5000, 4, (1 : ℚ) / 268300490⟩
def lmin_s08_487 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s08_488 : LagrangeMinCert := ⟨(130000000 : ℚ), (49 : ℚ) / 500, (981 : ℚ) / 10000, 4, (1 : ℚ) / 317632941⟩
def lmin_s08_489 : LagrangeMinCert := ⟨(140000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 342323935⟩
def lmin_s08_490 : LagrangeMinCert := ⟨(150000000 : ℚ), (481 : ℚ) / 5000, (963 : ℚ) / 10000, 4, (1 : ℚ) / 367038338⟩
def lmin_s08_491 : LagrangeMinCert := ⟨(160000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 391752284⟩
def lmin_s08_492 : LagrangeMinCert := ⟨(170000000 : ℚ), (947 : ℚ) / 10000, (237 : ℚ) / 2500, 4, (1 : ℚ) / 416493302⟩
def lmin_s08_493 : LagrangeMinCert := ⟨(180000000 : ℚ), (47 : ℚ) / 500, (941 : ℚ) / 10000, 4, (1 : ℚ) / 441244879⟩
def lmin_s08_494 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s08_495 : LagrangeMinCert := ⟨(200000000 : ℚ), (58 : ℚ) / 625, (929 : ℚ) / 10000, 4, (1 : ℚ) / 490764903⟩
def lmin_s08_496 : LagrangeMinCert := ⟨(210000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 515550463⟩
def lmin_s08_497 : LagrangeMinCert := ⟨(220000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 540332998⟩
def lmin_s08_498 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s08_499 : LagrangeMinCert := ⟨(240000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 589938856⟩
def lmin_s08_500 : LagrangeMinCert := ⟨(250000000 : ℚ), (451 : ℚ) / 5000, (903 : ℚ) / 10000, 4, (1 : ℚ) / 614760301⟩
def lmin_s08_501 : LagrangeMinCert := ⟨(260000000 : ℚ), (449 : ℚ) / 5000, (899 : ℚ) / 10000, 4, (1 : ℚ) / 639577451⟩
def lmin_s08_502 : LagrangeMinCert := ⟨(270000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 664424751⟩
def lmin_s08_503 : LagrangeMinCert := ⟨(280000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 689259934⟩
def lmin_s08_504 : LagrangeMinCert := ⟨(290000000 : ℚ), (177 : ℚ) / 2000, (443 : ℚ) / 5000, 4, (1 : ℚ) / 714108466⟩
def lmin_s08_505 : LagrangeMinCert := ⟨(300000000 : ℚ), (441 : ℚ) / 5000, (883 : ℚ) / 10000, 4, (1 : ℚ) / 738944770⟩
def lmin_s08_506 : LagrangeMinCert := ⟨(310000000 : ℚ), (439 : ℚ) / 5000, (879 : ℚ) / 10000, 4, (1 : ℚ) / 763806217⟩
def lmin_s08_507 : LagrangeMinCert := ⟨(320000000 : ℚ), (437 : ℚ) / 5000, (7 : ℚ) / 80, 4, (1 : ℚ) / 788688211⟩
def lmin_s08_508 : LagrangeMinCert := ⟨(330000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 813543949⟩
def lmin_s08_509 : LagrangeMinCert := ⟨(340000000 : ℚ), (217 : ℚ) / 2500, (869 : ℚ) / 10000, 4, (1 : ℚ) / 838415692⟩
def lmin_s08_510 : LagrangeMinCert := ⟨(350000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 863297510⟩
def lmin_s08_511 : LagrangeMinCert := ⟨(360000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 888212519⟩
def lmin_s08_512 : LagrangeMinCert := ⟨(370000000 : ℚ), (429 : ℚ) / 5000, (859 : ℚ) / 10000, 4, (1 : ℚ) / 913107501⟩
def lmin_s08_513 : LagrangeMinCert := ⟨(380000000 : ℚ), (107 : ℚ) / 1250, (857 : ℚ) / 10000, 4, (1 : ℚ) / 937975148⟩
def lmin_s08_514 : LagrangeMinCert := ⟨(390000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 962879106⟩
def lmin_s08_515 : LagrangeMinCert := ⟨(400000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 987794007⟩
def lmin_s08_516 : LagrangeMinCert := ⟨(410000000 : ℚ), (847 : ℚ) / 10000, (53 : ℚ) / 625, 4, (1 : ℚ) / 1012725825⟩
def lmin_s08_517 : LagrangeMinCert := ⟨(420000000 : ℚ), (169 : ℚ) / 2000, (423 : ℚ) / 5000, 4, (1 : ℚ) / 1037615839⟩
def lmin_s08_518 : LagrangeMinCert := ⟨(430000000 : ℚ), (421 : ℚ) / 5000, (843 : ℚ) / 10000, 4, (1 : ℚ) / 1062558518⟩
def lmin_s08_519 : LagrangeMinCert := ⟨(440000000 : ℚ), (21 : ℚ) / 250, (841 : ℚ) / 10000, 4, (1 : ℚ) / 1087462921⟩
def lmin_s08_520 : LagrangeMinCert := ⟨(450000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 1112389146⟩
def lmin_s08_521 : LagrangeMinCert := ⟨(460000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 1137338079⟩
def lmin_s08_522 : LagrangeMinCert := ⟨(470000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 1162263489⟩
def lmin_s08_523 : LagrangeMinCert := ⟨(480000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 1187200179⟩
def lmin_s08_524 : LagrangeMinCert := ⟨(490000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 1212144872⟩
def lmin_s08_525 : LagrangeMinCert := ⟨(500000000 : ℚ), (413 : ℚ) / 5000, (827 : ℚ) / 10000, 4, (1 : ℚ) / 1237129918⟩
def lmin_s08_526 : LagrangeMinCert := ⟨(510000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 1262076763⟩
def lmin_s08_527 : LagrangeMinCert := ⟨(520000000 : ℚ), (411 : ℚ) / 5000, (823 : ℚ) / 10000, 4, (1 : ℚ) / 1287031095⟩
def lmin_s08_528 : LagrangeMinCert := ⟨(530000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 1311992628⟩
def lmin_s08_529 : LagrangeMinCert := ⟨(540000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 1336961754⟩
def lmin_s08_530 : LagrangeMinCert := ⟨(550000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 1361886993⟩
def lmin_s08_531 : LagrangeMinCert := ⟨(560000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 1386855189⟩
def lmin_s08_532 : LagrangeMinCert := ⟨(570000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 1411830278⟩
def lmin_s08_533 : LagrangeMinCert := ⟨(580000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 1436815106⟩
def lmin_s08_534 : LagrangeMinCert := ⟨(590000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 1461813141⟩
def lmin_s08_535 : LagrangeMinCert := ⟨(600000000 : ℚ), (101 : ℚ) / 1250, (809 : ℚ) / 10000, 4, (1 : ℚ) / 1486759981⟩
def lmin_s08_536 : LagrangeMinCert := ⟨(610000000 : ℚ), (403 : ℚ) / 5000, (807 : ℚ) / 10000, 4, (1 : ℚ) / 1511749750⟩
def lmin_s08_537 : LagrangeMinCert := ⟨(620000000 : ℚ), (201 : ℚ) / 2500, (161 : ℚ) / 2000, 4, (1 : ℚ) / 1536760290⟩
def lmin_s08_538 : LagrangeMinCert := ⟨(630000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 1561719141⟩
def lmin_s08_539 : LagrangeMinCert := ⟨(640000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 1586724525⟩
def lmin_s08_540 : LagrangeMinCert := ⟨(650000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 1611762739⟩
def lmin_s08_541 : LagrangeMinCert := ⟨(660000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 1636710471⟩
def lmin_s08_542 : LagrangeMinCert := ⟨(670000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 1661754383⟩
def lmin_s08_543 : LagrangeMinCert := ⟨(680000000 : ℚ), (159 : ℚ) / 2000, (199 : ℚ) / 2500, 4, (1 : ℚ) / 1686712655⟩
def lmin_s08_544 : LagrangeMinCert := ⟨(690000000 : ℚ), (793 : ℚ) / 10000, (397 : ℚ) / 5000, 4, (1 : ℚ) / 1711769777⟩
def lmin_s08_545 : LagrangeMinCert := ⟨(700000000 : ℚ), (99 : ℚ) / 1250, (793 : ℚ) / 10000, 4, (1 : ℚ) / 1736730723⟩
def lmin_s08_546 : LagrangeMinCert := ⟨(710000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 1761726847⟩
def lmin_s08_547 : LagrangeMinCert := ⟨(720000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 1786769325⟩
def lmin_s08_548 : LagrangeMinCert := ⟨(730000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 1811757159⟩
def lmin_s08_549 : LagrangeMinCert := ⟨(740000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 1836837978⟩
def lmin_s08_550 : LagrangeMinCert := ⟨(750000000 : ℚ), (157 : ℚ) / 2000, (393 : ℚ) / 5000, 4, (1 : ℚ) / 1861814619⟩
def lmin_s08_551 : LagrangeMinCert := ⟨(760000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 1886814212⟩
def lmin_s08_552 : LagrangeMinCert := ⟨(770000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 1911834193⟩
def lmin_s08_553 : LagrangeMinCert := ⟨(780000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 1936899706⟩
def lmin_s08_554 : LagrangeMinCert := ⟨(790000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 1961901420⟩
def lmin_s08_555 : LagrangeMinCert := ⟨(800000000 : ℚ), (779 : ℚ) / 10000, (39 : ℚ) / 500, 4, (1 : ℚ) / 1986918464⟩
def lmin_s08_556 : LagrangeMinCert := ⟨(810000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 2011948818⟩
def lmin_s08_557 : LagrangeMinCert := ⟨(820000000 : ℚ), (97 : ℚ) / 1250, (777 : ℚ) / 10000, 4, (1 : ℚ) / 2037036750⟩
def lmin_s08_558 : LagrangeMinCert := ⟨(830000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 2062048098⟩
def lmin_s08_559 : LagrangeMinCert := ⟨(840000000 : ℚ), (387 : ℚ) / 5000, (31 : ℚ) / 400, 4, (1 : ℚ) / 2087069644⟩
def lmin_s08_560 : LagrangeMinCert := ⟨(850000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 2112099908⟩
def lmin_s08_561 : LagrangeMinCert := ⟨(860000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 2137137524⟩
def lmin_s08_562 : LagrangeMinCert := ⟨(870000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 2162181244⟩
def lmin_s08_563 : LagrangeMinCert := ⟨(880000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 2187304638⟩
def lmin_s08_564 : LagrangeMinCert := ⟨(890000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 2212335264⟩
def lmin_s08_565 : LagrangeMinCert := ⟨(900000000 : ℚ), (767 : ℚ) / 10000, (48 : ℚ) / 625, 4, (1 : ℚ) / 2237371583⟩
def lmin_s08_566 : LagrangeMinCert := ⟨(910000000 : ℚ), (383 : ℚ) / 5000, (767 : ℚ) / 10000, 4, (1 : ℚ) / 2262412867⟩
def lmin_s08_567 : LagrangeMinCert := ⟨(920000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 2287458500⟩
def lmin_s08_568 : LagrangeMinCert := ⟨(930000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 2312507976⟩
def lmin_s08_569 : LagrangeMinCert := ⟨(940000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 2337560902⟩
def lmin_s08_570 : LagrangeMinCert := ⟨(950000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 2362616993⟩
def lmin_s08_571 : LagrangeMinCert := ⟨(960000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 2387676074⟩
def lmin_s08_572 : LagrangeMinCert := ⟨(970000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 2412738079⟩
def lmin_s08_573 : LagrangeMinCert := ⟨(980000000 : ℚ), (759 : ℚ) / 10000, (19 : ℚ) / 250, 4, (1 : ℚ) / 2437803049⟩
def lmin_s08_574 : LagrangeMinCert := ⟨(990000000 : ℚ), (379 : ℚ) / 5000, (759 : ℚ) / 10000, 4, (1 : ℚ) / 2462871132⟩
def lmin_s08_575 : LagrangeMinCert := ⟨(1000000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 2487942582⟩
def lmin_s08_576 : LagrangeMinCert := ⟨(1100000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 2738683982⟩
def lmin_s08_577 : LagrangeMinCert := ⟨(1200000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 2989554589⟩
def lmin_s08_578 : LagrangeMinCert := ⟨(1300000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 3240686651⟩
def lmin_s08_579 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s08_580 : LagrangeMinCert := ⟨(1500000000 : ℚ), (719 : ℚ) / 10000, (9 : ℚ) / 125, 4, (1 : ℚ) / 3743046009⟩
def lmin_s08_581 : LagrangeMinCert := ⟨(1600000000 : ℚ), (713 : ℚ) / 10000, (357 : ℚ) / 5000, 4, (1 : ℚ) / 3994457653⟩
def lmin_s08_582 : LagrangeMinCert := ⟨(1700000000 : ℚ), (177 : ℚ) / 2500, (709 : ℚ) / 10000, 4, (1 : ℚ) / 4245752877⟩
def lmin_s08_583 : LagrangeMinCert := ⟨(1800000000 : ℚ), (703 : ℚ) / 10000, (44 : ℚ) / 625, 4, (1 : ℚ) / 4497253320⟩
def lmin_s08_584 : LagrangeMinCert := ⟨(1900000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 4748910440⟩
def lmin_s08_585 : LagrangeMinCert := ⟨(2000000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 5000489799⟩
def lmin_s08_586 : LagrangeMinCert := ⟨(2100000000 : ℚ), (689 : ℚ) / 10000, (69 : ℚ) / 1000, 4, (1 : ℚ) / 5252443533⟩
def lmin_s08_587 : LagrangeMinCert := ⟨(2200000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 5504243356⟩
def lmin_s08_588 : LagrangeMinCert := ⟨(2300000000 : ℚ), (341 : ℚ) / 5000, (683 : ℚ) / 10000, 4, (1 : ℚ) / 5755911234⟩
def lmin_s08_589 : LagrangeMinCert := ⟨(2400000000 : ℚ), (339 : ℚ) / 5000, (679 : ℚ) / 10000, 4, (1 : ℚ) / 6007865731⟩
def lmin_s08_590 : LagrangeMinCert := ⟨(2500000000 : ℚ), (337 : ℚ) / 5000, (27 : ℚ) / 400, 4, (1 : ℚ) / 6260085807⟩
def lmin_s08_591 : LagrangeMinCert := ⟨(2600000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 6511955379⟩
def lmin_s08_592 : LagrangeMinCert := ⟨(2700000000 : ℚ), (167 : ℚ) / 2500, (669 : ℚ) / 10000, 4, (1 : ℚ) / 6763987960⟩
def lmin_s08_593 : LagrangeMinCert := ⟨(2800000000 : ℚ), (133 : ℚ) / 2000, (333 : ℚ) / 5000, 4, (1 : ℚ) / 7016116983⟩
def lmin_s08_594 : LagrangeMinCert := ⟨(2900000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 7268320930⟩
def lmin_s08_595 : LagrangeMinCert := ⟨(3000000000 : ℚ), (659 : ℚ) / 10000, (33 : ℚ) / 500, 4, (1 : ℚ) / 7520622189⟩
def lmin_s08_596 : LagrangeMinCert := ⟨(3100000000 : ℚ), (41 : ℚ) / 625, (657 : ℚ) / 10000, 4, (1 : ℚ) / 7773085698⟩
def lmin_s08_597 : LagrangeMinCert := ⟨(3200000000 : ℚ), (327 : ℚ) / 5000, (131 : ℚ) / 2000, 4, (1 : ℚ) / 8025117572⟩
def lmin_s08_598 : LagrangeMinCert := ⟨(3300000000 : ℚ), (651 : ℚ) / 10000, (163 : ℚ) / 2500, 4, (1 : ℚ) / 8277662617⟩
def lmin_s08_599 : LagrangeMinCert := ⟨(3400000000 : ℚ), (649 : ℚ) / 10000, (13 : ℚ) / 200, 4, (1 : ℚ) / 8529875516⟩
def lmin_s08_600 : LagrangeMinCert := ⟨(3500000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 8782666564⟩
def lmin_s08_601 : LagrangeMinCert := ⟨(3600000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 9034910363⟩
def lmin_s08_602 : LagrangeMinCert := ⟨(3700000000 : ℚ), (321 : ℚ) / 5000, (643 : ℚ) / 10000, 4, (1 : ℚ) / 9287313615⟩
def lmin_s08_603 : LagrangeMinCert := ⟨(3800000000 : ℚ), (8 : ℚ) / 125, (641 : ℚ) / 10000, 4, (1 : ℚ) / 9539819784⟩
def lmin_s08_604 : LagrangeMinCert := ⟨(3900000000 : ℚ), (319 : ℚ) / 5000, (639 : ℚ) / 10000, 4, (1 : ℚ) / 9792388075⟩
def lmin_s08_605 : LagrangeMinCert := ⟨(4000000000 : ℚ), (159 : ℚ) / 2500, (637 : ℚ) / 10000, 4, (1 : ℚ) / 10044993250⟩
def lmin_s08_606 : LagrangeMinCert := ⟨(4100000000 : ℚ), (317 : ℚ) / 5000, (127 : ℚ) / 2000, 4, (1 : ℚ) / 10297625393⟩
def lmin_s08_607 : LagrangeMinCert := ⟨(4200000000 : ℚ), (79 : ℚ) / 1250, (633 : ℚ) / 10000, 4, (1 : ℚ) / 10550289630⟩
def lmin_s08_608 : LagrangeMinCert := ⟨(4300000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 10803005814⟩
def lmin_s08_609 : LagrangeMinCert := ⟨(4400000000 : ℚ), (157 : ℚ) / 2500, (629 : ℚ) / 10000, 4, (1 : ℚ) / 11055808183⟩
def lmin_s08_610 : LagrangeMinCert := ⟨(4500000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 11308744993⟩
def lmin_s08_611 : LagrangeMinCert := ⟨(4600000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 11561878133⟩
def lmin_s08_612 : LagrangeMinCert := ⟨(4700000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 11814044246⟩
def lmin_s08_613 : LagrangeMinCert := ⟨(4800000000 : ℚ), (621 : ℚ) / 10000, (311 : ℚ) / 5000, 4, (1 : ℚ) / 12067090038⟩
def lmin_s08_614 : LagrangeMinCert := ⟨(4900000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 12320484276⟩
def lmin_s08_615 : LagrangeMinCert := ⟨(5000000000 : ℚ), (309 : ℚ) / 5000, (619 : ℚ) / 10000, 4, (1 : ℚ) / 12572670195⟩
def lmin_s08_616 : LagrangeMinCert := ⟨(5100000000 : ℚ), (77 : ℚ) / 1250, (617 : ℚ) / 10000, 4, (1 : ℚ) / 12826090678⟩
def lmin_s08_617 : LagrangeMinCert := ⟨(5200000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 13078463504⟩
def lmin_s08_618 : LagrangeMinCert := ⟨(5300000000 : ℚ), (613 : ℚ) / 10000, (307 : ℚ) / 5000, 4, (1 : ℚ) / 13332013945⟩
def lmin_s08_619 : LagrangeMinCert := ⟨(5400000000 : ℚ), (153 : ℚ) / 2500, (613 : ℚ) / 10000, 4, (1 : ℚ) / 13584428813⟩
def lmin_s08_620 : LagrangeMinCert := ⟨(5500000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 13837294462⟩
def lmin_s08_621 : LagrangeMinCert := ⟨(5600000000 : ℚ), (609 : ℚ) / 10000, (61 : ℚ) / 1000, 4, (1 : ℚ) / 14090635738⟩
def lmin_s08_622 : LagrangeMinCert := ⟨(5700000000 : ℚ), (38 : ℚ) / 625, (609 : ℚ) / 10000, 4, (1 : ℚ) / 14343359210⟩
def lmin_s08_623 : LagrangeMinCert := ⟨(5800000000 : ℚ), (303 : ℚ) / 5000, (607 : ℚ) / 10000, 4, (1 : ℚ) / 14597260888⟩
def lmin_s08_624 : LagrangeMinCert := ⟨(5900000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 14849806378⟩
def lmin_s08_625 : LagrangeMinCert := ⟨(6000000000 : ℚ), (151 : ℚ) / 2500, (121 : ℚ) / 2000, 4, (1 : ℚ) / 15102608095⟩
def lmin_s08_626 : LagrangeMinCert := ⟨(6100000000 : ℚ), (603 : ℚ) / 10000, (151 : ℚ) / 2500, 4, (1 : ℚ) / 15355626763⟩
def lmin_s08_627 : LagrangeMinCert := ⟨(6200000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 15609546809⟩
def lmin_s08_628 : LagrangeMinCert := ⟨(6300000000 : ℚ), (3 : ℚ) / 50, (601 : ℚ) / 10000, 4, (1 : ℚ) / 15862316001⟩
def lmin_s08_629 : LagrangeMinCert := ⟨(6400000000 : ℚ), (599 : ℚ) / 10000, (3 : ℚ) / 50, 4, (1 : ℚ) / 16115236209⟩
def lmin_s08_630 : LagrangeMinCert := ⟨(6500000000 : ℚ), (299 : ℚ) / 5000, (599 : ℚ) / 10000, 4, (1 : ℚ) / 16368280061⟩
def lmin_s08_631 : LagrangeMinCert := ⟨(6600000000 : ℚ), (597 : ℚ) / 10000, (299 : ℚ) / 5000, 4, (1 : ℚ) / 16621422729⟩
def lmin_s08_632 : LagrangeMinCert := ⟨(6700000000 : ℚ), (149 : ℚ) / 2500, (597 : ℚ) / 10000, 4, (1 : ℚ) / 16874641929⟩
def lmin_s08_633 : LagrangeMinCert := ⟨(6800000000 : ℚ), (297 : ℚ) / 5000, (119 : ℚ) / 2000, 4, (1 : ℚ) / 17128836463⟩
def lmin_s08_634 : LagrangeMinCert := ⟨(6900000000 : ℚ), (593 : ℚ) / 10000, (297 : ℚ) / 5000, 4, (1 : ℚ) / 17381878420⟩
def lmin_s08_635 : LagrangeMinCert := ⟨(7000000000 : ℚ), (37 : ℚ) / 625, (593 : ℚ) / 10000, 4, (1 : ℚ) / 17634990748⟩
def lmin_s08_636 : LagrangeMinCert := ⟨(7100000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 17888162599⟩
def lmin_s08_637 : LagrangeMinCert := ⟨(7200000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 18141385575⟩
def lmin_s08_638 : LagrangeMinCert := ⟨(7300000000 : ℚ), (589 : ℚ) / 10000, (59 : ℚ) / 1000, 4, (1 : ℚ) / 18394653703⟩
def lmin_s08_639 : LagrangeMinCert := ⟨(7400000000 : ℚ), (147 : ℚ) / 2500, (589 : ℚ) / 10000, 4, (1 : ℚ) / 18647963420⟩
def lmin_s08_640 : LagrangeMinCert := ⟨(7500000000 : ℚ), (587 : ℚ) / 10000, (147 : ℚ) / 2500, 4, (1 : ℚ) / 18901313547⟩
def lmin_s08_641 : LagrangeMinCert := ⟨(7600000000 : ℚ), (293 : ℚ) / 5000, (587 : ℚ) / 10000, 4, (1 : ℚ) / 19154705268⟩
def lmin_s08_642 : LagrangeMinCert := ⟨(7700000000 : ℚ), (117 : ℚ) / 2000, (293 : ℚ) / 5000, 4, (1 : ℚ) / 19408142098⟩
def lmin_s08_643 : LagrangeMinCert := ⟨(7800000000 : ℚ), (73 : ℚ) / 1250, (117 : ℚ) / 2000, 4, (1 : ℚ) / 19661629861⟩
def lmin_s08_644 : LagrangeMinCert := ⟨(7900000000 : ℚ), (583 : ℚ) / 10000, (73 : ℚ) / 1250, 4, (1 : ℚ) / 19915176660⟩
def lmin_s08_645 : LagrangeMinCert := ⟨(8000000000 : ℚ), (291 : ℚ) / 5000, (583 : ℚ) / 10000, 4, (1 : ℚ) / 20168792845⟩
def lmin_s08_646 : LagrangeMinCert := ⟨(8100000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 20422490985⟩
def lmin_s08_647 : LagrangeMinCert := ⟨(8200000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 20674608487⟩
def lmin_s08_648 : LagrangeMinCert := ⟨(8300000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 20928045852⟩
def lmin_s08_649 : LagrangeMinCert := ⟨(8400000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 21181555120⟩
def lmin_s08_650 : LagrangeMinCert := ⟨(8500000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 21435156581⟩
def lmin_s08_651 : LagrangeMinCert := ⟨(8600000000 : ℚ), (577 : ℚ) / 10000, (289 : ℚ) / 5000, 4, (1 : ℚ) / 21688872612⟩
def lmin_s08_652 : LagrangeMinCert := ⟨(8700000000 : ℚ), (36 : ℚ) / 625, (577 : ℚ) / 10000, 4, (1 : ℚ) / 21942727635⟩
def lmin_s08_653 : LagrangeMinCert := ⟨(8800000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 22196748086⟩
def lmin_s08_654 : LagrangeMinCert := ⟨(8900000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 22448952304⟩
def lmin_s08_655 : LagrangeMinCert := ⟨(9000000000 : ℚ), (287 : ℚ) / 5000, (23 : ℚ) / 400, 4, (1 : ℚ) / 22702531992⟩
def lmin_s08_656 : LagrangeMinCert := ⟨(9100000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 22956301940⟩
def lmin_s08_657 : LagrangeMinCert := ⟨(9200000000 : ℚ), (143 : ℚ) / 2500, (573 : ℚ) / 10000, 4, (1 : ℚ) / 23210295651⟩
def lmin_s08_658 : LagrangeMinCert := ⟨(9300000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 23464548492⟩
def lmin_s08_659 : LagrangeMinCert := ⟨(9400000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 23716695078⟩
def lmin_s08_660 : LagrangeMinCert := ⟨(9500000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 23970435933⟩
def lmin_s08_661 : LagrangeMinCert := ⟨(9600000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 24224483403⟩
def lmin_s08_662 : LagrangeMinCert := ⟨(9700000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 24478879428⟩
def lmin_s08_663 : LagrangeMinCert := ⟨(9800000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 24731087041⟩
def lmin_s08_664 : LagrangeMinCert := ⟨(9900000000 : ℚ), (567 : ℚ) / 10000, (71 : ℚ) / 1250, 4, (1 : ℚ) / 24984939507⟩
def lmin_s08_665 : LagrangeMinCert := ⟨(10000000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 25239204787⟩
def lmin_s08_666 : LagrangeMinCert := ⟨(11000000000 : ℚ), (559 : ℚ) / 10000, (7 : ℚ) / 125, 4, (1 : ℚ) / 27777128150⟩
def lmin_s08_667 : LagrangeMinCert := ⟨(12000000000 : ℚ), (553 : ℚ) / 10000, (277 : ℚ) / 5000, 4, (1 : ℚ) / 30314615115⟩
def lmin_s08_668 : LagrangeMinCert := ⟨(13000000000 : ℚ), (137 : ℚ) / 2500, (549 : ℚ) / 10000, 4, (1 : ℚ) / 32851631410⟩
def lmin_s08_669 : LagrangeMinCert := ⟨(14000000000 : ℚ), (543 : ℚ) / 10000, (34 : ℚ) / 625, 4, (1 : ℚ) / 35390835618⟩
def lmin_s08_670 : LagrangeMinCert := ⟨(15000000000 : ℚ), (269 : ℚ) / 5000, (539 : ℚ) / 10000, 4, (1 : ℚ) / 37931352379⟩
def lmin_s08_671 : LagrangeMinCert := ⟨(16000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 40471298618⟩
def lmin_s08_672 : LagrangeMinCert := ⟨(17000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 43012403291⟩
def lmin_s08_673 : LagrangeMinCert := ⟨(18000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 45554146525⟩
def lmin_s08_674 : LagrangeMinCert := ⟨(19000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 48098054384⟩
def lmin_s08_675 : LagrangeMinCert := ⟨(20000000000 : ℚ), (519 : ℚ) / 10000, (13 : ℚ) / 250, 4, (1 : ℚ) / 50638952997⟩
def lmin_s08_676 : LagrangeMinCert := ⟨(21000000000 : ℚ), (129 : ℚ) / 2500, (517 : ℚ) / 10000, 4, (1 : ℚ) / 53181618181⟩
def lmin_s08_677 : LagrangeMinCert := ⟨(22000000000 : ℚ), (513 : ℚ) / 10000, (257 : ℚ) / 5000, 4, (1 : ℚ) / 55724963402⟩
def lmin_s08_678 : LagrangeMinCert := ⟨(23000000000 : ℚ), (51 : ℚ) / 1000, (511 : ℚ) / 10000, 4, (1 : ℚ) / 58268886328⟩
def lmin_s08_679 : LagrangeMinCert := ⟨(24000000000 : ℚ), (507 : ℚ) / 10000, (127 : ℚ) / 2500, 4, (1 : ℚ) / 60814233701⟩
def lmin_s08_680 : LagrangeMinCert := ⟨(25000000000 : ℚ), (63 : ℚ) / 1250, (101 : ℚ) / 2000, 4, (1 : ℚ) / 63362759535⟩
def lmin_s08_681 : LagrangeMinCert := ⟨(26000000000 : ℚ), (251 : ℚ) / 5000, (503 : ℚ) / 10000, 4, (1 : ℚ) / 65902930159⟩
def lmin_s08_682 : LagrangeMinCert := ⟨(27000000000 : ℚ), (1 : ℚ) / 20, (501 : ℚ) / 10000, 4, (1 : ℚ) / 68446885944⟩
def lmin_s08_683 : LagrangeMinCert := ⟨(28000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 70996549907⟩
def lmin_s08_684 : LagrangeMinCert := ⟨(29000000000 : ℚ), (99 : ℚ) / 2000, (31 : ℚ) / 625, 4, (1 : ℚ) / 73540127785⟩
def lmin_s08_685 : LagrangeMinCert := ⟨(30000000000 : ℚ), (493 : ℚ) / 10000, (247 : ℚ) / 5000, 4, (1 : ℚ) / 76085090758⟩
def lmin_s08_686 : LagrangeMinCert := ⟨(31000000000 : ℚ), (491 : ℚ) / 10000, (123 : ℚ) / 2500, 4, (1 : ℚ) / 78630982057⟩
def lmin_s08_687 : LagrangeMinCert := ⟨(32000000000 : ℚ), (489 : ℚ) / 10000, (49 : ℚ) / 1000, 4, (1 : ℚ) / 81177678234⟩
def lmin_s08_688 : LagrangeMinCert := ⟨(33000000000 : ℚ), (487 : ℚ) / 10000, (61 : ℚ) / 1250, 4, (1 : ℚ) / 83725381244⟩
def lmin_s08_689 : LagrangeMinCert := ⟨(34000000000 : ℚ), (97 : ℚ) / 2000, (243 : ℚ) / 5000, 4, (1 : ℚ) / 86274609299⟩
def lmin_s08_690 : LagrangeMinCert := ⟨(35000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 88816320468⟩
def lmin_s08_691 : LagrangeMinCert := ⟨(36000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 91363888120⟩
def lmin_s08_692 : LagrangeMinCert := ⟨(37000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 93914501320⟩
def lmin_s08_693 : LagrangeMinCert := ⟨(38000000000 : ℚ), (479 : ℚ) / 10000, (6 : ℚ) / 125, 4, (1 : ℚ) / 96458375507⟩
def lmin_s08_694 : LagrangeMinCert := ⟨(39000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 99007887799⟩
def lmin_s08_695 : LagrangeMinCert := ⟨(40000000000 : ℚ), (19 : ℚ) / 400, (119 : ℚ) / 2500, 4, (1 : ℚ) / 101564144010⟩
def lmin_s08_696 : LagrangeMinCert := ⟨(41000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 104104047201⟩
def lmin_s08_697 : LagrangeMinCert := ⟨(42000000000 : ℚ), (473 : ℚ) / 10000, (237 : ℚ) / 5000, 4, (1 : ℚ) / 106650323451⟩
def lmin_s08_698 : LagrangeMinCert := ⟨(43000000000 : ℚ), (471 : ℚ) / 10000, (59 : ℚ) / 1250, 4, (1 : ℚ) / 109203146628⟩
def lmin_s08_699 : LagrangeMinCert := ⟨(44000000000 : ℚ), (47 : ℚ) / 1000, (471 : ℚ) / 10000, 4, (1 : ℚ) / 111747700477⟩
def lmin_s08_700 : LagrangeMinCert := ⟨(45000000000 : ℚ), (117 : ℚ) / 2500, (469 : ℚ) / 10000, 4, (1 : ℚ) / 114307721639⟩
def lmin_s08_701 : LagrangeMinCert := ⟨(46000000000 : ℚ), (467 : ℚ) / 10000, (117 : ℚ) / 2500, 4, (1 : ℚ) / 116849922665⟩
def lmin_s08_702 : LagrangeMinCert := ⟨(47000000000 : ℚ), (233 : ℚ) / 5000, (467 : ℚ) / 10000, 4, (1 : ℚ) / 119395190909⟩
def lmin_s08_703 : LagrangeMinCert := ⟨(48000000000 : ℚ), (93 : ℚ) / 2000, (233 : ℚ) / 5000, 4, (1 : ℚ) / 121942907324⟩
def lmin_s08_704 : LagrangeMinCert := ⟨(49000000000 : ℚ), (463 : ℚ) / 10000, (29 : ℚ) / 625, 4, (1 : ℚ) / 124505354677⟩
def lmin_s08_705 : LagrangeMinCert := ⟨(50000000000 : ℚ), (231 : ℚ) / 5000, (463 : ℚ) / 10000, 4, (1 : ℚ) / 127050001000⟩
def lmin_s08_706 : LagrangeMinCert := ⟨(51000000000 : ℚ), (461 : ℚ) / 10000, (231 : ℚ) / 5000, 4, (1 : ℚ) / 129596240144⟩
def lmin_s08_707 : LagrangeMinCert := ⟨(52000000000 : ℚ), (23 : ℚ) / 500, (461 : ℚ) / 10000, 4, (1 : ℚ) / 132143710893⟩
def lmin_s08_708 : LagrangeMinCert := ⟨(53000000000 : ℚ), (459 : ℚ) / 10000, (23 : ℚ) / 500, 4, (1 : ℚ) / 134692106944⟩
def lmin_s08_709 : LagrangeMinCert := ⟨(54000000000 : ℚ), (229 : ℚ) / 5000, (459 : ℚ) / 10000, 4, (1 : ℚ) / 137241176638⟩
def lmin_s08_710 : LagrangeMinCert := ⟨(55000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 139790722606⟩
def lmin_s08_711 : LagrangeMinCert := ⟨(56000000000 : ℚ), (57 : ℚ) / 1250, (457 : ℚ) / 10000, 4, (1 : ℚ) / 142340601301⟩
def lmin_s08_712 : LagrangeMinCert := ⟨(57000000000 : ℚ), (91 : ℚ) / 2000, (57 : ℚ) / 1250, 4, (1 : ℚ) / 144890722462⟩
def lmin_s08_713 : LagrangeMinCert := ⟨(58000000000 : ℚ), (227 : ℚ) / 5000, (91 : ℚ) / 2000, 4, (1 : ℚ) / 147441048482⟩
def lmin_s08_714 : LagrangeMinCert := ⟨(59000000000 : ℚ), (453 : ℚ) / 10000, (227 : ℚ) / 5000, 4, (1 : ℚ) / 149991593723⟩
def lmin_s08_715 : LagrangeMinCert := ⟨(60000000000 : ℚ), (113 : ℚ) / 2500, (453 : ℚ) / 10000, 4, (1 : ℚ) / 152542423756⟩
def lmin_s08_716 : LagrangeMinCert := ⟨(61000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 155093654563⟩
def lmin_s08_717 : LagrangeMinCert := ⟨(62000000000 : ℚ), (9 : ℚ) / 200, (451 : ℚ) / 10000, 4, (1 : ℚ) / 157645451681⟩
def lmin_s08_718 : LagrangeMinCert := ⟨(63000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 160198029317⟩
def lmin_s08_719 : LagrangeMinCert := ⟨(64000000000 : ℚ), (28 : ℚ) / 625, (449 : ℚ) / 10000, 4, (1 : ℚ) / 162751649427⟩
def lmin_s08_720 : LagrangeMinCert := ⟨(65000000000 : ℚ), (447 : ℚ) / 10000, (28 : ℚ) / 625, 4, (1 : ℚ) / 165306620781⟩
def lmin_s08_721 : LagrangeMinCert := ⟨(66000000000 : ℚ), (223 : ℚ) / 5000, (447 : ℚ) / 10000, 4, (1 : ℚ) / 167863297998⟩
def lmin_s08_722 : LagrangeMinCert := ⟨(67000000000 : ℚ), (223 : ℚ) / 5000, (447 : ℚ) / 10000, 4, (1 : ℚ) / 170397775107⟩
def lmin_s08_723 : LagrangeMinCert := ⟨(68000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 172949306870⟩
def lmin_s08_724 : LagrangeMinCert := ⟨(69000000000 : ℚ), (111 : ℚ) / 2500, (89 : ℚ) / 2000, 4, (1 : ℚ) / 175502780908⟩
def lmin_s08_725 : LagrangeMinCert := ⟨(70000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 178058710787⟩
def lmin_s08_726 : LagrangeMinCert := ⟨(71000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 180617651726⟩
def lmin_s08_727 : LagrangeMinCert := ⟨(72000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 183154722631⟩
def lmin_s08_728 : LagrangeMinCert := ⟨(73000000000 : ℚ), (441 : ℚ) / 10000, (221 : ℚ) / 5000, 4, (1 : ℚ) / 185706992867⟩
def lmin_s08_729 : LagrangeMinCert := ⟨(74000000000 : ℚ), (11 : ℚ) / 250, (441 : ℚ) / 10000, 4, (1 : ℚ) / 188263013869⟩
def lmin_s08_730 : LagrangeMinCert := ⟨(75000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 190823486094⟩
def lmin_s08_731 : LagrangeMinCert := ⟨(76000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 193361575036⟩
def lmin_s08_732 : LagrangeMinCert := ⟨(77000000000 : ℚ), (219 : ℚ) / 5000, (439 : ℚ) / 10000, 4, (1 : ℚ) / 195914806477⟩
def lmin_s08_733 : LagrangeMinCert := ⟨(78000000000 : ℚ), (437 : ℚ) / 10000, (219 : ℚ) / 5000, 4, (1 : ℚ) / 198473596140⟩
def lmin_s08_734 : LagrangeMinCert := ⟨(79000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 201038778618⟩
def lmin_s08_735 : LagrangeMinCert := ⟨(80000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 203569843803⟩
def lmin_s08_736 : LagrangeMinCert := ⟨(81000000000 : ℚ), (87 : ℚ) / 2000, (109 : ℚ) / 2500, 4, (1 : ℚ) / 206127976927⟩
def lmin_s08_737 : LagrangeMinCert := ⟨(82000000000 : ℚ), (217 : ℚ) / 5000, (87 : ℚ) / 2000, 4, (1 : ℚ) / 208693952774⟩
def lmin_s08_738 : LagrangeMinCert := ⟨(83000000000 : ℚ), (217 : ℚ) / 5000, (87 : ℚ) / 2000, 4, (1 : ℚ) / 211226424557⟩
def lmin_s08_739 : LagrangeMinCert := ⟨(84000000000 : ℚ), (433 : ℚ) / 10000, (217 : ℚ) / 5000, 4, (1 : ℚ) / 213785539205⟩
def lmin_s08_740 : LagrangeMinCert := ⟨(85000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 216354180599⟩
def lmin_s08_741 : LagrangeMinCert := ⟨(86000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 218884299475⟩
def lmin_s08_742 : LagrangeMinCert := ⟨(87000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 221446622128⟩
def lmin_s08_743 : LagrangeMinCert := ⟨(88000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 223988691097⟩
def lmin_s08_744 : LagrangeMinCert := ⟨(89000000000 : ℚ), (43 : ℚ) / 1000, (431 : ℚ) / 10000, 4, (1 : ℚ) / 226544630349⟩
def lmin_s08_745 : LagrangeMinCert := ⟨(90000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 229112950436⟩
def lmin_s08_746 : LagrangeMinCert := ⟨(91000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 231646922376⟩
def lmin_s08_747 : LagrangeMinCert := ⟨(92000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 234209942585⟩
def lmin_s08_748 : LagrangeMinCert := ⟨(93000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 236752356417⟩
def lmin_s08_749 : LagrangeMinCert := ⟨(94000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 239310326757⟩
def lmin_s08_750 : LagrangeMinCert := ⟨(96000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 244413215667⟩
def lmin_s08_751 : LagrangeMinCert := ⟨(97000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 246983503679⟩
def lmin_s08_752 : LagrangeMinCert := ⟨(98000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 249517861451⟩
def lmin_s08_753 : LagrangeMinCert := ⟨(99000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 252085238404⟩
def lmin_s08_754 : LagrangeMinCert := ⟨(100000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 254623655002⟩
def lmin_s08_755 : LagrangeMinCert := ⟨(110000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 280158087159⟩
def lmin_s08_756 : LagrangeMinCert := ⟨(120000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 305707203626⟩
def lmin_s08_757 : LagrangeMinCert := ⟨(130000000000 : ℚ), (41 : ℚ) / 1000, (411 : ℚ) / 10000, 4, (1 : ℚ) / 331243793960⟩
def lmin_s08_758 : LagrangeMinCert := ⟨(140000000000 : ℚ), (203 : ℚ) / 5000, (407 : ℚ) / 10000, 4, (1 : ℚ) / 356799708315⟩
def lmin_s08_759 : LagrangeMinCert := ⟨(150000000000 : ℚ), (403 : ℚ) / 10000, (101 : ℚ) / 2500, 4, (1 : ℚ) / 382332345033⟩
def lmin_s08_760 : LagrangeMinCert := ⟨(160000000000 : ℚ), (399 : ℚ) / 10000, (1 : ℚ) / 25, 4, (1 : ℚ) / 407923658904⟩
def lmin_s08_761 : LagrangeMinCert := ⟨(170000000000 : ℚ), (99 : ℚ) / 2500, (397 : ℚ) / 10000, 4, (1 : ℚ) / 433475607170⟩
def lmin_s08_762 : LagrangeMinCert := ⟨(180000000000 : ℚ), (393 : ℚ) / 10000, (197 : ℚ) / 5000, 4, (1 : ℚ) / 459056133751⟩
def lmin_s08_763 : LagrangeMinCert := ⟨(190000000000 : ℚ), (391 : ℚ) / 10000, (49 : ℚ) / 1250, 4, (1 : ℚ) / 484550505968⟩
def lmin_s08_764 : LagrangeMinCert := ⟨(200000000000 : ℚ), (97 : ℚ) / 2500, (389 : ℚ) / 10000, 4, (1 : ℚ) / 510151939248⟩
def lmin_s08_765 : LagrangeMinCert := ⟨(210000000000 : ℚ), (193 : ℚ) / 5000, (387 : ℚ) / 10000, 4, (1 : ℚ) / 535675167952⟩
def lmin_s08_766 : LagrangeMinCert := ⟨(220000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 561228066600⟩
def lmin_s08_767 : LagrangeMinCert := ⟨(230000000000 : ℚ), (191 : ℚ) / 5000, (383 : ℚ) / 10000, 4, (1 : ℚ) / 586792572747⟩
def lmin_s08_768 : LagrangeMinCert := ⟨(240000000000 : ℚ), (379 : ℚ) / 10000, (19 : ℚ) / 500, 4, (1 : ℚ) / 612451694474⟩
def lmin_s08_769 : LagrangeMinCert := ⟨(250000000000 : ℚ), (189 : ℚ) / 5000, (379 : ℚ) / 10000, 4, (1 : ℚ) / 637921654037⟩
def lmin_s08_770 : LagrangeMinCert := ⟨(260000000000 : ℚ), (47 : ℚ) / 1250, (377 : ℚ) / 10000, 4, (1 : ℚ) / 663487048355⟩
def lmin_s08_771 : LagrangeMinCert := ⟨(270000000000 : ℚ), (187 : ℚ) / 5000, (3 : ℚ) / 80, 4, (1 : ℚ) / 689065192150⟩
def lmin_s08_772 : LagrangeMinCert := ⟨(280000000000 : ℚ), (93 : ℚ) / 2500, (373 : ℚ) / 10000, 4, (1 : ℚ) / 714673508787⟩
def lmin_s08_773 : LagrangeMinCert := ⟨(290000000000 : ℚ), (371 : ℚ) / 10000, (93 : ℚ) / 2500, 4, (1 : ℚ) / 740192519376⟩
def lmin_s08_774 : LagrangeMinCert := ⟨(300000000000 : ℚ), (369 : ℚ) / 10000, (37 : ℚ) / 1000, 4, (1 : ℚ) / 765782429287⟩
def lmin_s08_775 : LagrangeMinCert := ⟨(310000000000 : ℚ), (367 : ℚ) / 10000, (23 : ℚ) / 625, 4, (1 : ℚ) / 791457982797⟩
def lmin_s08_776 : LagrangeMinCert := ⟨(320000000000 : ℚ), (183 : ℚ) / 5000, (367 : ℚ) / 10000, 4, (1 : ℚ) / 816928497445⟩
def lmin_s08_777 : LagrangeMinCert := ⟨(330000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 842476016838⟩
def lmin_s08_778 : LagrangeMinCert := ⟨(340000000000 : ℚ), (363 : ℚ) / 10000, (91 : ℚ) / 2500, 4, (1 : ℚ) / 868118061762⟩
def lmin_s08_779 : LagrangeMinCert := ⟨(350000000000 : ℚ), (181 : ℚ) / 5000, (363 : ℚ) / 10000, 4, (1 : ℚ) / 893635718928⟩
def lmin_s08_780 : LagrangeMinCert := ⟨(360000000000 : ℚ), (361 : ℚ) / 10000, (181 : ℚ) / 5000, 4, (1 : ℚ) / 919195201814⟩
def lmin_s08_781 : LagrangeMinCert := ⟨(370000000000 : ℚ), (359 : ℚ) / 10000, (9 : ℚ) / 250, 4, (1 : ℚ) / 944894970024⟩
def lmin_s08_782 : LagrangeMinCert := ⟨(380000000000 : ℚ), (179 : ℚ) / 5000, (359 : ℚ) / 10000, 4, (1 : ℚ) / 970412305028⟩
def lmin_s08_783 : LagrangeMinCert := ⟨(400000000000 : ℚ), (89 : ℚ) / 2500, (357 : ℚ) / 10000, 4, (1 : ℚ) / 1021508607817⟩
def lmin_s08_784 : LagrangeMinCert := ⟨(430000000000 : ℚ), (353 : ℚ) / 10000, (177 : ℚ) / 5000, 4, (1 : ℚ) / 1098224330624⟩
def lmin_s08_785 : LagrangeMinCert := ⟨(440000000000 : ℚ), (22 : ℚ) / 625, (353 : ℚ) / 10000, 4, (1 : ℚ) / 1123801472489⟩
def lmin_s08_786 : LagrangeMinCert := ⟨(450000000000 : ℚ), (351 : ℚ) / 10000, (22 : ℚ) / 625, 4, (1 : ℚ) / 1149378899276⟩
def lmin_s08_787 : LagrangeMinCert := ⟨(460000000000 : ℚ), (7 : ℚ) / 200, (351 : ℚ) / 10000, 4, (1 : ℚ) / 1174956922050⟩
def lmin_s08_788 : LagrangeMinCert := ⟨(470000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 1200536962903⟩
def lmin_s08_789 : LagrangeMinCert := ⟨(480000000000 : ℚ), (87 : ℚ) / 2500, (349 : ℚ) / 10000, 4, (1 : ℚ) / 1226121531467⟩
def lmin_s08_790 : LagrangeMinCert := ⟨(500000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 1277319576968⟩
def lmin_s08_791 : LagrangeMinCert := ⟨(510000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 1302943280736⟩
def lmin_s08_792 : LagrangeMinCert := ⟨(520000000000 : ℚ), (43 : ℚ) / 1250, (69 : ℚ) / 2000, 4, (1 : ℚ) / 1328591911523⟩
def lmin_s08_793 : LagrangeMinCert := ⟨(530000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 1354273024051⟩
def lmin_s08_794 : LagrangeMinCert := ⟨(550000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 1405193021651⟩
def lmin_s08_795 : LagrangeMinCert := ⟨(560000000000 : ℚ), (341 : ℚ) / 10000, (171 : ℚ) / 5000, 4, (1 : ℚ) / 1430838943794⟩
def lmin_s08_796 : LagrangeMinCert := ⟨(580000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 1481907951402⟩
def lmin_s08_797 : LagrangeMinCert := ⟨(590000000000 : ℚ), (339 : ℚ) / 10000, (17 : ℚ) / 500, 4, (1 : ℚ) / 1507515014735⟩
def lmin_s08_798 : LagrangeMinCert := ⟨(600000000000 : ℚ), (169 : ℚ) / 5000, (339 : ℚ) / 10000, 4, (1 : ℚ) / 1533191511686⟩
def lmin_s08_799 : LagrangeMinCert := ⟨(630000000000 : ℚ), (21 : ℚ) / 625, (337 : ℚ) / 10000, 4, (1 : ℚ) / 1609910461389⟩
def lmin_s08_800 : LagrangeMinCert := ⟨(640000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 1635689024651⟩
def lmin_s08_801 : LagrangeMinCert := ⟨(650000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 1660983886190⟩
def lmin_s08_802 : LagrangeMinCert := ⟨(670000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1712509651441⟩
def lmin_s08_803 : LagrangeMinCert := ⟨(680000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1737749623154⟩
def lmin_s08_804 : LagrangeMinCert := ⟨(690000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 1763508973353⟩
def lmin_s08_805 : LagrangeMinCert := ⟨(700000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 1788880691788⟩
def lmin_s08_806 : LagrangeMinCert := ⟨(710000000000 : ℚ), (331 : ℚ) / 10000, (83 : ℚ) / 2500, 4, (1 : ℚ) / 1814569285246⟩
def lmin_s08_807 : LagrangeMinCert := ⟨(720000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 1840447455593⟩
def lmin_s08_808 : LagrangeMinCert := ⟨(740000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1891503985171⟩
def lmin_s08_809 : LagrangeMinCert := ⟨(750000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1916805804763⟩
def lmin_s08_810 : LagrangeMinCert := ⟨(780000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 1993719043837⟩
def lmin_s08_811 : LagrangeMinCert := ⟨(810000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 2070278032334⟩
def lmin_s08_812 : LagrangeMinCert := ⟨(820000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 2096023804361⟩
def lmin_s08_813 : LagrangeMinCert := ⟨(830000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 2121441675154⟩
def lmin_s08_814 : LagrangeMinCert := ⟨(840000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 2147203320201⟩
def lmin_s08_815 : LagrangeMinCert := ⟨(880000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 2249628276391⟩
def lmin_s08_816 : LagrangeMinCert := ⟨(890000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 2274954704603⟩
def lmin_s08_817 : LagrangeMinCert := ⟨(920000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2352188310746⟩
def lmin_s08_818 : LagrangeMinCert := ⟨(940000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2402841140942⟩
def lmin_s08_819 : LagrangeMinCert := ⟨(960000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 2454017020149⟩
def lmin_s08_820 : LagrangeMinCert := ⟨(970000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2479980957088⟩
def lmin_s08_821 : LagrangeMinCert := ⟨(980000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2505240151730⟩
def lmin_s08_822 : LagrangeMinCert := ⟨(990000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2530756495926⟩
def lmin_s08_823 : LagrangeMinCert := ⟨(1000000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 2556529776710⟩
def lmin_s08_824 : LagrangeMinCert := ⟨(1100000000000 : ℚ), (313 : ℚ) / 10000, (157 : ℚ) / 5000, 4, (1 : ℚ) / 2812611921649⟩
def lmin_s08_825 : LagrangeMinCert := ⟨(1200000000000 : ℚ), (31 : ℚ) / 1000, (311 : ℚ) / 10000, 4, (1 : ℚ) / 3068046887602⟩
def lmin_s08_826 : LagrangeMinCert := ⟨(1300000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 3323797260735⟩
def lmin_s08_827 : LagrangeMinCert := ⟨(1400000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 3579702365804⟩
def lmin_s08_828 : LagrangeMinCert := ⟨(1500000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 3836049565714⟩
def lmin_s08_829 : LagrangeMinCert := ⟨(1600000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 4091233693415⟩
def lmin_s08_830 : LagrangeMinCert := ⟨(1700000000000 : ℚ), (297 : ℚ) / 10000, (149 : ℚ) / 5000, 4, (1 : ℚ) / 4346870503496⟩
def lmin_s08_831 : LagrangeMinCert := ⟨(1800000000000 : ℚ), (59 : ℚ) / 2000, (37 : ℚ) / 1250, 4, (1 : ℚ) / 4602640912277⟩
def lmin_s08_832 : LagrangeMinCert := ⟨(1900000000000 : ℚ), (293 : ℚ) / 10000, (147 : ℚ) / 5000, 4, (1 : ℚ) / 4858388788192⟩
def lmin_s08_833 : LagrangeMinCert := ⟨(2000000000000 : ℚ), (291 : ℚ) / 10000, (73 : ℚ) / 2500, 4, (1 : ℚ) / 5114116071507⟩
def lmin_s08_834 : LagrangeMinCert := ⟨(2100000000000 : ℚ), (289 : ℚ) / 10000, (29 : ℚ) / 1000, 4, (1 : ℚ) / 5369975834848⟩
def lmin_s08_835 : LagrangeMinCert := ⟨(2300000000000 : ℚ), (143 : ℚ) / 5000, (287 : ℚ) / 10000, 4, (1 : ℚ) / 5881274944237⟩
def lmin_s08_836 : LagrangeMinCert := ⟨(2400000000000 : ℚ), (71 : ℚ) / 2500, (57 : ℚ) / 2000, 4, (1 : ℚ) / 6137451840847⟩
def lmin_s08_837 : LagrangeMinCert := ⟨(2500000000000 : ℚ), (283 : ℚ) / 10000, (71 : ℚ) / 2500, 4, (1 : ℚ) / 6392663894915⟩
def lmin_s08_838 : LagrangeMinCert := ⟨(2600000000000 : ℚ), (281 : ℚ) / 10000, (141 : ℚ) / 5000, 4, (1 : ℚ) / 6649307233445⟩
def lmin_s08_839 : LagrangeMinCert := ⟨(2700000000000 : ℚ), (7 : ℚ) / 250, (281 : ℚ) / 10000, 4, (1 : ℚ) / 6904221210827⟩
def lmin_s08_840 : LagrangeMinCert := ⟨(2800000000000 : ℚ), (279 : ℚ) / 10000, (7 : ℚ) / 250, 4, (1 : ℚ) / 7159677688762⟩
def lmin_s08_841 : LagrangeMinCert := ⟨(2900000000000 : ℚ), (277 : ℚ) / 10000, (139 : ℚ) / 5000, 4, (1 : ℚ) / 7417123435115⟩
def lmin_s08_842 : LagrangeMinCert := ⟨(3000000000000 : ℚ), (69 : ℚ) / 2500, (277 : ℚ) / 10000, 4, (1 : ℚ) / 7672072554917⟩
def lmin_s08_843 : LagrangeMinCert := ⟨(3100000000000 : ℚ), (11 : ℚ) / 400, (69 : ℚ) / 2500, 4, (1 : ℚ) / 7927283855254⟩
def lmin_s08_844 : LagrangeMinCert := ⟨(3200000000000 : ℚ), (137 : ℚ) / 5000, (11 : ℚ) / 400, 4, (1 : ℚ) / 8182669094254⟩
def lmin_s08_845 : LagrangeMinCert := ⟨(3300000000000 : ℚ), (273 : ℚ) / 10000, (137 : ℚ) / 5000, 4, (1 : ℚ) / 8438165548431⟩
def lmin_s08_846 : LagrangeMinCert := ⟨(3400000000000 : ℚ), (17 : ℚ) / 625, (273 : ℚ) / 10000, 4, (1 : ℚ) / 8693735694266⟩
def lmin_s08_847 : LagrangeMinCert := ⟨(3500000000000 : ℚ), (271 : ℚ) / 10000, (17 : ℚ) / 625, 4, (1 : ℚ) / 8949366774640⟩
def lmin_s08_848 : LagrangeMinCert := ⟨(3600000000000 : ℚ), (27 : ℚ) / 1000, (271 : ℚ) / 10000, 4, (1 : ℚ) / 9205070269275⟩
def lmin_s08_849 : LagrangeMinCert := ⟨(3800000000000 : ℚ), (67 : ℚ) / 2500, (269 : ℚ) / 10000, 4, (1 : ℚ) / 9716857900748⟩
def lmin_s08_850 : LagrangeMinCert := ⟨(3900000000000 : ℚ), (267 : ℚ) / 10000, (67 : ℚ) / 2500, 4, (1 : ℚ) / 9973080431071⟩
def lmin_s08_851 : LagrangeMinCert := ⟨(4000000000000 : ℚ), (133 : ℚ) / 5000, (267 : ℚ) / 10000, 4, (1 : ℚ) / 10229650710814⟩
def lmin_s08_852 : LagrangeMinCert := ⟨(4300000000000 : ℚ), (33 : ℚ) / 1250, (53 : ℚ) / 2000, 4, (1 : ℚ) / 10994175196669⟩
def lmin_s08_853 : LagrangeMinCert := ⟨(4500000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 11508453092232⟩
def lmin_s08_854 : LagrangeMinCert := ⟨(4600000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 11760133537055⟩
def lmin_s08_855 : LagrangeMinCert := ⟨(4700000000000 : ℚ), (261 : ℚ) / 10000, (131 : ℚ) / 5000, 4, (1 : ℚ) / 12016566120176⟩
def lmin_s08_856 : LagrangeMinCert := ⟨(4800000000000 : ℚ), (13 : ℚ) / 500, (261 : ℚ) / 10000, 4, (1 : ℚ) / 12274158678961⟩
def lmin_s08_857 : LagrangeMinCert := ⟨(5000000000000 : ℚ), (259 : ℚ) / 10000, (13 : ℚ) / 500, 4, (1 : ℚ) / 12782967003622⟩
def lmin_s08_858 : LagrangeMinCert := ⟨(5100000000000 : ℚ), (129 : ℚ) / 5000, (259 : ℚ) / 10000, 4, (1 : ℚ) / 13041031972578⟩
def lmin_s08_859 : LagrangeMinCert := ⟨(5400000000000 : ℚ), (257 : ℚ) / 10000, (129 : ℚ) / 5000, 4, (1 : ℚ) / 13803791175670⟩
def lmin_s08_860 : LagrangeMinCert := ⟨(5600000000000 : ℚ), (51 : ℚ) / 2000, (16 : ℚ) / 625, 4, (1 : ℚ) / 14318463705904⟩
def lmin_s08_861 : LagrangeMinCert := ⟨(5700000000000 : ℚ), (51 : ℚ) / 2000, (16 : ℚ) / 625, 4, (1 : ℚ) / 14570243496880⟩
def lmin_s08_862 : LagrangeMinCert := ⟨(5800000000000 : ℚ), (127 : ℚ) / 5000, (51 : ℚ) / 2000, 4, (1 : ℚ) / 14828234165537⟩
def lmin_s08_863 : LagrangeMinCert := ⟨(6000000000000 : ℚ), (253 : ℚ) / 10000, (127 : ℚ) / 5000, 4, (1 : ℚ) / 15338436350834⟩
def lmin_s08_864 : LagrangeMinCert := ⟨(6200000000000 : ℚ), (63 : ℚ) / 2500, (253 : ℚ) / 10000, 4, (1 : ℚ) / 15848954694215⟩
def lmin_s08_865 : LagrangeMinCert := ⟨(6300000000000 : ℚ), (63 : ℚ) / 2500, (253 : ℚ) / 10000, 4, (1 : ℚ) / 16102346084631⟩
def lmin_s08_866 : LagrangeMinCert := ⟨(6400000000000 : ℚ), (251 : ℚ) / 10000, (63 : ℚ) / 2500, 4, (1 : ℚ) / 16359736127791⟩
def lmin_s08_867 : LagrangeMinCert := ⟨(6500000000000 : ℚ), (251 : ℚ) / 10000, (63 : ℚ) / 2500, 4, (1 : ℚ) / 16613066690952⟩
def lmin_s08_868 : LagrangeMinCert := ⟨(6600000000000 : ℚ), (1 : ℚ) / 40, (251 : ℚ) / 10000, 4, (1 : ℚ) / 16870788788889⟩
def lmin_s08_869 : LagrangeMinCert := ⟨(6800000000000 : ℚ), (249 : ℚ) / 10000, (1 : ℚ) / 40, 4, (1 : ℚ) / 17382180478135⟩
def lmin_s08_870 : LagrangeMinCert := ⟨(6900000000000 : ℚ), (249 : ℚ) / 10000, (1 : ℚ) / 40, 4, (1 : ℚ) / 17634586235993⟩
def lmin_s08_871 : LagrangeMinCert := ⟨(7000000000000 : ℚ), (31 : ℚ) / 1250, (249 : ℚ) / 10000, 4, (1 : ℚ) / 17894036925781⟩
def lmin_s08_872 : LagrangeMinCert := ⟨(7700000000000 : ℚ), (49 : ℚ) / 2000, (123 : ℚ) / 5000, 4, (1 : ℚ) / 19682277411932⟩
def lmin_s08_873 : LagrangeMinCert := ⟨(7800000000000 : ℚ), (49 : ℚ) / 2000, (123 : ℚ) / 5000, 4, (1 : ℚ) / 19933231754947⟩
def lmin_s08_874 : LagrangeMinCert := ⟨(7900000000000 : ℚ), (49 : ℚ) / 2000, (123 : ℚ) / 5000, 4, (1 : ℚ) / 20187384340396⟩
def lmin_s08_875 : LagrangeMinCert := ⟨(8000000000000 : ℚ), (61 : ℚ) / 2500, (49 : ℚ) / 2000, 4, (1 : ℚ) / 20445906066806⟩
def lmin_s08_876 : LagrangeMinCert := ⟨(8100000000000 : ℚ), (61 : ℚ) / 2500, (49 : ℚ) / 2000, 4, (1 : ℚ) / 20698177759414⟩
def lmin_s08_877 : LagrangeMinCert := ⟨(8400000000000 : ℚ), (243 : ℚ) / 10000, (61 : ℚ) / 2500, 4, (1 : ℚ) / 21463607901343⟩
def lmin_s08_878 : LagrangeMinCert := ⟨(8500000000000 : ℚ), (121 : ℚ) / 5000, (243 : ℚ) / 10000, 4, (1 : ℚ) / 21724492105620⟩
def lmin_s08_879 : LagrangeMinCert := ⟨(8600000000000 : ℚ), (121 : ℚ) / 5000, (243 : ℚ) / 10000, 4, (1 : ℚ) / 21975410459739⟩
def lmin_s08_880 : LagrangeMinCert := ⟨(8700000000000 : ℚ), (121 : ℚ) / 5000, (243 : ℚ) / 10000, 4, (1 : ℚ) / 22229225577840⟩
def lmin_s08_881 : LagrangeMinCert := ⟨(8900000000000 : ℚ), (241 : ℚ) / 10000, (121 : ℚ) / 5000, 4, (1 : ℚ) / 22740771112565⟩
def lmin_s08_882 : LagrangeMinCert := ⟨(9300000000000 : ℚ), (3 : ℚ) / 125, (241 : ℚ) / 10000, 4, (1 : ℚ) / 23760389412587⟩
def lmin_s08_883 : LagrangeMinCert := ⟨(9500000000000 : ℚ), (239 : ℚ) / 10000, (3 : ℚ) / 125, 4, (1 : ℚ) / 24272234331287⟩
def lmin_s08_884 : LagrangeMinCert := ⟨(9600000000000 : ℚ), (239 : ℚ) / 10000, (3 : ℚ) / 125, 4, (1 : ℚ) / 24525888061785⟩
def lmin_s08_885 : LagrangeMinCert := ⟨(9700000000000 : ℚ), (119 : ℚ) / 5000, (239 : ℚ) / 10000, 4, (1 : ℚ) / 24787980692042⟩
def lmin_s08_886 : LagrangeMinCert := ⟨(10000000000000 : ℚ), (237 : ℚ) / 10000, (119 : ℚ) / 5000, 4, (1 : ℚ) / 25555604860997⟩
def lmin_s08_887 : LagrangeMinCert := ⟨(11000000000000 : ℚ), (47 : ℚ) / 2000, (59 : ℚ) / 2500, 4, (1 : ℚ) / 28097565541267⟩
def lmin_s08_888 : LagrangeMinCert := ⟨(12000000000000 : ℚ), (29 : ℚ) / 1250, (233 : ℚ) / 10000, 4, (1 : ℚ) / 30651316767944⟩
def lmin_s08_889 : LagrangeMinCert := ⟨(13000000000000 : ℚ), (23 : ℚ) / 1000, (231 : ℚ) / 10000, 4, (1 : ℚ) / 33198379238290⟩
def lmin_s08_890 : LagrangeMinCert := ⟨(14000000000000 : ℚ), (57 : ℚ) / 2500, (229 : ℚ) / 10000, 4, (1 : ℚ) / 35747792651251⟩
def lmin_s08_891 : LagrangeMinCert := ⟨(15000000000000 : ℚ), (113 : ℚ) / 5000, (227 : ℚ) / 10000, 4, (1 : ℚ) / 38296915547658⟩
def lmin_s08_892 : LagrangeMinCert := ⟨(16000000000000 : ℚ), (14 : ℚ) / 625, (9 : ℚ) / 400, 4, (1 : ℚ) / 40846487404757⟩
def lmin_s08_893 : LagrangeMinCert := ⟨(17000000000000 : ℚ), (111 : ℚ) / 5000, (223 : ℚ) / 10000, 4, (1 : ℚ) / 43400425330247⟩
def lmin_s08_894 : LagrangeMinCert := ⟨(18000000000000 : ℚ), (221 : ℚ) / 10000, (111 : ℚ) / 5000, 4, (1 : ℚ) / 45942148118974⟩
def lmin_s08_895 : LagrangeMinCert := ⟨(19000000000000 : ℚ), (219 : ℚ) / 10000, (11 : ℚ) / 500, 4, (1 : ℚ) / 48494471047553⟩
def lmin_s08_896 : LagrangeMinCert := ⟨(20000000000000 : ℚ), (109 : ℚ) / 5000, (219 : ℚ) / 10000, 4, (1 : ℚ) / 51036476844181⟩
def lmin_s08_897 : LagrangeMinCert := ⟨(21000000000000 : ℚ), (27 : ℚ) / 1250, (217 : ℚ) / 10000, 4, (1 : ℚ) / 53599160308980⟩
def lmin_s08_898 : LagrangeMinCert := ⟨(22000000000000 : ℚ), (43 : ℚ) / 2000, (27 : ℚ) / 1250, 4, (1 : ℚ) / 56135933405814⟩
def lmin_s08_899 : LagrangeMinCert := ⟨(23000000000000 : ℚ), (107 : ℚ) / 5000, (43 : ℚ) / 2000, 4, (1 : ℚ) / 58677523934583⟩
def lmin_s08_900 : LagrangeMinCert := ⟨(24000000000000 : ℚ), (213 : ℚ) / 10000, (107 : ℚ) / 5000, 4, (1 : ℚ) / 61221772196844⟩
def lmin_s08_901 : LagrangeMinCert := ⟨(25000000000000 : ℚ), (53 : ℚ) / 2500, (213 : ℚ) / 10000, 4, (1 : ℚ) / 63767079580851⟩
def lmin_s08_902 : LagrangeMinCert := ⟨(26000000000000 : ℚ), (211 : ℚ) / 10000, (53 : ℚ) / 2500, 4, (1 : ℚ) / 66312403838461⟩
def lmin_s08_903 : LagrangeMinCert := ⟨(28000000000000 : ℚ), (209 : ℚ) / 10000, (21 : ℚ) / 1000, 4, (1 : ℚ) / 71401653499104⟩
def lmin_s08_904 : LagrangeMinCert := ⟨(29000000000000 : ℚ), (13 : ℚ) / 625, (209 : ℚ) / 10000, 4, (1 : ℚ) / 73946169488804⟩
def lmin_s08_905 : LagrangeMinCert := ⟨(31000000000000 : ℚ), (103 : ℚ) / 5000, (207 : ℚ) / 10000, 4, (1 : ℚ) / 79040213171526⟩
def lmin_s08_906 : LagrangeMinCert := ⟨(32000000000000 : ℚ), (41 : ℚ) / 2000, (103 : ℚ) / 5000, 4, (1 : ℚ) / 81593247237090⟩
def lmin_s08_907 : LagrangeMinCert := ⟨(33000000000000 : ℚ), (51 : ℚ) / 2500, (41 : ℚ) / 2000, 4, (1 : ℚ) / 84153362475755⟩
def lmin_s08_908 : LagrangeMinCert := ⟨(34000000000000 : ℚ), (51 : ℚ) / 2500, (41 : ℚ) / 2000, 4, (1 : ℚ) / 86663446455142⟩
def lmin_s08_909 : LagrangeMinCert := ⟨(36000000000000 : ℚ), (101 : ℚ) / 5000, (203 : ℚ) / 10000, 4, (1 : ℚ) / 91766175367682⟩
def lmin_s08_910 : LagrangeMinCert := ⟨(37000000000000 : ℚ), (201 : ℚ) / 10000, (101 : ℚ) / 5000, 4, (1 : ℚ) / 94338057669668⟩
def lmin_s08_911 : LagrangeMinCert := ⟨(38000000000000 : ℚ), (201 : ℚ) / 10000, (101 : ℚ) / 5000, 4, (1 : ℚ) / 96834058079069⟩
def lmin_s08_912 : LagrangeMinCert := ⟨(39000000000000 : ℚ), (1 : ℚ) / 50, (201 : ℚ) / 10000, 4, (1 : ℚ) / 99392306980152⟩
def lmin_s08_913 : LagrangeMinCert := ⟨(40000000000000 : ℚ), (199 : ℚ) / 10000, (1 : ℚ) / 50, 4, (1 : ℚ) / 101973010389479⟩
def lmin_s08_914 : LagrangeMinCert := ⟨(41000000000000 : ℚ), (199 : ℚ) / 10000, (1 : ℚ) / 50, 4, (1 : ℚ) / 104461569986796⟩
def lmin_s08_915 : LagrangeMinCert := ⟨(42000000000000 : ℚ), (99 : ℚ) / 5000, (199 : ℚ) / 10000, 4, (1 : ℚ) / 107031669467852⟩
def lmin_s08_916 : LagrangeMinCert := ⟨(43000000000000 : ℚ), (99 : ℚ) / 5000, (199 : ℚ) / 10000, 4, (1 : ℚ) / 109539544627614⟩
def lmin_s08_917 : LagrangeMinCert := ⟨(44000000000000 : ℚ), (197 : ℚ) / 10000, (99 : ℚ) / 5000, 4, (1 : ℚ) / 112099907346337⟩
def lmin_s08_918 : LagrangeMinCert := ⟨(45000000000000 : ℚ), (197 : ℚ) / 10000, (99 : ℚ) / 5000, 4, (1 : ℚ) / 114621347735837⟩
def lmin_s08_919 : LagrangeMinCert := ⟨(48000000000000 : ℚ), (39 : ℚ) / 2000, (49 : ℚ) / 2500, 4, (1 : ℚ) / 122251483654694⟩
def lmin_s08_920 : LagrangeMinCert := ⟨(49000000000000 : ℚ), (97 : ℚ) / 5000, (39 : ℚ) / 2000, 4, (1 : ℚ) / 124850070751520⟩
def lmin_s08_921 : LagrangeMinCert := ⟨(50000000000000 : ℚ), (97 : ℚ) / 5000, (39 : ℚ) / 2000, 4, (1 : ℚ) / 127331423355765⟩
def lmin_s08_922 : LagrangeMinCert := ⟨(51000000000000 : ℚ), (193 : ℚ) / 10000, (97 : ℚ) / 5000, 4, (1 : ℚ) / 129936966692104⟩
def lmin_s08_923 : LagrangeMinCert := ⟨(52000000000000 : ℚ), (193 : ℚ) / 10000, (97 : ℚ) / 5000, 4, (1 : ℚ) / 132414084905805⟩
def lmin_s08_924 : LagrangeMinCert := ⟨(57000000000000 : ℚ), (191 : ℚ) / 10000, (12 : ℚ) / 625, 4, (1 : ℚ) / 145094737252073⟩
def lmin_s08_925 : LagrangeMinCert := ⟨(60000000000000 : ℚ), (19 : ℚ) / 1000, (191 : ℚ) / 10000, 4, (1 : ℚ) / 152705918553530⟩
def lmin_s08_926 : LagrangeMinCert := ⟨(61000000000000 : ℚ), (189 : ℚ) / 10000, (19 : ℚ) / 1000, 4, (1 : ℚ) / 155282671010360⟩
def lmin_s08_927 : LagrangeMinCert := ⟨(65000000000000 : ℚ), (47 : ℚ) / 2500, (189 : ℚ) / 10000, 4, (1 : ℚ) / 165391871505438⟩
def lmin_s08_928 : LagrangeMinCert := ⟨(66000000000000 : ℚ), (187 : ℚ) / 10000, (47 : ℚ) / 2500, 4, (1 : ℚ) / 167997275306810⟩
def lmin_s08_929 : LagrangeMinCert := ⟨(67000000000000 : ℚ), (187 : ℚ) / 10000, (47 : ℚ) / 2500, 4, (1 : ℚ) / 170481148715111⟩
def lmin_s08_930 : LagrangeMinCert := ⟨(69000000000000 : ℚ), (93 : ℚ) / 5000, (187 : ℚ) / 10000, 4, (1 : ℚ) / 175601711961471⟩
def lmin_s08_931 : LagrangeMinCert := ⟨(70000000000000 : ℚ), (93 : ℚ) / 5000, (187 : ℚ) / 10000, 4, (1 : ℚ) / 178088479608009⟩
def lmin_s08_932 : LagrangeMinCert := ⟨(72000000000000 : ℚ), (37 : ℚ) / 2000, (93 : ℚ) / 5000, 4, (1 : ℚ) / 183214760971608⟩
def lmin_s08_933 : LagrangeMinCert := ⟨(75000000000000 : ℚ), (23 : ℚ) / 1250, (37 : ℚ) / 2000, 4, (1 : ℚ) / 190837438995370⟩
def lmin_s08_934 : LagrangeMinCert := ⟨(79000000000000 : ℚ), (183 : ℚ) / 10000, (23 : ℚ) / 1250, 4, (1 : ℚ) / 200939337805500⟩
def lmin_s08_935 : LagrangeMinCert := ⟨(80000000000000 : ℚ), (183 : ℚ) / 10000, (23 : ℚ) / 1250, 4, (1 : ℚ) / 203436410205737⟩
def lmin_s08_936 : LagrangeMinCert := ⟨(81000000000000 : ℚ), (183 : ℚ) / 10000, (23 : ℚ) / 1250, 4, (1 : ℚ) / 205964499247874⟩
def lmin_s08_937 : LagrangeMinCert := ⟨(83000000000000 : ℚ), (91 : ℚ) / 5000, (183 : ℚ) / 10000, 4, (1 : ℚ) / 211058058829792⟩
def lmin_s08_938 : LagrangeMinCert := ⟨(84000000000000 : ℚ), (91 : ℚ) / 5000, (183 : ℚ) / 10000, 4, (1 : ℚ) / 213567962733010⟩
def lmin_s08_939 : LagrangeMinCert := ⟨(86000000000000 : ℚ), (181 : ℚ) / 10000, (91 : ℚ) / 5000, 4, (1 : ℚ) / 218697803411054⟩
def lmin_s08_940 : LagrangeMinCert := ⟨(88000000000000 : ℚ), (181 : ℚ) / 10000, (91 : ℚ) / 5000, 4, (1 : ℚ) / 223702562838495⟩
def lmin_s08_941 : LagrangeMinCert := ⟨(89000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 226365424496731⟩
def lmin_s08_942 : LagrangeMinCert := ⟨(90000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 228828887044853⟩
def lmin_s08_943 : LagrangeMinCert := ⟨(91000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 231319146654804⟩
def lmin_s08_944 : LagrangeMinCert := ⟨(92000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 233836494322594⟩
def lmin_s08_945 : LagrangeMinCert := ⟨(93000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 236508411738705⟩
def lmin_s08_946 : LagrangeMinCert := ⟨(95000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 241456643321885⟩
def lmin_s08_947 : LagrangeMinCert := ⟨(96000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 243969429722230⟩
def lmin_s08_948 : LagrangeMinCert := ⟨(97000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 246668176256367⟩
def lmin_s08_949 : LagrangeMinCert := ⟨(98000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 249122399472538⟩
def lmin_s08_950 : LagrangeMinCert := ⟨(99000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 251601030150691⟩
def lmin_s08_951 : LagrangeMinCert := ⟨(100000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 254104310614986⟩
def lmin_s08_952 : LagrangeMinCert := ⟨(110000000000000 : ℚ), (11 : ℚ) / 625, (177 : ℚ) / 10000, 4, (1 : ℚ) / 279417100457620⟩
def lmin_s08_953 : LagrangeMinCert := ⟨(120000000000000 : ℚ), (87 : ℚ) / 5000, (7 : ℚ) / 400, 4, (1 : ℚ) / 304729245639926⟩
def lmin_s08_954 : LagrangeMinCert := ⟨(130000000000000 : ℚ), (43 : ℚ) / 2500, (173 : ℚ) / 10000, 4, (1 : ℚ) / 330073990545823⟩
def lmin_s08_955 : LagrangeMinCert := ⟨(140000000000000 : ℚ), (17 : ℚ) / 1000, (171 : ℚ) / 10000, 4, (1 : ℚ) / 355549810231286⟩
def lmin_s08_956 : LagrangeMinCert := ⟨(150000000000000 : ℚ), (169 : ℚ) / 10000, (17 : ℚ) / 1000, 4, (1 : ℚ) / 380634491663070⟩
def lmin_s08_957 : LagrangeMinCert := ⟨(160000000000000 : ℚ), (21 : ℚ) / 1250, (169 : ℚ) / 10000, 4, (1 : ℚ) / 405865887215609⟩
def lmin_s08_958 : LagrangeMinCert := ⟨(170000000000000 : ℚ), (83 : ℚ) / 5000, (167 : ℚ) / 10000, 4, (1 : ℚ) / 431355945248078⟩
def lmin_s08_959 : LagrangeMinCert := ⟨(180000000000000 : ℚ), (33 : ℚ) / 2000, (83 : ℚ) / 5000, 4, (1 : ℚ) / 456513472626953⟩
def lmin_s08_960 : LagrangeMinCert := ⟨(230000000000000 : ℚ), (2 : ℚ) / 125, (161 : ℚ) / 10000, 4, (1 : ℚ) / 582740624910517⟩
def lmin_s08_961 : LagrangeMinCert := ⟨(240000000000000 : ℚ), (159 : ℚ) / 10000, (2 : ℚ) / 125, 4, (1 : ℚ) / 608090450775497⟩
def lmin_s08_962 : LagrangeMinCert := ⟨(280000000000000 : ℚ), (39 : ℚ) / 2500, (157 : ℚ) / 10000, 4, (1 : ℚ) / 708916638592870⟩
def lmin_s08_963 : LagrangeMinCert := ⟨(360000000000000 : ℚ), (151 : ℚ) / 10000, (19 : ℚ) / 1250, 4, (1 : ℚ) / 910675273321696⟩
def lmin_s08_964 : LagrangeMinCert := ⟨(390000000000000 : ℚ), (3 : ℚ) / 200, (151 : ℚ) / 10000, 4, (1 : ℚ) / 985557093492757⟩
def lmin_s08_965 : LagrangeMinCert := ⟨(420000000000000 : ℚ), (37 : ℚ) / 2500, (149 : ℚ) / 10000, 4, (1 : ℚ) / 1061923245482489⟩
def lmin_s08_966 : LagrangeMinCert := ⟨(490000000000000 : ℚ), (73 : ℚ) / 5000, (147 : ℚ) / 10000, 4, (1 : ℚ) / 1236813901050180⟩
def lmin_s08_967 : LagrangeMinCert := ⟨(520000000000000 : ℚ), (29 : ℚ) / 2000, (73 : ℚ) / 5000, 4, (1 : ℚ) / 1312169282051958⟩
def lmin_s08_968 : LagrangeMinCert := ⟨(530000000000000 : ℚ), (9 : ℚ) / 625, (29 : ℚ) / 2000, 4, (1 : ℚ) / 1337822389195362⟩
def lmin_s08_969 : LagrangeMinCert := ⟨(650000000000000 : ℚ), (141 : ℚ) / 10000, (71 : ℚ) / 5000, 4, (1 : ℚ) / 1638309595343950⟩
def lmin_s08_970 : LagrangeMinCert := ⟨(1100000000000000 : ℚ), (33 : ℚ) / 2500, (133 : ℚ) / 10000, 4, (1 : ℚ) / 2764348667827022⟩
def lmin_s08_971 : LagrangeMinCert := ⟨(1600000000000000 : ℚ), (1 : ℚ) / 80, (63 : ℚ) / 5000, 4, (1 : ℚ) / 4017197416154988⟩
def lmin_s08_972 : LagrangeMinCert := ⟨(2200000000000000 : ℚ), (121 : ℚ) / 10000, (61 : ℚ) / 5000, 4, (1 : ℚ) / 5504538092486025⟩
def lmin_s08_973 : LagrangeMinCert := ⟨(2400000000000000 : ℚ), (119 : ℚ) / 10000, (3 : ℚ) / 250, 4, (1 : ℚ) / 6006165311080739⟩
def lmout_s08_0 : LagrangeMoutCert := ⟨(0 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 1, (57877164443315098298947173788914334826496 : ℚ) / 36948096461233225726912196636151931193982546801⟩
def lmout_s08_1 : LagrangeMoutCert := ⟨(1 : ℚ) / 4, (21 : ℚ) / 32, (85 : ℚ) / 128, 2, (1 : ℚ) / 638169⟩
def lmout_s08_2 : LagrangeMoutCert := ⟨(1 : ℚ) / 2, (83 : ℚ) / 128, (21 : ℚ) / 32, 2, (1 : ℚ) / 640984⟩
def lmout_s08_3 : LagrangeMoutCert := ⟨(1 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 2, (1 : ℚ) / 646525⟩
def lmout_s08_4 : LagrangeMoutCert := ⟨(3 : ℚ) / 2, (81 : ℚ) / 128, (41 : ℚ) / 64, 2, (1 : ℚ) / 651612⟩
def lmout_s08_5 : LagrangeMoutCert := ⟨(2 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 2, (1 : ℚ) / 656764⟩
def lmout_s08_6 : LagrangeMoutCert := ⟨(5 : ℚ) / 2, (5 : ℚ) / 8, (81 : ℚ) / 128, 2, (1 : ℚ) / 661086⟩
def lmout_s08_7 : LagrangeMoutCert := ⟨(13 : ℚ) / 4, (79 : ℚ) / 128, (5 : ℚ) / 8, 2, (1 : ℚ) / 667386⟩
def lmout_s08_8 : LagrangeMoutCert := ⟨(4 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 2, (1 : ℚ) / 673235⟩
def lmout_s08_9 : LagrangeMoutCert := ⟨(5 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 2, (1 : ℚ) / 680592⟩
def lmout_s08_10 : LagrangeMoutCert := ⟨(21 : ℚ) / 4, (77 : ℚ) / 128, (39 : ℚ) / 64, 2, (1 : ℚ) / 682416⟩
def lmout_s08_11 : LagrangeMoutCert := ⟨(25 : ℚ) / 4, (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 689127⟩
def lmout_s08_12 : LagrangeMoutCert := ⟨(13 : ℚ) / 2, (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 690799⟩
def lmout_s08_13 : LagrangeMoutCert := ⟨(8 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 700105⟩
def lmout_s08_14 : LagrangeMoutCert := ⟨(10 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 711530⟩
def lmout_s08_15 : LagrangeMoutCert := ⟨(30 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 793644⟩
def lmout_s08_16 : LagrangeMoutCert := ⟨(46 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 840641⟩
def lmout_s08_17 : LagrangeMoutCert := ⟨(48 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 845759⟩
def lmout_s08_18 : LagrangeMoutCert := ⟨(49 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 848243⟩
def lmout_s08_19 : LagrangeMoutCert := ⟨(52 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 855739⟩
def lmout_s08_20 : LagrangeMoutCert := ⟨(61 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 877045⟩
def lmout_s08_21 : LagrangeMoutCert := ⟨(72 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 900967⟩
def lmout_s08_22 : LagrangeMoutCert := ⟨(77 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 911424⟩
def lmout_s08_23 : LagrangeMoutCert := ⟨(82 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 921208⟩
def lmout_s08_24 : LagrangeMoutCert := ⟨(95 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 945705⟩
def lmout_s08_25 : LagrangeMoutCert := ⟨(126 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 996957⟩
def lmout_s08_26 : LagrangeMoutCert := ⟨(130 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 1003305⟩
def lmout_s08_27 : LagrangeMoutCert := ⟨(152 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 1035165⟩
def lmout_s08_28 : LagrangeMoutCert := ⟨(156 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 1040956⟩
def lmout_s08_29 : LagrangeMoutCert := ⟨(160 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 1046509⟩
def lmout_s08_30 : LagrangeMoutCert := ⟨(179 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 1071112⟩
def lmout_s08_31 : LagrangeMoutCert := ⟨(198 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 1094786⟩
def lmout_s08_32 : LagrangeMoutCert := ⟨(250 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 1153584⟩
def lmout_s08_33 : LagrangeMoutCert := ⟨(270 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 1175276⟩
def lmout_s08_34 : LagrangeMoutCert := ⟨(290 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 1194537⟩
def lmout_s08_35 : LagrangeMoutCert := ⟨(330 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 1233039⟩
def lmout_s08_36 : LagrangeMoutCert := ⟨(340 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 1241771⟩
def lmout_s08_37 : LagrangeMoutCert := ⟨(350 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 1250565⟩
def lmout_s08_38 : LagrangeMoutCert := ⟨(400 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 1293843⟩
def lmout_s08_39 : LagrangeMoutCert := ⟨(410 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 1301773⟩
def lmout_s08_40 : LagrangeMoutCert := ⟨(440 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 1325855⟩
def lmout_s08_41 : LagrangeMoutCert := ⟨(470 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1349725⟩
def lmout_s08_42 : LagrangeMoutCert := ⟨(480 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1356864⟩
def lmout_s08_43 : LagrangeMoutCert := ⟨(520 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1385802⟩
def lmout_s08_44 : LagrangeMoutCert := ⟨(540 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1400502⟩
def lmout_s08_45 : LagrangeMoutCert := ⟨(550 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1408760⟩
def lmout_s08_46 : LagrangeMoutCert := ⟨(560 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1415173⟩
def lmout_s08_47 : LagrangeMoutCert := ⟨(590 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1434588⟩
def lmout_s08_48 : LagrangeMoutCert := ⟨(650 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1474219⟩
def lmout_s08_49 : LagrangeMoutCert := ⟨(680 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1493744⟩
def lmout_s08_50 : LagrangeMoutCert := ⟨(770 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1547080⟩
def lmout_s08_51 : LagrangeMoutCert := ⟨(810 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1571613⟩
def lmout_s08_52 : LagrangeMoutCert := ⟨(860 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1598041⟩
def lmout_s08_53 : LagrangeMoutCert := ⟨(900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1619503⟩
def lmout_s08_54 : LagrangeMoutCert := ⟨(910 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1624913⟩
def lmout_s08_55 : LagrangeMoutCert := ⟨(920 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1630341⟩
def lmout_s08_56 : LagrangeMoutCert := ⟨(1000 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 1673082⟩
def lmout_s08_57 : LagrangeMoutCert := ⟨(1100 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 1721349⟩
def lmout_s08_58 : LagrangeMoutCert := ⟨(1200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1770547⟩
def lmout_s08_59 : LagrangeMoutCert := ⟨(1300 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1813861⟩
def lmout_s08_60 : LagrangeMoutCert := ⟨(1400 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1858235⟩
def lmout_s08_61 : LagrangeMoutCert := ⟨(1500 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1900393⟩
def lmout_s08_62 : LagrangeMoutCert := ⟨(1600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1939687⟩
def lmout_s08_63 : LagrangeMoutCert := ⟨(1700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1979793⟩
def lmout_s08_64 : LagrangeMoutCert := ⟨(1800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 2019038⟩
def lmout_s08_65 : LagrangeMoutCert := ⟨(1900 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 2054200⟩
def lmout_s08_66 : LagrangeMoutCert := ⟨(2000 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 2089974⟩
def lmout_s08_67 : LagrangeMoutCert := ⟨(2100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 2130606⟩
def lmout_s08_68 : LagrangeMoutCert := ⟨(2200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 2161742⟩
def lmout_s08_69 : LagrangeMoutCert := ⟨(2300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 2193334⟩
def lmout_s08_70 : LagrangeMoutCert := ⟨(2400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 2225387⟩
def lmout_s08_71 : LagrangeMoutCert := ⟨(2500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 2257908⟩
def lmout_s08_72 : LagrangeMoutCert := ⟨(2600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 2294643⟩
def lmout_s08_73 : LagrangeMoutCert := ⟨(2700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 2322673⟩
def lmout_s08_74 : LagrangeMoutCert := ⟨(2800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 2351046⟩
def lmout_s08_75 : LagrangeMoutCert := ⟨(2900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 2379765⟩
def lmout_s08_76 : LagrangeMoutCert := ⟨(3000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 2408834⟩
def lmout_s08_77 : LagrangeMoutCert := ⟨(3100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 2438259⟩
def lmout_s08_78 : LagrangeMoutCert := ⟨(3200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2472592⟩
def lmout_s08_79 : LagrangeMoutCert := ⟨(3300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2497735⟩
def lmout_s08_80 : LagrangeMoutCert := ⟨(3400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2523133⟩
def lmout_s08_81 : LagrangeMoutCert := ⟨(3500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2548790⟩
def lmout_s08_82 : LagrangeMoutCert := ⟨(3600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2574707⟩
def lmout_s08_83 : LagrangeMoutCert := ⟨(3700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2600888⟩
def lmout_s08_84 : LagrangeMoutCert := ⟨(3800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2627335⟩
def lmout_s08_85 : LagrangeMoutCert := ⟨(3900 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2662004⟩
def lmout_s08_86 : LagrangeMoutCert := ⟨(4000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2684440⟩
def lmout_s08_87 : LagrangeMoutCert := ⟨(4100 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2707064⟩
def lmout_s08_88 : LagrangeMoutCert := ⟨(4200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2729880⟩
def lmout_s08_89 : LagrangeMoutCert := ⟨(4300 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2752887⟩
def lmout_s08_90 : LagrangeMoutCert := ⟨(4400 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2776088⟩
def lmout_s08_91 : LagrangeMoutCert := ⟨(4500 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2799485⟩
def lmout_s08_92 : LagrangeMoutCert := ⟨(4600 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2823078⟩
def lmout_s08_93 : LagrangeMoutCert := ⟨(4700 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2846871⟩
def lmout_s08_94 : LagrangeMoutCert := ⟨(4900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2901955⟩
def lmout_s08_95 : LagrangeMoutCert := ⟨(5100 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2942452⟩
def lmout_s08_96 : LagrangeMoutCert := ⟨(5200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2962911⟩
def lmout_s08_97 : LagrangeMoutCert := ⟨(5300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2983513⟩
def lmout_s08_98 : LagrangeMoutCert := ⟨(5400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 3004259⟩
def lmout_s08_99 : LagrangeMoutCert := ⟨(5500 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 3025148⟩
def lmout_s08_100 : LagrangeMoutCert := ⟨(5800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 3088691⟩
def lmout_s08_101 : LagrangeMoutCert := ⟨(6000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 3131792⟩
def lmout_s08_102 : LagrangeMoutCert := ⟨(6100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3162117⟩
def lmout_s08_103 : LagrangeMoutCert := ⟨(6200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3180169⟩
def lmout_s08_104 : LagrangeMoutCert := ⟨(6300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3198325⟩
def lmout_s08_105 : LagrangeMoutCert := ⟨(6400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3216583⟩
def lmout_s08_106 : LagrangeMoutCert := ⟨(6500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3234946⟩
def lmout_s08_107 : LagrangeMoutCert := ⟨(6600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3253414⟩
def lmout_s08_108 : LagrangeMoutCert := ⟨(6700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3271988⟩
def lmout_s08_109 : LagrangeMoutCert := ⟨(6800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3290667⟩
def lmout_s08_110 : LagrangeMoutCert := ⟨(6900 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3309453⟩
def lmout_s08_111 : LagrangeMoutCert := ⟨(7000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3328346⟩
def lmout_s08_112 : LagrangeMoutCert := ⟨(7100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3347346⟩
def lmout_s08_113 : LagrangeMoutCert := ⟨(7300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3385674⟩
def lmout_s08_114 : LagrangeMoutCert := ⟨(7400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3405002⟩
def lmout_s08_115 : LagrangeMoutCert := ⟨(7500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 3424440⟩
def lmout_s08_116 : LagrangeMoutCert := ⟨(7600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3455588⟩
def lmout_s08_117 : LagrangeMoutCert := ⟨(7900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3504156⟩
def lmout_s08_118 : LagrangeMoutCert := ⟨(8000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3520497⟩
def lmout_s08_119 : LagrangeMoutCert := ⟨(8100 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3536914⟩
def lmout_s08_120 : LagrangeMoutCert := ⟨(8400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3586624⟩
def lmout_s08_121 : LagrangeMoutCert := ⟨(8600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3620152⟩
def lmout_s08_122 : LagrangeMoutCert := ⟨(8700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3637034⟩
def lmout_s08_123 : LagrangeMoutCert := ⟨(9100 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3705349⟩
def lmout_s08_124 : LagrangeMoutCert := ⟨(9400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 3757426⟩
def lmout_s08_125 : LagrangeMoutCert := ⟨(9500 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3790870⟩
def lmout_s08_126 : LagrangeMoutCert := ⟨(9600 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3805232⟩
def lmout_s08_127 : LagrangeMoutCert := ⟨(9700 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3819648⟩
def lmout_s08_128 : LagrangeMoutCert := ⟨(9800 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3834118⟩
def lmout_s08_129 : LagrangeMoutCert := ⟨(10000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3863224⟩
def lmout_s08_130 : LagrangeMoutCert := ⟨(11000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 4012100⟩
def lmout_s08_131 : LagrangeMoutCert := ⟨(12000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 4186234⟩
def lmout_s08_132 : LagrangeMoutCert := ⟨(13000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 4316120⟩
def lmout_s08_133 : LagrangeMoutCert := ⟨(14000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 4450033⟩
def lmout_s08_134 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 4588099⟩
def lmout_s08_135 : LagrangeMoutCert := ⟨(16000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 4733375⟩
def lmout_s08_136 : LagrangeMoutCert := ⟨(17000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 4850965⟩
def lmout_s08_137 : LagrangeMoutCert := ⟨(18000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 4971475⟩
def lmout_s08_138 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 5094977⟩
def lmout_s08_139 : LagrangeMoutCert := ⟨(20000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 5237831⟩
def lmout_s08_140 : LagrangeMoutCert := ⟨(21000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 5341401⟩
def lmout_s08_141 : LagrangeMoutCert := ⟨(22000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 5447017⟩
def lmout_s08_142 : LagrangeMoutCert := ⟨(23000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 5554721⟩
def lmout_s08_143 : LagrangeMoutCert := ⟨(24000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 5664552⟩
def lmout_s08_144 : LagrangeMoutCert := ⟨(25000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 5814008⟩
def lmout_s08_145 : LagrangeMoutCert := ⟨(26000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 5904925⟩
def lmout_s08_146 : LagrangeMoutCert := ⟨(27000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 5997262⟩
def lmout_s08_147 : LagrangeMoutCert := ⟨(28000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 6091043⟩
def lmout_s08_148 : LagrangeMoutCert := ⟨(29000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 6186289⟩
def lmout_s08_149 : LagrangeMoutCert := ⟨(30000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 6283023⟩
def lmout_s08_150 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 6381268⟩
def lmout_s08_151 : LagrangeMoutCert := ⟨(32000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 6481049⟩
def lmout_s08_152 : LagrangeMoutCert := ⟨(33000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 6615279⟩
def lmout_s08_153 : LagrangeMoutCert := ⟨(34000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 6696522⟩
def lmout_s08_154 : LagrangeMoutCert := ⟨(35000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 6778762⟩
def lmout_s08_155 : LagrangeMoutCert := ⟨(36000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 6862012⟩
def lmout_s08_156 : LagrangeMoutCert := ⟨(37000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 6946283⟩
def lmout_s08_157 : LagrangeMoutCert := ⟨(38000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 7031588⟩
def lmout_s08_158 : LagrangeMoutCert := ⟨(39000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 7117940⟩
def lmout_s08_159 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 7205352⟩
def lmout_s08_160 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 7293836⟩
def lmout_s08_161 : LagrangeMoutCert := ⟨(42000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 7383406⟩
def lmout_s08_162 : LagrangeMoutCert := ⟨(43000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7516180⟩
def lmout_s08_163 : LagrangeMoutCert := ⟨(44000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7588136⟩
def lmout_s08_164 : LagrangeMoutCert := ⟨(45000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7660781⟩
def lmout_s08_165 : LagrangeMoutCert := ⟨(46000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7734120⟩
def lmout_s08_166 : LagrangeMoutCert := ⟨(47000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7808161⟩
def lmout_s08_167 : LagrangeMoutCert := ⟨(48000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7882911⟩
def lmout_s08_168 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 7958375⟩
def lmout_s08_169 : LagrangeMoutCert := ⟨(50000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 8034562⟩
def lmout_s08_170 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 8111477⟩
def lmout_s08_171 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 8189127⟩
def lmout_s08_172 : LagrangeMoutCert := ⟨(53000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 8267521⟩
def lmout_s08_173 : LagrangeMoutCert := ⟨(54000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 8346664⟩
def lmout_s08_174 : LagrangeMoutCert := ⟨(55000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 8426564⟩
def lmout_s08_175 : LagrangeMoutCert := ⟨(56000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8569537⟩
def lmout_s08_176 : LagrangeMoutCert := ⟨(57000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8632979⟩
def lmout_s08_177 : LagrangeMoutCert := ⟨(58000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8696890⟩
def lmout_s08_178 : LagrangeMoutCert := ⟨(59000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8761274⟩
def lmout_s08_179 : LagrangeMoutCert := ⟨(60000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8826134⟩
def lmout_s08_180 : LagrangeMoutCert := ⟨(61000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8891475⟩
def lmout_s08_181 : LagrangeMoutCert := ⟨(62000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8957298⟩
def lmout_s08_182 : LagrangeMoutCert := ⟨(63000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9023609⟩
def lmout_s08_183 : LagrangeMoutCert := ⟨(64000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9090410⟩
def lmout_s08_184 : LagrangeMoutCert := ⟨(65000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9157705⟩
def lmout_s08_185 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9225498⟩
def lmout_s08_186 : LagrangeMoutCert := ⟨(67000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9293792⟩
def lmout_s08_187 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9362591⟩
def lmout_s08_188 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9431899⟩
def lmout_s08_189 : LagrangeMoutCert := ⟨(70000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9501720⟩
def lmout_s08_190 : LagrangeMoutCert := ⟨(71000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9572057⟩
def lmout_s08_191 : LagrangeMoutCert := ⟨(72000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 9642914⟩
def lmout_s08_192 : LagrangeMoutCert := ⟨(73000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9812418⟩
def lmout_s08_193 : LagrangeMoutCert := ⟨(74000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9868110⟩
def lmout_s08_194 : LagrangeMoutCert := ⟨(75000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9924118⟩
def lmout_s08_195 : LagrangeMoutCert := ⟨(76000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9980444⟩
def lmout_s08_196 : LagrangeMoutCert := ⟨(77000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10037089⟩
def lmout_s08_197 : LagrangeMoutCert := ⟨(78000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10094055⟩
def lmout_s08_198 : LagrangeMoutCert := ⟨(79000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10151345⟩
def lmout_s08_199 : LagrangeMoutCert := ⟨(80000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10208959⟩
def lmout_s08_200 : LagrangeMoutCert := ⟨(81000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10266900⟩
def lmout_s08_201 : LagrangeMoutCert := ⟨(82000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10325170⟩
def lmout_s08_202 : LagrangeMoutCert := ⟨(83000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10383770⟩
def lmout_s08_203 : LagrangeMoutCert := ⟨(84000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10442702⟩
def lmout_s08_204 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10501969⟩
def lmout_s08_205 : LagrangeMoutCert := ⟨(86000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10561572⟩
def lmout_s08_206 : LagrangeMoutCert := ⟨(87000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10621512⟩
def lmout_s08_207 : LagrangeMoutCert := ⟨(88000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10681793⟩
def lmout_s08_208 : LagrangeMoutCert := ⟨(89000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10742415⟩
def lmout_s08_209 : LagrangeMoutCert := ⟨(91000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10864693⟩
def lmout_s08_210 : LagrangeMoutCert := ⟨(92000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10926352⟩
def lmout_s08_211 : LagrangeMoutCert := ⟨(93000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 10988361⟩
def lmout_s08_212 : LagrangeMoutCert := ⟨(94000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 11050721⟩
def lmout_s08_213 : LagrangeMoutCert := ⟨(95000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 11113435⟩
def lmout_s08_214 : LagrangeMoutCert := ⟨(97000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 11239932⟩
def lmout_s08_215 : LagrangeMoutCert := ⟨(98000 : ℚ), (7 : ℚ) / 32, (29 : ℚ) / 128, 2, (1 : ℚ) / 11421322⟩
def lmout_s08_216 : LagrangeMoutCert := ⟨(99000 : ℚ), (7 : ℚ) / 32, (29 : ℚ) / 128, 2, (1 : ℚ) / 11470559⟩
def lmout_s08_217 : LagrangeMoutCert := ⟨(100000 : ℚ), (7 : ℚ) / 32, (29 : ℚ) / 128, 2, (1 : ℚ) / 11520008⟩
def lmout_s08_218 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 13754038⟩
def lmout_s08_219 : LagrangeMoutCert := ⟨(120000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 14429146⟩
def lmout_s08_220 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 15063324⟩
def lmout_s08_221 : LagrangeMoutCert := ⟨(140000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 15697580⟩
def lmout_s08_222 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 16295106⟩
def lmout_s08_223 : LagrangeMoutCert := ⟨(160000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 16911888⟩
def lmout_s08_224 : LagrangeMoutCert := ⟨(170000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 17468146⟩
def lmout_s08_225 : LagrangeMoutCert := ⟨(180000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 18094874⟩
def lmout_s08_226 : LagrangeMoutCert := ⟨(190000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 18607908⟩
def lmout_s08_227 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 19135472⟩
def lmout_s08_228 : LagrangeMoutCert := ⟨(210000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 19744239⟩
def lmout_s08_229 : LagrangeMoutCert := ⟨(220000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 20225537⟩
def lmout_s08_230 : LagrangeMoutCert := ⟨(230000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 20718554⟩
def lmout_s08_231 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 21223574⟩
def lmout_s08_232 : LagrangeMoutCert := ⟨(250000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 21793064⟩
def lmout_s08_233 : LagrangeMoutCert := ⟨(260000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 22248569⟩
def lmout_s08_234 : LagrangeMoutCert := ⟨(270000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 22713585⟩
def lmout_s08_235 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 23188306⟩
def lmout_s08_236 : LagrangeMoutCert := ⟨(290000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 23764917⟩
def lmout_s08_237 : LagrangeMoutCert := ⟨(300000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 24189617⟩
def lmout_s08_238 : LagrangeMoutCert := ⟨(310000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 24621898⟩
def lmout_s08_239 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 25061895⟩
def lmout_s08_240 : LagrangeMoutCert := ⟨(330000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 25509744⟩
def lmout_s08_241 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 25966359⟩
def lmout_s08_242 : LagrangeMoutCert := ⟨(350000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 26486949⟩
def lmout_s08_243 : LagrangeMoutCert := ⟨(360000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 26890442⟩
def lmout_s08_244 : LagrangeMoutCert := ⟨(370000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 27300074⟩
def lmout_s08_245 : LagrangeMoutCert := ⟨(380000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 27715939⟩
def lmout_s08_246 : LagrangeMoutCert := ⟨(390000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 28138129⟩
def lmout_s08_247 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 28567612⟩
def lmout_s08_248 : LagrangeMoutCert := ⟨(410000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 29100978⟩
def lmout_s08_249 : LagrangeMoutCert := ⟨(420000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 29477690⟩
def lmout_s08_250 : LagrangeMoutCert := ⟨(430000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 29859273⟩
def lmout_s08_251 : LagrangeMoutCert := ⟨(440000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 30245790⟩
def lmout_s08_252 : LagrangeMoutCert := ⟨(450000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 30637303⟩
def lmout_s08_253 : LagrangeMoutCert := ⟨(460000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 31033876⟩
def lmout_s08_254 : LagrangeMoutCert := ⟨(470000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 31436531⟩
def lmout_s08_255 : LagrangeMoutCert := ⟨(480000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 32004806⟩
def lmout_s08_256 : LagrangeMoutCert := ⟨(490000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 32355702⟩
def lmout_s08_257 : LagrangeMoutCert := ⟨(500000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 32710440⟩
def lmout_s08_258 : LagrangeMoutCert := ⟨(510000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 33069062⟩
def lmout_s08_259 : LagrangeMoutCert := ⟨(520000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 33431612⟩
def lmout_s08_260 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 33798131⟩
def lmout_s08_261 : LagrangeMoutCert := ⟨(540000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 34168662⟩
def lmout_s08_262 : LagrangeMoutCert := ⟨(550000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 34543250⟩
def lmout_s08_263 : LagrangeMoutCert := ⟨(560000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 34923052⟩
def lmout_s08_264 : LagrangeMoutCert := ⟨(570000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 35305995⟩
def lmout_s08_265 : LagrangeMoutCert := ⟨(580000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 35839013⟩
def lmout_s08_266 : LagrangeMoutCert := ⟨(590000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 36170648⟩
def lmout_s08_267 : LagrangeMoutCert := ⟨(600000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 36505348⟩
def lmout_s08_268 : LagrangeMoutCert := ⟨(610000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 36843142⟩
def lmout_s08_269 : LagrangeMoutCert := ⟨(620000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 37184057⟩
def lmout_s08_270 : LagrangeMoutCert := ⟨(630000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 37528123⟩
def lmout_s08_271 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 37875367⟩
def lmout_s08_272 : LagrangeMoutCert := ⟨(650000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 38225820⟩
def lmout_s08_273 : LagrangeMoutCert := ⟨(660000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 38580716⟩
def lmout_s08_274 : LagrangeMoutCert := ⟨(670000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 38937775⟩
def lmout_s08_275 : LagrangeMoutCert := ⟨(680000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 39298137⟩
def lmout_s08_276 : LagrangeMoutCert := ⟨(690000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 39859701⟩
def lmout_s08_277 : LagrangeMoutCert := ⟨(700000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 40169871⟩
def lmout_s08_278 : LagrangeMoutCert := ⟨(710000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 40482451⟩
def lmout_s08_279 : LagrangeMoutCert := ⟨(720000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 40797461⟩
def lmout_s08_280 : LagrangeMoutCert := ⟨(730000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 41114919⟩
def lmout_s08_281 : LagrangeMoutCert := ⟨(740000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 41434843⟩
def lmout_s08_282 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 41757254⟩
def lmout_s08_283 : LagrangeMoutCert := ⟨(760000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 42082170⟩
def lmout_s08_284 : LagrangeMoutCert := ⟨(770000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 42409610⟩
def lmout_s08_285 : LagrangeMoutCert := ⟨(780000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 42740896⟩
def lmout_s08_286 : LagrangeMoutCert := ⟨(790000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 43073535⟩
def lmout_s08_287 : LagrangeMoutCert := ⟨(800000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 43408763⟩
def lmout_s08_288 : LagrangeMoutCert := ⟨(810000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 43746599⟩
def lmout_s08_289 : LagrangeMoutCert := ⟨(820000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 44087065⟩
def lmout_s08_290 : LagrangeMoutCert := ⟨(830000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 44660421⟩
def lmout_s08_291 : LagrangeMoutCert := ⟨(840000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 44951547⟩
def lmout_s08_292 : LagrangeMoutCert := ⟨(850000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 45244568⟩
def lmout_s08_293 : LagrangeMoutCert := ⟨(860000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 45539496⟩
def lmout_s08_294 : LagrangeMoutCert := ⟨(870000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 45836345⟩
def lmout_s08_295 : LagrangeMoutCert := ⟨(880000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 46135126⟩
def lmout_s08_296 : LagrangeMoutCert := ⟨(890000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 46435852⟩
def lmout_s08_297 : LagrangeMoutCert := ⟨(900000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 46738535⟩
def lmout_s08_298 : LagrangeMoutCert := ⟨(920000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 47349825⟩
def lmout_s08_299 : LagrangeMoutCert := ⟨(930000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 47659904⟩
def lmout_s08_300 : LagrangeMoutCert := ⟨(940000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 47970630⟩
def lmout_s08_301 : LagrangeMoutCert := ⟨(950000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 48283381⟩
def lmout_s08_302 : LagrangeMoutCert := ⟨(960000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 48598171⟩
def lmout_s08_303 : LagrangeMoutCert := ⟨(970000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 48915013⟩
def lmout_s08_304 : LagrangeMoutCert := ⟨(980000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 49233921⟩
def lmout_s08_305 : LagrangeMoutCert := ⟨(990000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 49554907⟩
def lmout_s08_306 : LagrangeMoutCert := ⟨(1000000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 50159285⟩
def lmout_s08_307 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 52954975⟩
def lmout_s08_308 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 55908649⟩
def lmout_s08_309 : LagrangeMoutCert := ⟨(1300000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 2, (1 : ℚ) / 58898022⟩
def lmout_s08_310 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 61616197⟩
def lmout_s08_311 : LagrangeMoutCert := ⟨(1500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 64734730⟩
def lmout_s08_312 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 67195112⟩
def lmout_s08_313 : LagrangeMoutCert := ⟨(1700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 69751519⟩
def lmout_s08_314 : LagrangeMoutCert := ⟨(1800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 2, (1 : ℚ) / 72896076⟩
def lmout_s08_315 : LagrangeMoutCert := ⟨(1900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 2, (1 : ℚ) / 75170186⟩
def lmout_s08_316 : LagrangeMoutCert := ⟨(2000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 77517682⟩
def lmout_s08_317 : LagrangeMoutCert := ⟨(2100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 79936419⟩
def lmout_s08_318 : LagrangeMoutCert := ⟨(2200000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 2, (1 : ℚ) / 83073906⟩
def lmout_s08_319 : LagrangeMoutCert := ⟨(2300000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 2, (1 : ℚ) / 85191631⟩
def lmout_s08_320 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 87365914⟩
def lmout_s08_321 : LagrangeMoutCert := ⟨(2500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 89593461⟩
def lmout_s08_322 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 91877796⟩
def lmout_s08_323 : LagrangeMoutCert := ⟨(2700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 94220365⟩
def lmout_s08_324 : LagrangeMoutCert := ⟨(2800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 2, (1 : ℚ) / 97037175⟩
def lmout_s08_325 : LagrangeMoutCert := ⟨(2900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 2, (1 : ℚ) / 99048786⟩
def lmout_s08_326 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 101105387⟩
def lmout_s08_327 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 103201770⟩
def lmout_s08_328 : LagrangeMoutCert := ⟨(3200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 105341616⟩
def lmout_s08_329 : LagrangeMoutCert := ⟨(3300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 107525823⟩
def lmout_s08_330 : LagrangeMoutCert := ⟨(3400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 110582121⟩
def lmout_s08_331 : LagrangeMoutCert := ⟨(3500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 112436831⟩
def lmout_s08_332 : LagrangeMoutCert := ⟨(3600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 114322604⟩
def lmout_s08_333 : LagrangeMoutCert := ⟨(3700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 116243805⟩
def lmout_s08_334 : LagrangeMoutCert := ⟨(3800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 118193850⟩
def lmout_s08_335 : LagrangeMoutCert := ⟨(3900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 120176603⟩
def lmout_s08_336 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 122192613⟩
def lmout_s08_337 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 124242437⟩
def lmout_s08_338 : LagrangeMoutCert := ⟨(4200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 127511864⟩
def lmout_s08_339 : LagrangeMoutCert := ⟨(4300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 129232671⟩
def lmout_s08_340 : LagrangeMoutCert := ⟨(4400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 130976669⟩
def lmout_s08_341 : LagrangeMoutCert := ⟨(4500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 132748166⟩
def lmout_s08_342 : LagrangeMoutCert := ⟨(4600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 134539977⟩
def lmout_s08_343 : LagrangeMoutCert := ⟨(4700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 136355970⟩
def lmout_s08_344 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 138196472⟩
def lmout_s08_345 : LagrangeMoutCert := ⟨(4900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 140061813⟩
def lmout_s08_346 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 141952328⟩
def lmout_s08_347 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 143868357⟩
def lmout_s08_348 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 145810243⟩
def lmout_s08_349 : LagrangeMoutCert := ⟨(5300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 149133074⟩
def lmout_s08_350 : LagrangeMoutCert := ⟨(5400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 150742928⟩
def lmout_s08_351 : LagrangeMoutCert := ⟨(5500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 152370136⟩
def lmout_s08_352 : LagrangeMoutCert := ⟨(5600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 154019451⟩
def lmout_s08_353 : LagrangeMoutCert := ⟨(5700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 155682377⟩
def lmout_s08_354 : LagrangeMoutCert := ⟨(5800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 157363256⟩
def lmout_s08_355 : LagrangeMoutCert := ⟨(5900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 159062280⟩
def lmout_s08_356 : LagrangeMoutCert := ⟨(6000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 160779645⟩
def lmout_s08_357 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 162515551⟩
def lmout_s08_358 : LagrangeMoutCert := ⟨(6200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 164270195⟩
def lmout_s08_359 : LagrangeMoutCert := ⟨(6300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 166043781⟩
def lmout_s08_360 : LagrangeMoutCert := ⟨(6400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 167836513⟩
def lmout_s08_361 : LagrangeMoutCert := ⟨(6500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 169648597⟩
def lmout_s08_362 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 171480242⟩
def lmout_s08_363 : LagrangeMoutCert := ⟨(6700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 174993879⟩
def lmout_s08_364 : LagrangeMoutCert := ⟨(6800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 176495427⟩
def lmout_s08_365 : LagrangeMoutCert := ⟨(6900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 178009841⟩
def lmout_s08_366 : LagrangeMoutCert := ⟨(7000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 179537229⟩
def lmout_s08_367 : LagrangeMoutCert := ⟨(7100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 181083305⟩
def lmout_s08_368 : LagrangeMoutCert := ⟨(7200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 182637411⟩
def lmout_s08_369 : LagrangeMoutCert := ⟨(7300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 184204852⟩
def lmout_s08_370 : LagrangeMoutCert := ⟨(7400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 185785744⟩
def lmout_s08_371 : LagrangeMoutCert := ⟨(7500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 187380202⟩
def lmout_s08_372 : LagrangeMoutCert := ⟨(7600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 188988342⟩
def lmout_s08_373 : LagrangeMoutCert := ⟨(7700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 190610281⟩
def lmout_s08_374 : LagrangeMoutCert := ⟨(7800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 192246139⟩
def lmout_s08_375 : LagrangeMoutCert := ⟨(7900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 193896033⟩
def lmout_s08_376 : LagrangeMoutCert := ⟨(8000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 195560084⟩
def lmout_s08_377 : LagrangeMoutCert := ⟨(8100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 197238414⟩
def lmout_s08_378 : LagrangeMoutCert := ⟨(8200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 198931146⟩
def lmout_s08_379 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 200638402⟩
def lmout_s08_380 : LagrangeMoutCert := ⟨(8400000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 204854200⟩
def lmout_s08_381 : LagrangeMoutCert := ⟨(8500000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 206242092⟩
def lmout_s08_382 : LagrangeMoutCert := ⟨(8600000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 207639373⟩
def lmout_s08_383 : LagrangeMoutCert := ⟨(8700000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 209046108⟩
def lmout_s08_384 : LagrangeMoutCert := ⟨(8800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 210462360⟩
def lmout_s08_385 : LagrangeMoutCert := ⟨(8900000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 211894460⟩
def lmout_s08_386 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 213330322⟩
def lmout_s08_387 : LagrangeMoutCert := ⟨(9100000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 214775913⟩
def lmout_s08_388 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 216231298⟩
def lmout_s08_389 : LagrangeMoutCert := ⟨(9300000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 217696544⟩
def lmout_s08_390 : LagrangeMoutCert := ⟨(9400000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 219171718⟩
def lmout_s08_391 : LagrangeMoutCert := ⟨(9500000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 220656887⟩
def lmout_s08_392 : LagrangeMoutCert := ⟨(9600000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 222152118⟩
def lmout_s08_393 : LagrangeMoutCert := ⟨(9700000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 223657479⟩
def lmout_s08_394 : LagrangeMoutCert := ⟨(9800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 225173040⟩
def lmout_s08_395 : LagrangeMoutCert := ⟨(9900000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 226698869⟩
def lmout_s08_396 : LagrangeMoutCert := ⟨(10000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 228235036⟩
def lmout_s08_397 : LagrangeMoutCert := ⟨(11000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 2, (1 : ℚ) / 246483526⟩
def lmout_s08_398 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 259901209⟩
def lmout_s08_399 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 274042195⟩
def lmout_s08_400 : LagrangeMoutCert := ⟨(14000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 2, (1 : ℚ) / 292504768⟩
def lmout_s08_401 : LagrangeMoutCert := ⟨(15000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 304827465⟩
def lmout_s08_402 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 317661461⟩
def lmout_s08_403 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 331035715⟩
def lmout_s08_404 : LagrangeMoutCert := ⟨(18000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 2, (1 : ℚ) / 350142903⟩
def lmout_s08_405 : LagrangeMoutCert := ⟨(19000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 361477874⟩
def lmout_s08_406 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 373170939⟩
def lmout_s08_407 : LagrangeMoutCert := ⟨(21000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 385242197⟩
def lmout_s08_408 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 397703869⟩
def lmout_s08_409 : LagrangeMoutCert := ⟨(23000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 410568572⟩
def lmout_s08_410 : LagrangeMoutCert := ⟨(24000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 2, (1 : ℚ) / 429303916⟩
def lmout_s08_411 : LagrangeMoutCert := ⟨(25000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 439900952⟩
def lmout_s08_412 : LagrangeMoutCert := ⟨(26000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 450747845⟩
def lmout_s08_413 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 461862160⟩
def lmout_s08_414 : LagrangeMoutCert := ⟨(28000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 473250483⟩
def lmout_s08_415 : LagrangeMoutCert := ⟨(29000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 484919564⟩
def lmout_s08_416 : LagrangeMoutCert := ⟨(30000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 496876320⟩
def lmout_s08_417 : LagrangeMoutCert := ⟨(31000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 509127834⟩
def lmout_s08_418 : LagrangeMoutCert := ⟨(32000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 2, (1 : ℚ) / 528069674⟩
def lmout_s08_419 : LagrangeMoutCert := ⟨(33000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 537923641⟩
def lmout_s08_420 : LagrangeMoutCert := ⟨(34000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 547946528⟩
def lmout_s08_421 : LagrangeMoutCert := ⟨(35000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 558156143⟩
def lmout_s08_422 : LagrangeMoutCert := ⟨(36000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 568555960⟩
def lmout_s08_423 : LagrangeMoutCert := ⟨(37000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 579149521⟩
def lmout_s08_424 : LagrangeMoutCert := ⟨(38000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 589940431⟩
def lmout_s08_425 : LagrangeMoutCert := ⟨(39000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 600932365⟩
def lmout_s08_426 : LagrangeMoutCert := ⟨(40000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 612129062⟩
def lmout_s08_427 : LagrangeMoutCert := ⟨(41000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 623534335⟩
def lmout_s08_428 : LagrangeMoutCert := ⟨(42000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 2, (1 : ℚ) / 645702812⟩
def lmout_s08_429 : LagrangeMoutCert := ⟨(43000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 2, (1 : ℚ) / 654705779⟩
def lmout_s08_430 : LagrangeMoutCert := ⟨(44000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 663855043⟩
def lmout_s08_431 : LagrangeMoutCert := ⟨(45000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 673113088⟩
def lmout_s08_432 : LagrangeMoutCert := ⟨(46000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 682500228⟩
def lmout_s08_433 : LagrangeMoutCert := ⟨(47000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 692018261⟩
def lmout_s08_434 : LagrangeMoutCert := ⟨(48000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 701669011⟩
def lmout_s08_435 : LagrangeMoutCert := ⟨(49000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 711454328⟩
def lmout_s08_436 : LagrangeMoutCert := ⟨(50000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 721376085⟩
def lmout_s08_437 : LagrangeMoutCert := ⟨(51000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 731436185⟩
def lmout_s08_438 : LagrangeMoutCert := ⟨(52000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 741636554⟩
def lmout_s08_439 : LagrangeMoutCert := ⟨(53000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 751979145⟩
def lmout_s08_440 : LagrangeMoutCert := ⟨(54000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 762465941⟩
def lmout_s08_441 : LagrangeMoutCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 773098949⟩
def lmout_s08_442 : LagrangeMoutCert := ⟨(56000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 799745846⟩
def lmout_s08_443 : LagrangeMoutCert := ⟨(57000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 808005212⟩
def lmout_s08_444 : LagrangeMoutCert := ⟨(58000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 816349752⟩
def lmout_s08_445 : LagrangeMoutCert := ⟨(59000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 824805768⟩
def lmout_s08_446 : LagrangeMoutCert := ⟨(60000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 833325669⟩
def lmout_s08_447 : LagrangeMoutCert := ⟨(61000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 841933566⟩
def lmout_s08_448 : LagrangeMoutCert := ⟨(62000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 850630368⟩
def lmout_s08_449 : LagrangeMoutCert := ⟨(63000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 859416991⟩
def lmout_s08_450 : LagrangeMoutCert := ⟨(64000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 868294362⟩
def lmout_s08_451 : LagrangeMoutCert := ⟨(65000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 877263419⟩
def lmout_s08_452 : LagrangeMoutCert := ⟨(66000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 886325107⟩
def lmout_s08_453 : LagrangeMoutCert := ⟨(67000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 895480382⟩
def lmout_s08_454 : LagrangeMoutCert := ⟨(68000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 904730210⟩
def lmout_s08_455 : LagrangeMoutCert := ⟨(69000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 914075566⟩
def lmout_s08_456 : LagrangeMoutCert := ⟨(70000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 923517436⟩
def lmout_s08_457 : LagrangeMoutCert := ⟨(71000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 933056817⟩
def lmout_s08_458 : LagrangeMoutCert := ⟨(72000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 942694714⟩
def lmout_s08_459 : LagrangeMoutCert := ⟨(73000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 952432143⟩
def lmout_s08_460 : LagrangeMoutCert := ⟨(74000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 962270131⟩
def lmout_s08_461 : LagrangeMoutCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 972209716⟩
def lmout_s08_462 : LagrangeMoutCert := ⟨(76000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 1004650754⟩
def lmout_s08_463 : LagrangeMoutCert := ⟨(77000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 1012248635⟩
def lmout_s08_464 : LagrangeMoutCert := ⟨(78000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 1019903896⟩
def lmout_s08_465 : LagrangeMoutCert := ⟨(79000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 1027616965⟩
def lmout_s08_466 : LagrangeMoutCert := ⟨(80000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1035419345⟩
def lmout_s08_467 : LagrangeMoutCert := ⟨(81000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1043251467⟩
def lmout_s08_468 : LagrangeMoutCert := ⟨(82000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1051142825⟩
def lmout_s08_469 : LagrangeMoutCert := ⟨(83000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1059093868⟩
def lmout_s08_470 : LagrangeMoutCert := ⟨(84000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1067105045⟩
def lmout_s08_471 : LagrangeMoutCert := ⟨(85000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1075176813⟩
def lmout_s08_472 : LagrangeMoutCert := ⟨(86000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1083309628⟩
def lmout_s08_473 : LagrangeMoutCert := ⟨(87000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1091503952⟩
def lmout_s08_474 : LagrangeMoutCert := ⟨(88000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1099760249⟩
def lmout_s08_475 : LagrangeMoutCert := ⟨(89000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1108078989⟩
def lmout_s08_476 : LagrangeMoutCert := ⟨(90000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1116460644⟩
def lmout_s08_477 : LagrangeMoutCert := ⟨(91000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1124905687⟩
def lmout_s08_478 : LagrangeMoutCert := ⟨(92000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1133414599⟩
def lmout_s08_479 : LagrangeMoutCert := ⟨(94000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1150625962⟩
def lmout_s08_480 : LagrangeMoutCert := ⟨(95000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1159329389⟩
def lmout_s08_481 : LagrangeMoutCert := ⟨(96000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1168098638⟩
def lmout_s08_482 : LagrangeMoutCert := ⟨(97000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1176934204⟩
def lmout_s08_483 : LagrangeMoutCert := ⟨(98000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1185836589⟩
def lmout_s08_484 : LagrangeMoutCert := ⟨(99000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1194806299⟩
def lmout_s08_485 : LagrangeMoutCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1203843840⟩
def lmout_s08_486 : LagrangeMoutCert := ⟨(110000000 : ℚ), (97 : ℚ) / 1000, (971 : ℚ) / 10000, 4, (1 : ℚ) / 1760010678⟩
def lmout_s08_487 : LagrangeMoutCert := ⟨(120000000 : ℚ), (959 : ℚ) / 10000, (12 : ℚ) / 125, 4, (1 : ℚ) / 1884891079⟩
def lmout_s08_488 : LagrangeMoutCert := ⟨(130000000 : ℚ), (19 : ℚ) / 200, (951 : ℚ) / 10000, 4, (1 : ℚ) / 2007837788⟩
def lmout_s08_489 : LagrangeMoutCert := ⟨(140000000 : ℚ), (471 : ℚ) / 5000, (943 : ℚ) / 10000, 4, (1 : ℚ) / 2129107150⟩
def lmout_s08_490 : LagrangeMoutCert := ⟨(150000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 2248848969⟩
def lmout_s08_491 : LagrangeMoutCert := ⟨(160000000 : ℚ), (463 : ℚ) / 5000, (927 : ℚ) / 10000, 4, (1 : ℚ) / 2367206501⟩
def lmout_s08_492 : LagrangeMoutCert := ⟨(170000000 : ℚ), (919 : ℚ) / 10000, (23 : ℚ) / 250, 4, (1 : ℚ) / 2484263083⟩
def lmout_s08_493 : LagrangeMoutCert := ⟨(180000000 : ℚ), (913 : ℚ) / 10000, (457 : ℚ) / 5000, 4, (1 : ℚ) / 2600079059⟩
def lmout_s08_494 : LagrangeMoutCert := ⟨(190000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 2714811582⟩
def lmout_s08_495 : LagrangeMoutCert := ⟨(200000000 : ℚ), (901 : ℚ) / 10000, (451 : ℚ) / 5000, 4, (1 : ℚ) / 2828528196⟩
def lmout_s08_496 : LagrangeMoutCert := ⟨(210000000 : ℚ), (56 : ℚ) / 625, (897 : ℚ) / 10000, 4, (1 : ℚ) / 2941230522⟩
def lmout_s08_497 : LagrangeMoutCert := ⟨(220000000 : ℚ), (891 : ℚ) / 10000, (223 : ℚ) / 2500, 4, (1 : ℚ) / 3053041100⟩
def lmout_s08_498 : LagrangeMoutCert := ⟨(230000000 : ℚ), (443 : ℚ) / 5000, (887 : ℚ) / 10000, 4, (1 : ℚ) / 3163996822⟩
def lmout_s08_499 : LagrangeMoutCert := ⟨(240000000 : ℚ), (881 : ℚ) / 10000, (441 : ℚ) / 5000, 4, (1 : ℚ) / 3274167898⟩
def lmout_s08_500 : LagrangeMoutCert := ⟨(250000000 : ℚ), (877 : ℚ) / 10000, (439 : ℚ) / 5000, 4, (1 : ℚ) / 3383507123⟩
def lmout_s08_501 : LagrangeMoutCert := ⟨(260000000 : ℚ), (873 : ℚ) / 10000, (437 : ℚ) / 5000, 4, (1 : ℚ) / 3492145795⟩
def lmout_s08_502 : LagrangeMoutCert := ⟨(270000000 : ℚ), (869 : ℚ) / 10000, (87 : ℚ) / 1000, 4, (1 : ℚ) / 3600092970⟩
def lmout_s08_503 : LagrangeMoutCert := ⟨(280000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 3707376355⟩
def lmout_s08_504 : LagrangeMoutCert := ⟨(290000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 3814041363⟩
def lmout_s08_505 : LagrangeMoutCert := ⟨(300000000 : ℚ), (857 : ℚ) / 10000, (429 : ℚ) / 5000, 4, (1 : ℚ) / 3920150129⟩
def lmout_s08_506 : LagrangeMoutCert := ⟨(310000000 : ℚ), (427 : ℚ) / 5000, (171 : ℚ) / 2000, 4, (1 : ℚ) / 4025558691⟩
def lmout_s08_507 : LagrangeMoutCert := ⟨(320000000 : ℚ), (851 : ℚ) / 10000, (213 : ℚ) / 2500, 4, (1 : ℚ) / 4130463754⟩
def lmout_s08_508 : LagrangeMoutCert := ⟨(330000000 : ℚ), (847 : ℚ) / 10000, (53 : ℚ) / 625, 4, (1 : ℚ) / 4234928350⟩
def lmout_s08_509 : LagrangeMoutCert := ⟨(340000000 : ℚ), (211 : ℚ) / 2500, (169 : ℚ) / 2000, 4, (1 : ℚ) / 4338778314⟩
def lmout_s08_510 : LagrangeMoutCert := ⟨(350000000 : ℚ), (841 : ℚ) / 10000, (421 : ℚ) / 5000, 4, (1 : ℚ) / 4442156048⟩
def lmout_s08_511 : LagrangeMoutCert := ⟨(360000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 4545079590⟩
def lmout_s08_512 : LagrangeMoutCert := ⟨(370000000 : ℚ), (209 : ℚ) / 2500, (837 : ℚ) / 10000, 4, (1 : ℚ) / 4647437958⟩
def lmout_s08_513 : LagrangeMoutCert := ⟨(380000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 4749439785⟩
def lmout_s08_514 : LagrangeMoutCert := ⟨(390000000 : ℚ), (83 : ℚ) / 1000, (831 : ℚ) / 10000, 4, (1 : ℚ) / 4851052592⟩
def lmout_s08_515 : LagrangeMoutCert := ⟨(400000000 : ℚ), (207 : ℚ) / 2500, (829 : ℚ) / 10000, 4, (1 : ℚ) / 4952164577⟩
def lmout_s08_516 : LagrangeMoutCert := ⟨(410000000 : ℚ), (33 : ℚ) / 400, (413 : ℚ) / 5000, 4, (1 : ℚ) / 5052951208⟩
def lmout_s08_517 : LagrangeMoutCert := ⟨(420000000 : ℚ), (823 : ℚ) / 10000, (103 : ℚ) / 1250, 4, (1 : ℚ) / 5153285679⟩
def lmout_s08_518 : LagrangeMoutCert := ⟨(430000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 5253345530⟩
def lmout_s08_519 : LagrangeMoutCert := ⟨(440000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 5352913578⟩
def lmout_s08_520 : LagrangeMoutCert := ⟨(450000000 : ℚ), (51 : ℚ) / 625, (817 : ℚ) / 10000, 4, (1 : ℚ) / 5452166084⟩
def lmout_s08_521 : LagrangeMoutCert := ⟨(460000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 5551232217⟩
def lmout_s08_522 : LagrangeMoutCert := ⟨(470000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 5649772096⟩
def lmout_s08_523 : LagrangeMoutCert := ⟨(480000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 5748005501⟩
def lmout_s08_524 : LagrangeMoutCert := ⟨(490000000 : ℚ), (807 : ℚ) / 10000, (101 : ℚ) / 1250, 4, (1 : ℚ) / 5845934924⟩
def lmout_s08_525 : LagrangeMoutCert := ⟨(500000000 : ℚ), (161 : ℚ) / 2000, (403 : ℚ) / 5000, 4, (1 : ℚ) / 5943565536⟩
def lmout_s08_526 : LagrangeMoutCert := ⟨(510000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 6040905109⟩
def lmout_s08_527 : LagrangeMoutCert := ⟨(520000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 6137963953⟩
def lmout_s08_528 : LagrangeMoutCert := ⟨(530000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 6234754837⟩
def lmout_s08_529 : LagrangeMoutCert := ⟨(540000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 6331077432⟩
def lmout_s08_530 : LagrangeMoutCert := ⟨(550000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 6427268644⟩
def lmout_s08_531 : LagrangeMoutCert := ⟨(560000000 : ℚ), (397 : ℚ) / 5000, (159 : ℚ) / 2000, 4, (1 : ℚ) / 6523220319⟩
def lmout_s08_532 : LagrangeMoutCert := ⟨(570000000 : ℚ), (99 : ℚ) / 1250, (793 : ℚ) / 10000, 4, (1 : ℚ) / 6618954010⟩
def lmout_s08_533 : LagrangeMoutCert := ⟨(580000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 6714252687⟩
def lmout_s08_534 : LagrangeMoutCert := ⟨(590000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 6809423935⟩
def lmout_s08_535 : LagrangeMoutCert := ⟨(600000000 : ℚ), (787 : ℚ) / 10000, (197 : ℚ) / 2500, 4, (1 : ℚ) / 6904429071⟩
def lmout_s08_536 : LagrangeMoutCert := ⟨(610000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 6998979772⟩
def lmout_s08_537 : LagrangeMoutCert := ⟨(620000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 7093476014⟩
def lmout_s08_538 : LagrangeMoutCert := ⟨(630000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 7187616233⟩
def lmout_s08_539 : LagrangeMoutCert := ⟨(640000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 7281640275⟩
def lmout_s08_540 : LagrangeMoutCert := ⟨(650000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 7375347724⟩
def lmout_s08_541 : LagrangeMoutCert := ⟨(660000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 7468947102⟩
def lmout_s08_542 : LagrangeMoutCert := ⟨(670000000 : ℚ), (777 : ℚ) / 10000, (389 : ℚ) / 5000, 4, (1 : ℚ) / 7562207590⟩
def lmout_s08_543 : LagrangeMoutCert := ⟨(680000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 7655440170⟩
def lmout_s08_544 : LagrangeMoutCert := ⟨(690000000 : ℚ), (387 : ℚ) / 5000, (31 : ℚ) / 400, 4, (1 : ℚ) / 7748247332⟩
def lmout_s08_545 : LagrangeMoutCert := ⟨(700000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 7841180785⟩
def lmout_s08_546 : LagrangeMoutCert := ⟨(710000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 7933535788⟩
def lmout_s08_547 : LagrangeMoutCert := ⟨(720000000 : ℚ), (77 : ℚ) / 1000, (771 : ℚ) / 10000, 4, (1 : ℚ) / 8025781056⟩
def lmout_s08_548 : LagrangeMoutCert := ⟨(730000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 8118158319⟩
def lmout_s08_549 : LagrangeMoutCert := ⟨(740000000 : ℚ), (767 : ℚ) / 10000, (48 : ℚ) / 625, 4, (1 : ℚ) / 8209953018⟩
def lmout_s08_550 : LagrangeMoutCert := ⟨(750000000 : ℚ), (383 : ℚ) / 5000, (767 : ℚ) / 10000, 4, (1 : ℚ) / 8301624906⟩
def lmout_s08_551 : LagrangeMoutCert := ⟨(760000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 8393168177⟩
def lmout_s08_552 : LagrangeMoutCert := ⟨(770000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 8484815126⟩
def lmout_s08_553 : LagrangeMoutCert := ⟨(780000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 8575921706⟩
def lmout_s08_554 : LagrangeMoutCert := ⟨(790000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 8666893861⟩
def lmout_s08_555 : LagrangeMoutCert := ⟨(800000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 8757727821⟩
def lmout_s08_556 : LagrangeMoutCert := ⟨(810000000 : ℚ), (759 : ℚ) / 10000, (19 : ℚ) / 250, 4, (1 : ℚ) / 8848420254⟩
def lmout_s08_557 : LagrangeMoutCert := ⟨(820000000 : ℚ), (379 : ℚ) / 5000, (759 : ℚ) / 10000, 4, (1 : ℚ) / 8938968262⟩
def lmout_s08_558 : LagrangeMoutCert := ⟨(830000000 : ℚ), (189 : ℚ) / 2500, (757 : ℚ) / 10000, 4, (1 : ℚ) / 9029605277⟩
def lmout_s08_559 : LagrangeMoutCert := ⟨(840000000 : ℚ), (151 : ℚ) / 2000, (189 : ℚ) / 2500, 4, (1 : ℚ) / 9119762090⟩
def lmout_s08_560 : LagrangeMoutCert := ⟨(850000000 : ℚ), (377 : ℚ) / 5000, (151 : ℚ) / 2000, 4, (1 : ℚ) / 9209778490⟩
def lmout_s08_561 : LagrangeMoutCert := ⟨(860000000 : ℚ), (753 : ℚ) / 10000, (377 : ℚ) / 5000, 4, (1 : ℚ) / 9299653467⟩
def lmout_s08_562 : LagrangeMoutCert := ⟨(870000000 : ℚ), (47 : ℚ) / 625, (753 : ℚ) / 10000, 4, (1 : ℚ) / 9389386421⟩
def lmout_s08_563 : LagrangeMoutCert := ⟨(880000000 : ℚ), (751 : ℚ) / 10000, (47 : ℚ) / 625, 4, (1 : ℚ) / 9478977151⟩
def lmout_s08_564 : LagrangeMoutCert := ⟨(890000000 : ℚ), (3 : ℚ) / 40, (751 : ℚ) / 10000, 4, (1 : ℚ) / 9568425857⟩
def lmout_s08_565 : LagrangeMoutCert := ⟨(900000000 : ℚ), (749 : ℚ) / 10000, (3 : ℚ) / 40, 4, (1 : ℚ) / 9657733129⟩
def lmout_s08_566 : LagrangeMoutCert := ⟨(910000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 9746899949⟩
def lmout_s08_567 : LagrangeMoutCert := ⟨(920000000 : ℚ), (747 : ℚ) / 10000, (187 : ℚ) / 2500, 4, (1 : ℚ) / 9835927677⟩
def lmout_s08_568 : LagrangeMoutCert := ⟨(930000000 : ℚ), (373 : ℚ) / 5000, (747 : ℚ) / 10000, 4, (1 : ℚ) / 9924818053⟩
def lmout_s08_569 : LagrangeMoutCert := ⟨(940000000 : ℚ), (149 : ℚ) / 2000, (373 : ℚ) / 5000, 4, (1 : ℚ) / 10013573190⟩
def lmout_s08_570 : LagrangeMoutCert := ⟨(950000000 : ℚ), (93 : ℚ) / 1250, (149 : ℚ) / 2000, 4, (1 : ℚ) / 10102195563⟩
def lmout_s08_571 : LagrangeMoutCert := ⟨(960000000 : ℚ), (743 : ℚ) / 10000, (93 : ℚ) / 1250, 4, (1 : ℚ) / 10190688013⟩
def lmout_s08_572 : LagrangeMoutCert := ⟨(970000000 : ℚ), (371 : ℚ) / 5000, (743 : ℚ) / 10000, 4, (1 : ℚ) / 10279053733⟩
def lmout_s08_573 : LagrangeMoutCert := ⟨(980000000 : ℚ), (741 : ℚ) / 10000, (371 : ℚ) / 5000, 4, (1 : ℚ) / 10367296267⟩
def lmout_s08_574 : LagrangeMoutCert := ⟨(990000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 10455419503⟩
def lmout_s08_575 : LagrangeMoutCert := ⟨(1000000000 : ℚ), (739 : ℚ) / 10000, (37 : ℚ) / 500, 4, (1 : ℚ) / 10543427666⟩
def lmout_s08_576 : LagrangeMoutCert := ⟨(1100000000 : ℚ), (731 : ℚ) / 10000, (183 : ℚ) / 2500, 4, (1 : ℚ) / 11416121747⟩
def lmout_s08_577 : LagrangeMoutCert := ⟨(1200000000 : ℚ), (723 : ℚ) / 10000, (181 : ℚ) / 2500, 4, (1 : ℚ) / 12277798543⟩
def lmout_s08_578 : LagrangeMoutCert := ⟨(1300000000 : ℚ), (179 : ℚ) / 2500, (717 : ℚ) / 10000, 4, (1 : ℚ) / 13129379383⟩
def lmout_s08_579 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (709 : ℚ) / 10000, (71 : ℚ) / 1000, 4, (1 : ℚ) / 13972104341⟩
def lmout_s08_580 : LagrangeMoutCert := ⟨(1500000000 : ℚ), (703 : ℚ) / 10000, (44 : ℚ) / 625, 4, (1 : ℚ) / 14806313704⟩
def lmout_s08_581 : LagrangeMoutCert := ⟨(1600000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 15632664965⟩
def lmout_s08_582 : LagrangeMoutCert := ⟨(1700000000 : ℚ), (173 : ℚ) / 2500, (693 : ℚ) / 10000, 4, (1 : ℚ) / 16452788871⟩
def lmout_s08_583 : LagrangeMoutCert := ⟨(1800000000 : ℚ), (43 : ℚ) / 625, (689 : ℚ) / 10000, 4, (1 : ℚ) / 17265315722⟩
def lmout_s08_584 : LagrangeMoutCert := ⟨(1900000000 : ℚ), (683 : ℚ) / 10000, (171 : ℚ) / 2500, 4, (1 : ℚ) / 18072429628⟩
def lmout_s08_585 : LagrangeMoutCert := ⟨(2000000000 : ℚ), (679 : ℚ) / 10000, (17 : ℚ) / 250, 4, (1 : ℚ) / 18873661750⟩
def lmout_s08_586 : LagrangeMoutCert := ⟨(2100000000 : ℚ), (27 : ℚ) / 400, (169 : ℚ) / 2500, 4, (1 : ℚ) / 19669698166⟩
def lmout_s08_587 : LagrangeMoutCert := ⟨(2200000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 20460735362⟩
def lmout_s08_588 : LagrangeMoutCert := ⟨(2300000000 : ℚ), (667 : ℚ) / 10000, (167 : ℚ) / 2500, 4, (1 : ℚ) / 21247258604⟩
def lmout_s08_589 : LagrangeMoutCert := ⟨(2400000000 : ℚ), (83 : ℚ) / 1250, (133 : ℚ) / 2000, 4, (1 : ℚ) / 22028903584⟩
def lmout_s08_590 : LagrangeMoutCert := ⟨(2500000000 : ℚ), (33 : ℚ) / 500, (661 : ℚ) / 10000, 4, (1 : ℚ) / 22806978740⟩
def lmout_s08_591 : LagrangeMoutCert := ⟨(2600000000 : ℚ), (657 : ℚ) / 10000, (329 : ℚ) / 5000, 4, (1 : ℚ) / 23580318666⟩
def lmout_s08_592 : LagrangeMoutCert := ⟨(2700000000 : ℚ), (327 : ℚ) / 5000, (131 : ℚ) / 2000, 4, (1 : ℚ) / 24350023367⟩
def lmout_s08_593 : LagrangeMoutCert := ⟨(2800000000 : ℚ), (651 : ℚ) / 10000, (163 : ℚ) / 2500, 4, (1 : ℚ) / 25116209466⟩
def lmout_s08_594 : LagrangeMoutCert := ⟨(2900000000 : ℚ), (81 : ℚ) / 1250, (649 : ℚ) / 10000, 4, (1 : ℚ) / 25879123692⟩
def lmout_s08_595 : LagrangeMoutCert := ⟨(3000000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 26637838755⟩
def lmout_s08_596 : LagrangeMoutCert := ⟨(3100000000 : ℚ), (643 : ℚ) / 10000, (161 : ℚ) / 2500, 4, (1 : ℚ) / 27393977318⟩
def lmout_s08_597 : LagrangeMoutCert := ⟨(3200000000 : ℚ), (8 : ℚ) / 125, (641 : ℚ) / 10000, 4, (1 : ℚ) / 28147855613⟩
def lmout_s08_598 : LagrangeMoutCert := ⟨(3300000000 : ℚ), (319 : ℚ) / 5000, (639 : ℚ) / 10000, 4, (1 : ℚ) / 28897003788⟩
def lmout_s08_599 : LagrangeMoutCert := ⟨(3400000000 : ℚ), (159 : ℚ) / 2500, (637 : ℚ) / 10000, 4, (1 : ℚ) / 29643958739⟩
def lmout_s08_600 : LagrangeMoutCert := ⟨(3500000000 : ℚ), (633 : ℚ) / 10000, (317 : ℚ) / 5000, 4, (1 : ℚ) / 30389347692⟩
def lmout_s08_601 : LagrangeMoutCert := ⟨(3600000000 : ℚ), (631 : ℚ) / 10000, (79 : ℚ) / 1250, 4, (1 : ℚ) / 31130612595⟩
def lmout_s08_602 : LagrangeMoutCert := ⟨(3700000000 : ℚ), (629 : ℚ) / 10000, (63 : ℚ) / 1000, 4, (1 : ℚ) / 31869559527⟩
def lmout_s08_603 : LagrangeMoutCert := ⟨(3800000000 : ℚ), (627 : ℚ) / 10000, (157 : ℚ) / 2500, 4, (1 : ℚ) / 32606170661⟩
def lmout_s08_604 : LagrangeMoutCert := ⟨(3900000000 : ℚ), (1 : ℚ) / 16, (313 : ℚ) / 5000, 4, (1 : ℚ) / 33340472863⟩
def lmout_s08_605 : LagrangeMoutCert := ⟨(4000000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 34072536370⟩
def lmout_s08_606 : LagrangeMoutCert := ⟨(4100000000 : ℚ), (621 : ℚ) / 10000, (311 : ℚ) / 5000, 4, (1 : ℚ) / 34802473414⟩
def lmout_s08_607 : LagrangeMoutCert := ⟨(4200000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 35530436780⟩
def lmout_s08_608 : LagrangeMoutCert := ⟨(4300000000 : ℚ), (617 : ℚ) / 10000, (309 : ℚ) / 5000, 4, (1 : ℚ) / 36256618340⟩
def lmout_s08_609 : LagrangeMoutCert := ⟨(4400000000 : ℚ), (77 : ℚ) / 1250, (617 : ℚ) / 10000, 4, (1 : ℚ) / 36978408647⟩
def lmout_s08_610 : LagrangeMoutCert := ⟨(4500000000 : ℚ), (307 : ℚ) / 5000, (123 : ℚ) / 2000, 4, (1 : ℚ) / 37700075936⟩
def lmout_s08_611 : LagrangeMoutCert := ⟨(4600000000 : ℚ), (153 : ℚ) / 2500, (613 : ℚ) / 10000, 4, (1 : ℚ) / 38420443876⟩
def lmout_s08_612 : LagrangeMoutCert := ⟨(4700000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 39136785194⟩
def lmout_s08_613 : LagrangeMoutCert := ⟨(4800000000 : ℚ), (609 : ℚ) / 10000, (61 : ℚ) / 1000, 4, (1 : ℚ) / 39853065345⟩
def lmout_s08_614 : LagrangeMoutCert := ⟨(4900000000 : ℚ), (38 : ℚ) / 625, (609 : ℚ) / 10000, 4, (1 : ℚ) / 40566435920⟩
def lmout_s08_615 : LagrangeMoutCert := ⟨(5000000000 : ℚ), (303 : ℚ) / 5000, (607 : ℚ) / 10000, 4, (1 : ℚ) / 41278993629⟩
def lmout_s08_616 : LagrangeMoutCert := ⟨(5100000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 41989047913⟩
def lmout_s08_617 : LagrangeMoutCert := ⟨(5200000000 : ℚ), (603 : ℚ) / 10000, (151 : ℚ) / 2500, 4, (1 : ℚ) / 42698430636⟩
def lmout_s08_618 : LagrangeMoutCert := ⟨(5300000000 : ℚ), (301 : ℚ) / 5000, (603 : ℚ) / 10000, 4, (1 : ℚ) / 43404956745⟩
def lmout_s08_619 : LagrangeMoutCert := ⟨(5400000000 : ℚ), (3 : ℚ) / 50, (601 : ℚ) / 10000, 4, (1 : ℚ) / 44111883763⟩
def lmout_s08_620 : LagrangeMoutCert := ⟨(5500000000 : ℚ), (599 : ℚ) / 10000, (3 : ℚ) / 50, 4, (1 : ℚ) / 44814798239⟩
def lmout_s08_621 : LagrangeMoutCert := ⟨(5600000000 : ℚ), (299 : ℚ) / 5000, (599 : ℚ) / 10000, 4, (1 : ℚ) / 45517050247⟩
def lmout_s08_622 : LagrangeMoutCert := ⟨(5700000000 : ℚ), (149 : ℚ) / 2500, (597 : ℚ) / 10000, 4, (1 : ℚ) / 46219492159⟩
def lmout_s08_623 : LagrangeMoutCert := ⟨(5800000000 : ℚ), (119 : ℚ) / 2000, (149 : ℚ) / 2500, 4, (1 : ℚ) / 46918063755⟩
def lmout_s08_624 : LagrangeMoutCert := ⟨(5900000000 : ℚ), (297 : ℚ) / 5000, (119 : ℚ) / 2000, 4, (1 : ℚ) / 47615779589⟩
def lmout_s08_625 : LagrangeMoutCert := ⟨(6000000000 : ℚ), (593 : ℚ) / 10000, (297 : ℚ) / 5000, 4, (1 : ℚ) / 48312561815⟩
def lmout_s08_626 : LagrangeMoutCert := ⟨(6100000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 49009519434⟩
def lmout_s08_627 : LagrangeMoutCert := ⟨(6200000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 49702762868⟩
def lmout_s08_628 : LagrangeMoutCert := ⟨(6300000000 : ℚ), (589 : ℚ) / 10000, (59 : ℚ) / 1000, 4, (1 : ℚ) / 50394999317⟩
def lmout_s08_629 : LagrangeMoutCert := ⟨(6400000000 : ℚ), (147 : ℚ) / 2500, (589 : ℚ) / 10000, 4, (1 : ℚ) / 51086184279⟩
def lmout_s08_630 : LagrangeMoutCert := ⟨(6500000000 : ℚ), (587 : ℚ) / 10000, (147 : ℚ) / 2500, 4, (1 : ℚ) / 51776280370⟩
def lmout_s08_631 : LagrangeMoutCert := ⟨(6600000000 : ℚ), (293 : ℚ) / 5000, (587 : ℚ) / 10000, 4, (1 : ℚ) / 52465257246⟩
def lmout_s08_632 : LagrangeMoutCert := ⟨(6700000000 : ℚ), (73 : ℚ) / 1250, (117 : ℚ) / 2000, 4, (1 : ℚ) / 53155931054⟩
def lmout_s08_633 : LagrangeMoutCert := ⟨(6800000000 : ℚ), (583 : ℚ) / 10000, (73 : ℚ) / 1250, 4, (1 : ℚ) / 53842037604⟩
def lmout_s08_634 : LagrangeMoutCert := ⟨(6900000000 : ℚ), (291 : ℚ) / 5000, (583 : ℚ) / 10000, 4, (1 : ℚ) / 54527110944⟩
def lmout_s08_635 : LagrangeMoutCert := ⟨(7000000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 55211151039⟩
def lmout_s08_636 : LagrangeMoutCert := ⟨(7100000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 55894164333⟩
def lmout_s08_637 : LagrangeMoutCert := ⟨(7200000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 56576163651⟩
def lmout_s08_638 : LagrangeMoutCert := ⟨(7300000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 57257168094⟩
def lmout_s08_639 : LagrangeMoutCert := ⟨(7400000000 : ℚ), (577 : ℚ) / 10000, (289 : ℚ) / 5000, 4, (1 : ℚ) / 57937202934⟩
def lmout_s08_640 : LagrangeMoutCert := ⟨(7500000000 : ℚ), (36 : ℚ) / 625, (577 : ℚ) / 10000, 4, (1 : ℚ) / 58616299501⟩
def lmout_s08_641 : LagrangeMoutCert := ⟨(7600000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 59294495076⟩
def lmout_s08_642 : LagrangeMoutCert := ⟨(7700000000 : ℚ), (287 : ℚ) / 5000, (23 : ℚ) / 400, 4, (1 : ℚ) / 59971832779⟩
def lmout_s08_643 : LagrangeMoutCert := ⟨(7800000000 : ℚ), (287 : ℚ) / 5000, (23 : ℚ) / 400, 4, (1 : ℚ) / 60643870263⟩
def lmout_s08_644 : LagrangeMoutCert := ⟨(7900000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 61318577661⟩
def lmout_s08_645 : LagrangeMoutCert := ⟨(8000000000 : ℚ), (143 : ℚ) / 2500, (573 : ℚ) / 10000, 4, (1 : ℚ) / 61992428396⟩
def lmout_s08_646 : LagrangeMoutCert := ⟨(8100000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 62665485992⟩
def lmout_s08_647 : LagrangeMoutCert := ⟨(8200000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 63337819322⟩
def lmout_s08_648 : LagrangeMoutCert := ⟨(8300000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 64009502488⟩
def lmout_s08_649 : LagrangeMoutCert := ⟨(8400000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 64680614711⟩
def lmout_s08_650 : LagrangeMoutCert := ⟨(8500000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 65347058950⟩
def lmout_s08_651 : LagrangeMoutCert := ⟨(8600000000 : ℚ), (567 : ℚ) / 10000, (71 : ℚ) / 1250, 4, (1 : ℚ) / 66015184535⟩
def lmout_s08_652 : LagrangeMoutCert := ⟨(8700000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 66682832385⟩
def lmout_s08_653 : LagrangeMoutCert := ⟨(8800000000 : ℚ), (113 : ℚ) / 2000, (283 : ℚ) / 5000, 4, (1 : ℚ) / 67350099765⟩
def lmout_s08_654 : LagrangeMoutCert := ⟨(8900000000 : ℚ), (141 : ℚ) / 2500, (113 : ℚ) / 2000, 4, (1 : ℚ) / 68017088547⟩
def lmout_s08_655 : LagrangeMoutCert := ⟨(9000000000 : ℚ), (141 : ℚ) / 2500, (113 : ℚ) / 2000, 4, (1 : ℚ) / 68679451983⟩
def lmout_s08_656 : LagrangeMoutCert := ⟨(9100000000 : ℚ), (563 : ℚ) / 10000, (141 : ℚ) / 2500, 4, (1 : ℚ) / 69343351622⟩
def lmout_s08_657 : LagrangeMoutCert := ⟨(9200000000 : ℚ), (281 : ℚ) / 5000, (563 : ℚ) / 10000, 4, (1 : ℚ) / 70007124181⟩
def lmout_s08_658 : LagrangeMoutCert := ⟨(9300000000 : ℚ), (561 : ℚ) / 10000, (281 : ℚ) / 5000, 4, (1 : ℚ) / 70670887912⟩
def lmout_s08_659 : LagrangeMoutCert := ⟨(9400000000 : ℚ), (7 : ℚ) / 125, (561 : ℚ) / 10000, 4, (1 : ℚ) / 71334765186⟩
def lmout_s08_660 : LagrangeMoutCert := ⟨(9500000000 : ℚ), (7 : ℚ) / 125, (561 : ℚ) / 10000, 4, (1 : ℚ) / 71991061205⟩
def lmout_s08_661 : LagrangeMoutCert := ⟨(9600000000 : ℚ), (559 : ℚ) / 10000, (7 : ℚ) / 125, 4, (1 : ℚ) / 72651904700⟩
def lmout_s08_662 : LagrangeMoutCert := ⟨(9700000000 : ℚ), (279 : ℚ) / 5000, (559 : ℚ) / 10000, 4, (1 : ℚ) / 73313066694⟩
def lmout_s08_663 : LagrangeMoutCert := ⟨(9800000000 : ℚ), (279 : ℚ) / 5000, (559 : ℚ) / 10000, 4, (1 : ℚ) / 73968570746⟩
def lmout_s08_664 : LagrangeMoutCert := ⟨(9900000000 : ℚ), (557 : ℚ) / 10000, (279 : ℚ) / 5000, 4, (1 : ℚ) / 74626701894⟩
def lmout_s08_665 : LagrangeMoutCert := ⟨(10000000000 : ℚ), (139 : ℚ) / 2500, (557 : ℚ) / 10000, 4, (1 : ℚ) / 75285385081⟩
def lmout_s08_666 : LagrangeMoutCert := ⟨(11000000000 : ℚ), (11 : ℚ) / 200, (551 : ℚ) / 10000, 4, (1 : ℚ) / 81813966371⟩
def lmout_s08_667 : LagrangeMoutCert := ⟨(12000000000 : ℚ), (34 : ℚ) / 625, (109 : ℚ) / 2000, 4, (1 : ℚ) / 88279887383⟩
def lmout_s08_668 : LagrangeMoutCert := ⟨(13000000000 : ℚ), (269 : ℚ) / 5000, (539 : ℚ) / 10000, 4, (1 : ℚ) / 94692686839⟩
def lmout_s08_669 : LagrangeMoutCert := ⟨(14000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 101041451116⟩
def lmout_s08_670 : LagrangeMoutCert := ⟨(15000000000 : ℚ), (529 : ℚ) / 10000, (53 : ℚ) / 1000, 4, (1 : ℚ) / 107348350716⟩
def lmout_s08_671 : LagrangeMoutCert := ⟨(16000000000 : ℚ), (21 : ℚ) / 400, (263 : ℚ) / 5000, 4, (1 : ℚ) / 113608731331⟩
def lmout_s08_672 : LagrangeMoutCert := ⟨(17000000000 : ℚ), (521 : ℚ) / 10000, (261 : ℚ) / 5000, 4, (1 : ℚ) / 119829293054⟩
def lmout_s08_673 : LagrangeMoutCert := ⟨(18000000000 : ℚ), (517 : ℚ) / 10000, (259 : ℚ) / 5000, 4, (1 : ℚ) / 126014440898⟩
def lmout_s08_674 : LagrangeMoutCert := ⟨(19000000000 : ℚ), (257 : ℚ) / 5000, (103 : ℚ) / 2000, 4, (1 : ℚ) / 132157397654⟩
def lmout_s08_675 : LagrangeMoutCert := ⟨(20000000000 : ℚ), (51 : ℚ) / 1000, (511 : ℚ) / 10000, 4, (1 : ℚ) / 138280192430⟩
def lmout_s08_676 : LagrangeMoutCert := ⟨(21000000000 : ℚ), (507 : ℚ) / 10000, (127 : ℚ) / 2500, 4, (1 : ℚ) / 144360610814⟩
def lmout_s08_677 : LagrangeMoutCert := ⟨(22000000000 : ℚ), (63 : ℚ) / 1250, (101 : ℚ) / 2000, 4, (1 : ℚ) / 150415410147⟩
def lmout_s08_678 : LagrangeMoutCert := ⟨(23000000000 : ℚ), (251 : ℚ) / 5000, (503 : ℚ) / 10000, 4, (1 : ℚ) / 156428651803⟩
def lmout_s08_679 : LagrangeMoutCert := ⟨(24000000000 : ℚ), (499 : ℚ) / 10000, (1 : ℚ) / 20, 4, (1 : ℚ) / 162429449470⟩
def lmout_s08_680 : LagrangeMoutCert := ⟨(25000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 168399417707⟩
def lmout_s08_681 : LagrangeMoutCert := ⟨(26000000000 : ℚ), (247 : ℚ) / 5000, (99 : ℚ) / 2000, 4, (1 : ℚ) / 174352551898⟩
def lmout_s08_682 : LagrangeMoutCert := ⟨(27000000000 : ℚ), (123 : ℚ) / 2500, (493 : ℚ) / 10000, 4, (1 : ℚ) / 180274588064⟩
def lmout_s08_683 : LagrangeMoutCert := ⟨(28000000000 : ℚ), (49 : ℚ) / 1000, (491 : ℚ) / 10000, 4, (1 : ℚ) / 186178258044⟩
def lmout_s08_684 : LagrangeMoutCert := ⟨(29000000000 : ℚ), (487 : ℚ) / 10000, (61 : ℚ) / 1250, 4, (1 : ℚ) / 192077467913⟩
def lmout_s08_685 : LagrangeMoutCert := ⟨(30000000000 : ℚ), (97 : ℚ) / 2000, (243 : ℚ) / 5000, 4, (1 : ℚ) / 197939808667⟩
def lmout_s08_686 : LagrangeMoutCert := ⟨(31000000000 : ℚ), (483 : ℚ) / 10000, (121 : ℚ) / 2500, 4, (1 : ℚ) / 203785847618⟩
def lmout_s08_687 : LagrangeMoutCert := ⟨(32000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 209595346064⟩
def lmout_s08_688 : LagrangeMoutCert := ⟨(33000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 215403482781⟩
def lmout_s08_689 : LagrangeMoutCert := ⟨(34000000000 : ℚ), (239 : ℚ) / 5000, (479 : ℚ) / 10000, 4, (1 : ℚ) / 221197007189⟩
def lmout_s08_690 : LagrangeMoutCert := ⟨(35000000000 : ℚ), (119 : ℚ) / 2500, (477 : ℚ) / 10000, 4, (1 : ℚ) / 226979021238⟩
def lmout_s08_691 : LagrangeMoutCert := ⟨(36000000000 : ℚ), (19 : ℚ) / 400, (119 : ℚ) / 2500, 4, (1 : ℚ) / 232727703044⟩
def lmout_s08_692 : LagrangeMoutCert := ⟨(37000000000 : ℚ), (473 : ℚ) / 10000, (237 : ℚ) / 5000, 4, (1 : ℚ) / 238474083123⟩
def lmout_s08_693 : LagrangeMoutCert := ⟨(38000000000 : ℚ), (471 : ℚ) / 10000, (59 : ℚ) / 1250, 4, (1 : ℚ) / 244217510577⟩
def lmout_s08_694 : LagrangeMoutCert := ⟨(39000000000 : ℚ), (47 : ℚ) / 1000, (471 : ℚ) / 10000, 4, (1 : ℚ) / 249915283226⟩
def lmout_s08_695 : LagrangeMoutCert := ⟨(40000000000 : ℚ), (117 : ℚ) / 2500, (469 : ℚ) / 10000, 4, (1 : ℚ) / 255633231275⟩
def lmout_s08_696 : LagrangeMoutCert := ⟨(41000000000 : ℚ), (467 : ℚ) / 10000, (117 : ℚ) / 2500, 4, (1 : ℚ) / 261303884018⟩
def lmout_s08_697 : LagrangeMoutCert := ⟨(42000000000 : ℚ), (233 : ℚ) / 5000, (467 : ℚ) / 10000, 4, (1 : ℚ) / 266973390614⟩
def lmout_s08_698 : LagrangeMoutCert := ⟨(43000000000 : ℚ), (29 : ℚ) / 625, (93 : ℚ) / 2000, 4, (1 : ℚ) / 272646491976⟩
def lmout_s08_699 : LagrangeMoutCert := ⟨(44000000000 : ℚ), (463 : ℚ) / 10000, (29 : ℚ) / 625, 4, (1 : ℚ) / 278284811268⟩
def lmout_s08_700 : LagrangeMoutCert := ⟨(45000000000 : ℚ), (231 : ℚ) / 5000, (463 : ℚ) / 10000, 4, (1 : ℚ) / 283918312337⟩
def lmout_s08_701 : LagrangeMoutCert := ⟨(46000000000 : ℚ), (23 : ℚ) / 500, (461 : ℚ) / 10000, 4, (1 : ℚ) / 289563056292⟩
def lmout_s08_702 : LagrangeMoutCert := ⟨(47000000000 : ℚ), (459 : ℚ) / 10000, (23 : ℚ) / 500, 4, (1 : ℚ) / 295165517988⟩
def lmout_s08_703 : LagrangeMoutCert := ⟨(48000000000 : ℚ), (229 : ℚ) / 5000, (459 : ℚ) / 10000, 4, (1 : ℚ) / 300761163370⟩
def lmout_s08_704 : LagrangeMoutCert := ⟨(49000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 306349176059⟩
def lmout_s08_705 : LagrangeMoutCert := ⟨(50000000000 : ℚ), (57 : ℚ) / 1250, (457 : ℚ) / 10000, 4, (1 : ℚ) / 311928865470⟩
def lmout_s08_706 : LagrangeMoutCert := ⟨(51000000000 : ℚ), (91 : ℚ) / 2000, (57 : ℚ) / 1250, 4, (1 : ℚ) / 317499665646⟩
def lmout_s08_707 : LagrangeMoutCert := ⟨(52000000000 : ℚ), (453 : ℚ) / 10000, (227 : ℚ) / 5000, 4, (1 : ℚ) / 323085618778⟩
def lmout_s08_708 : LagrangeMoutCert := ⟨(53000000000 : ℚ), (113 : ℚ) / 2500, (453 : ℚ) / 10000, 4, (1 : ℚ) / 328631518148⟩
def lmout_s08_709 : LagrangeMoutCert := ⟨(54000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 334169384533⟩
def lmout_s08_710 : LagrangeMoutCert := ⟨(55000000000 : ℚ), (9 : ℚ) / 200, (451 : ℚ) / 10000, 4, (1 : ℚ) / 339699187931⟩
def lmout_s08_711 : LagrangeMoutCert := ⟨(56000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 345221011518⟩
def lmout_s08_712 : LagrangeMoutCert := ⟨(57000000000 : ℚ), (28 : ℚ) / 625, (449 : ℚ) / 10000, 4, (1 : ℚ) / 350735049511⟩
def lmout_s08_713 : LagrangeMoutCert := ⟨(58000000000 : ℚ), (447 : ℚ) / 10000, (28 : ℚ) / 625, 4, (1 : ℚ) / 356241604929⟩
def lmout_s08_714 : LagrangeMoutCert := ⟨(59000000000 : ℚ), (223 : ℚ) / 5000, (447 : ℚ) / 10000, 4, (1 : ℚ) / 361741087281⟩
def lmout_s08_715 : LagrangeMoutCert := ⟨(60000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 367234010188⟩
def lmout_s08_716 : LagrangeMoutCert := ⟨(61000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 372680033079⟩
def lmout_s08_717 : LagrangeMoutCert := ⟨(62000000000 : ℚ), (111 : ℚ) / 2500, (89 : ℚ) / 2000, 4, (1 : ℚ) / 378149603688⟩
def lmout_s08_718 : LagrangeMoutCert := ⟨(63000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 383612544839⟩
def lmout_s08_719 : LagrangeMoutCert := ⟨(64000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 389069729848⟩
def lmout_s08_720 : LagrangeMoutCert := ⟨(65000000000 : ℚ), (441 : ℚ) / 10000, (221 : ℚ) / 5000, 4, (1 : ℚ) / 394522125649⟩
def lmout_s08_721 : LagrangeMoutCert := ⟨(66000000000 : ℚ), (11 : ℚ) / 250, (441 : ℚ) / 10000, 4, (1 : ℚ) / 399970790216⟩
def lmout_s08_722 : LagrangeMoutCert := ⟨(67000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 405416870007⟩
def lmout_s08_723 : LagrangeMoutCert := ⟨(68000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 410809439247⟩
def lmout_s08_724 : LagrangeMoutCert := ⟨(69000000000 : ℚ), (219 : ℚ) / 5000, (439 : ℚ) / 10000, 4, (1 : ℚ) / 416227670014⟩
def lmout_s08_725 : LagrangeMoutCert := ⟨(70000000000 : ℚ), (437 : ℚ) / 10000, (219 : ℚ) / 5000, 4, (1 : ℚ) / 421644844148⟩
def lmout_s08_726 : LagrangeMoutCert := ⟨(71000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 427062416370⟩
def lmout_s08_727 : LagrangeMoutCert := ⟨(72000000000 : ℚ), (87 : ℚ) / 2000, (109 : ℚ) / 2500, 4, (1 : ℚ) / 432481918922⟩
def lmout_s08_728 : LagrangeMoutCert := ⟨(73000000000 : ℚ), (87 : ℚ) / 2000, (109 : ℚ) / 2500, 4, (1 : ℚ) / 437827862704⟩
def lmout_s08_729 : LagrangeMoutCert := ⟨(74000000000 : ℚ), (217 : ℚ) / 5000, (87 : ℚ) / 2000, 4, (1 : ℚ) / 443219109133⟩
def lmout_s08_730 : LagrangeMoutCert := ⟨(75000000000 : ℚ), (433 : ℚ) / 10000, (217 : ℚ) / 5000, 4, (1 : ℚ) / 448614800119⟩
def lmout_s08_731 : LagrangeMoutCert := ⟨(76000000000 : ℚ), (433 : ℚ) / 10000, (217 : ℚ) / 5000, 4, (1 : ℚ) / 453959281939⟩
def lmout_s08_732 : LagrangeMoutCert := ⟨(77000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 459326391734⟩
def lmout_s08_733 : LagrangeMoutCert := ⟨(78000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 464700978692⟩
def lmout_s08_734 : LagrangeMoutCert := ⟨(79000000000 : ℚ), (43 : ℚ) / 1000, (431 : ℚ) / 10000, 4, (1 : ℚ) / 470085030358⟩
def lmout_s08_735 : LagrangeMoutCert := ⟨(80000000000 : ℚ), (43 : ℚ) / 1000, (431 : ℚ) / 10000, 4, (1 : ℚ) / 475382147904⟩
def lmout_s08_736 : LagrangeMoutCert := ⟨(81000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 480739610671⟩
def lmout_s08_737 : LagrangeMoutCert := ⟨(82000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 486110228520⟩
def lmout_s08_738 : LagrangeMoutCert := ⟨(83000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 491387324085⟩
def lmout_s08_739 : LagrangeMoutCert := ⟨(84000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 496732852059⟩
def lmout_s08_740 : LagrangeMoutCert := ⟨(85000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 502025262618⟩
def lmout_s08_741 : LagrangeMoutCert := ⟨(86000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 507345809638⟩
def lmout_s08_742 : LagrangeMoutCert := ⟨(87000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 512685736499⟩
def lmout_s08_743 : LagrangeMoutCert := ⟨(88000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 517946749995⟩
def lmout_s08_744 : LagrangeMoutCert := ⟨(89000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 523264306604⟩
def lmout_s08_745 : LagrangeMoutCert := ⟨(90000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 528533626755⟩
def lmout_s08_746 : LagrangeMoutCert := ⟨(91000000000 : ℚ), (423 : ℚ) / 10000, (53 : ℚ) / 1250, 4, (1 : ℚ) / 533829570922⟩
def lmout_s08_747 : LagrangeMoutCert := ⟨(92000000000 : ℚ), (211 : ℚ) / 5000, (423 : ℚ) / 10000, 4, (1 : ℚ) / 539152193029⟩
def lmout_s08_748 : LagrangeMoutCert := ⟨(93000000000 : ℚ), (211 : ℚ) / 5000, (423 : ℚ) / 10000, 4, (1 : ℚ) / 544380018615⟩
def lmout_s08_749 : LagrangeMoutCert := ⟨(94000000000 : ℚ), (421 : ℚ) / 10000, (211 : ℚ) / 5000, 4, (1 : ℚ) / 549684664519⟩
def lmout_s08_750 : LagrangeMoutCert := ⟨(96000000000 : ℚ), (21 : ℚ) / 500, (421 : ℚ) / 10000, 4, (1 : ℚ) / 560202464754⟩
def lmout_s08_751 : LagrangeMoutCert := ⟨(97000000000 : ℚ), (21 : ℚ) / 500, (421 : ℚ) / 10000, 4, (1 : ℚ) / 565431894065⟩
def lmout_s08_752 : LagrangeMoutCert := ⟨(98000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 570704886160⟩
def lmout_s08_753 : LagrangeMoutCert := ⟨(99000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 575931762425⟩
def lmout_s08_754 : LagrangeMoutCert := ⟨(100000000000 : ℚ), (209 : ℚ) / 5000, (419 : ℚ) / 10000, 4, (1 : ℚ) / 581191503206⟩
def lmout_s08_755 : LagrangeMoutCert := ⟨(110000000000 : ℚ), (413 : ℚ) / 10000, (207 : ℚ) / 5000, 4, (1 : ℚ) / 633391748957⟩
def lmout_s08_756 : LagrangeMoutCert := ⟨(120000000000 : ℚ), (409 : ℚ) / 10000, (41 : ℚ) / 1000, 4, (1 : ℚ) / 685153109010⟩
def lmout_s08_757 : LagrangeMoutCert := ⟨(130000000000 : ℚ), (81 : ℚ) / 2000, (203 : ℚ) / 5000, 4, (1 : ℚ) / 736578315101⟩
def lmout_s08_758 : LagrangeMoutCert := ⟨(140000000000 : ℚ), (401 : ℚ) / 10000, (201 : ℚ) / 5000, 4, (1 : ℚ) / 787688353672⟩
def lmout_s08_759 : LagrangeMoutCert := ⟨(150000000000 : ℚ), (199 : ℚ) / 5000, (399 : ℚ) / 10000, 4, (1 : ℚ) / 838471532784⟩
def lmout_s08_760 : LagrangeMoutCert := ⟨(160000000000 : ℚ), (197 : ℚ) / 5000, (79 : ℚ) / 2000, 4, (1 : ℚ) / 889071614090⟩
def lmout_s08_761 : LagrangeMoutCert := ⟨(170000000000 : ℚ), (391 : ℚ) / 10000, (49 : ℚ) / 1250, 4, (1 : ℚ) / 939349016136⟩
def lmout_s08_762 : LagrangeMoutCert := ⟨(180000000000 : ℚ), (389 : ℚ) / 10000, (39 : ℚ) / 1000, 4, (1 : ℚ) / 989269517525⟩
def lmout_s08_763 : LagrangeMoutCert := ⟨(190000000000 : ℚ), (193 : ℚ) / 5000, (387 : ℚ) / 10000, 4, (1 : ℚ) / 1039097558701⟩
def lmout_s08_764 : LagrangeMoutCert := ⟨(200000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 1088658099344⟩
def lmout_s08_765 : LagrangeMoutCert := ⟨(210000000000 : ℚ), (381 : ℚ) / 10000, (191 : ℚ) / 5000, 4, (1 : ℚ) / 1138134167710⟩
def lmout_s08_766 : LagrangeMoutCert := ⟨(220000000000 : ℚ), (379 : ℚ) / 10000, (19 : ℚ) / 500, 4, (1 : ℚ) / 1187296739293⟩
def lmout_s08_767 : LagrangeMoutCert := ⟨(230000000000 : ℚ), (377 : ℚ) / 10000, (189 : ℚ) / 5000, 4, (1 : ℚ) / 1236313096420⟩
def lmout_s08_768 : LagrangeMoutCert := ⟨(240000000000 : ℚ), (3 : ℚ) / 80, (47 : ℚ) / 1250, 4, (1 : ℚ) / 1285180358890⟩
def lmout_s08_769 : LagrangeMoutCert := ⟨(250000000000 : ℚ), (373 : ℚ) / 10000, (187 : ℚ) / 5000, 4, (1 : ℚ) / 1333909285397⟩
def lmout_s08_770 : LagrangeMoutCert := ⟨(260000000000 : ℚ), (371 : ℚ) / 10000, (93 : ℚ) / 2500, 4, (1 : ℚ) / 1382523635391⟩
def lmout_s08_771 : LagrangeMoutCert := ⟨(270000000000 : ℚ), (37 : ℚ) / 1000, (371 : ℚ) / 10000, 4, (1 : ℚ) / 1430824652802⟩
def lmout_s08_772 : LagrangeMoutCert := ⟨(280000000000 : ℚ), (23 : ℚ) / 625, (369 : ℚ) / 10000, 4, (1 : ℚ) / 1479108404439⟩
def lmout_s08_773 : LagrangeMoutCert := ⟨(290000000000 : ℚ), (183 : ℚ) / 5000, (367 : ℚ) / 10000, 4, (1 : ℚ) / 1527360040077⟩
def lmout_s08_774 : LagrangeMoutCert := ⟨(300000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 1575249728108⟩
def lmout_s08_775 : LagrangeMoutCert := ⟨(310000000000 : ℚ), (363 : ℚ) / 10000, (91 : ℚ) / 2500, 4, (1 : ℚ) / 1623266052789⟩
def lmout_s08_776 : LagrangeMoutCert := ⟨(320000000000 : ℚ), (181 : ℚ) / 5000, (363 : ℚ) / 10000, 4, (1 : ℚ) / 1670925182969⟩
def lmout_s08_777 : LagrangeMoutCert := ⟨(330000000000 : ℚ), (9 : ℚ) / 250, (361 : ℚ) / 10000, 4, (1 : ℚ) / 1718812753446⟩
def lmout_s08_778 : LagrangeMoutCert := ⟨(340000000000 : ℚ), (359 : ℚ) / 10000, (9 : ℚ) / 250, 4, (1 : ℚ) / 1766211330905⟩
def lmout_s08_779 : LagrangeMoutCert := ⟨(350000000000 : ℚ), (179 : ℚ) / 5000, (359 : ℚ) / 10000, 4, (1 : ℚ) / 1813591207919⟩
def lmout_s08_780 : LagrangeMoutCert := ⟨(360000000000 : ℚ), (357 : ℚ) / 10000, (179 : ℚ) / 5000, 4, (1 : ℚ) / 1860933702727⟩
def lmout_s08_781 : LagrangeMoutCert := ⟨(370000000000 : ℚ), (71 : ℚ) / 2000, (89 : ℚ) / 2500, 4, (1 : ℚ) / 1908388721033⟩
def lmout_s08_782 : LagrangeMoutCert := ⟨(380000000000 : ℚ), (177 : ℚ) / 5000, (71 : ℚ) / 2000, 4, (1 : ℚ) / 1955454174093⟩
def lmout_s08_783 : LagrangeMoutCert := ⟨(400000000000 : ℚ), (22 : ℚ) / 625, (353 : ℚ) / 10000, 4, (1 : ℚ) / 2049404871838⟩
def lmout_s08_784 : LagrangeMoutCert := ⟨(430000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 2189791663530⟩
def lmout_s08_785 : LagrangeMoutCert := ⟨(440000000000 : ℚ), (87 : ℚ) / 2500, (349 : ℚ) / 10000, 4, (1 : ℚ) / 2236434949400⟩
def lmout_s08_786 : LagrangeMoutCert := ⟨(450000000000 : ℚ), (347 : ℚ) / 10000, (87 : ℚ) / 2500, 4, (1 : ℚ) / 2283004647320⟩
def lmout_s08_787 : LagrangeMoutCert := ⟨(460000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 2329505324870⟩
def lmout_s08_788 : LagrangeMoutCert := ⟨(470000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 2375943492996⟩
def lmout_s08_789 : LagrangeMoutCert := ⟨(480000000000 : ℚ), (43 : ℚ) / 1250, (69 : ℚ) / 2000, 4, (1 : ℚ) / 2422327550006⟩
def lmout_s08_790 : LagrangeMoutCert := ⟨(500000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 2514976016684⟩
def lmout_s08_791 : LagrangeMoutCert := ⟨(510000000000 : ℚ), (341 : ℚ) / 10000, (171 : ℚ) / 5000, 4, (1 : ℚ) / 2561266141808⟩
def lmout_s08_792 : LagrangeMoutCert := ⟨(520000000000 : ℚ), (341 : ℚ) / 10000, (171 : ℚ) / 5000, 4, (1 : ℚ) / 2606946856957⟩
def lmout_s08_793 : LagrangeMoutCert := ⟨(530000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 2652974951432⟩
def lmout_s08_794 : LagrangeMoutCert := ⟨(550000000000 : ℚ), (169 : ℚ) / 5000, (339 : ℚ) / 10000, 4, (1 : ℚ) / 2745046889802⟩
def lmout_s08_795 : LagrangeMoutCert := ⟨(560000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 2791131346007⟩
def lmout_s08_796 : LagrangeMoutCert := ⟨(580000000000 : ℚ), (21 : ℚ) / 625, (337 : ℚ) / 10000, 4, (1 : ℚ) / 2882218607579⟩
def lmout_s08_797 : LagrangeMoutCert := ⟨(590000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 2928102688123⟩
def lmout_s08_798 : LagrangeMoutCert := ⟨(600000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 2973385340377⟩
def lmout_s08_799 : LagrangeMoutCert := ⟨(630000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 3109886305956⟩
def lmout_s08_800 : LagrangeMoutCert := ⟨(640000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 3155342687514⟩
def lmout_s08_801 : LagrangeMoutCert := ⟨(650000000000 : ℚ), (331 : ℚ) / 10000, (83 : ℚ) / 2500, 4, (1 : ℚ) / 3200972015683⟩
def lmout_s08_802 : LagrangeMoutCert := ⟨(670000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 3291309679066⟩
def lmout_s08_803 : LagrangeMoutCert := ⟨(680000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 3336929169654⟩
def lmout_s08_804 : LagrangeMoutCert := ⟨(690000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 3381567294727⟩
def lmout_s08_805 : LagrangeMoutCert := ⟨(700000000000 : ℚ), (41 : ℚ) / 1250, (329 : ℚ) / 10000, 4, (1 : ℚ) / 3426978972180⟩
def lmout_s08_806 : LagrangeMoutCert := ⟨(710000000000 : ℚ), (41 : ℚ) / 1250, (329 : ℚ) / 10000, 4, (1 : ℚ) / 3471715887900⟩
def lmout_s08_807 : LagrangeMoutCert := ⟨(720000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 3516931451068⟩
def lmout_s08_808 : LagrangeMoutCert := ⟨(740000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 3606767381849⟩
def lmout_s08_809 : LagrangeMoutCert := ⟨(750000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 3652182363963⟩
def lmout_s08_810 : LagrangeMoutCert := ⟨(780000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 3786039348215⟩
def lmout_s08_811 : LagrangeMoutCert := ⟨(810000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 3920606525224⟩
def lmout_s08_812 : LagrangeMoutCert := ⟨(820000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 3964746359900⟩
def lmout_s08_813 : LagrangeMoutCert := ⟨(830000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 4009861565754⟩
def lmout_s08_814 : LagrangeMoutCert := ⟨(840000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 4053895008215⟩
def lmout_s08_815 : LagrangeMoutCert := ⟨(880000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 4231838932741⟩
def lmout_s08_816 : LagrangeMoutCert := ⟨(890000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 4276040236386⟩
def lmout_s08_817 : LagrangeMoutCert := ⟨(920000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4409440344385⟩
def lmout_s08_818 : LagrangeMoutCert := ⟨(940000000000 : ℚ), (79 : ℚ) / 2500, (317 : ℚ) / 10000, 4, (1 : ℚ) / 4498177176413⟩
def lmout_s08_819 : LagrangeMoutCert := ⟨(960000000000 : ℚ), (79 : ℚ) / 2500, (317 : ℚ) / 10000, 4, (1 : ℚ) / 4585716747225⟩
def lmout_s08_820 : LagrangeMoutCert := ⟨(970000000000 : ℚ), (63 : ℚ) / 2000, (79 : ℚ) / 2500, 4, (1 : ℚ) / 4630219323874⟩
def lmout_s08_821 : LagrangeMoutCert := ⟨(980000000000 : ℚ), (63 : ℚ) / 2000, (79 : ℚ) / 2500, 4, (1 : ℚ) / 4673933188419⟩
def lmout_s08_822 : LagrangeMoutCert := ⟨(990000000000 : ℚ), (157 : ℚ) / 5000, (63 : ℚ) / 2000, 4, (1 : ℚ) / 4718721978554⟩
def lmout_s08_823 : LagrangeMoutCert := ⟨(1000000000000 : ℚ), (157 : ℚ) / 5000, (63 : ℚ) / 2000, 4, (1 : ℚ) / 4762151645824⟩
def lmout_s08_824 : LagrangeMoutCert := ⟨(1100000000000 : ℚ), (31 : ℚ) / 1000, (311 : ℚ) / 10000, 4, (1 : ℚ) / 5201303924858⟩
def lmout_s08_825 : LagrangeMoutCert := ⟨(1200000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 5636845417610⟩
def lmout_s08_826 : LagrangeMoutCert := ⟨(1300000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 6070475845692⟩
def lmout_s08_827 : LagrangeMoutCert := ⟨(1400000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 6502302320786⟩
def lmout_s08_828 : LagrangeMoutCert := ⟨(1500000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 6931397566750⟩
def lmout_s08_829 : LagrangeMoutCert := ⟨(1600000000000 : ℚ), (37 : ℚ) / 1250, (297 : ℚ) / 10000, 4, (1 : ℚ) / 7359667332161⟩
def lmout_s08_830 : LagrangeMoutCert := ⟨(1700000000000 : ℚ), (147 : ℚ) / 5000, (59 : ℚ) / 2000, 4, (1 : ℚ) / 7785242515059⟩
def lmout_s08_831 : LagrangeMoutCert := ⟨(1800000000000 : ℚ), (73 : ℚ) / 2500, (293 : ℚ) / 10000, 4, (1 : ℚ) / 8209560725702⟩
def lmout_s08_832 : LagrangeMoutCert := ⟨(1900000000000 : ℚ), (29 : ℚ) / 1000, (291 : ℚ) / 10000, 4, (1 : ℚ) / 8632556332206⟩
def lmout_s08_833 : LagrangeMoutCert := ⟨(2000000000000 : ℚ), (18 : ℚ) / 625, (289 : ℚ) / 10000, 4, (1 : ℚ) / 9054418389937⟩
def lmout_s08_834 : LagrangeMoutCert := ⟨(2100000000000 : ℚ), (143 : ℚ) / 5000, (287 : ℚ) / 10000, 4, (1 : ℚ) / 9475575487937⟩
def lmout_s08_835 : LagrangeMoutCert := ⟨(2300000000000 : ℚ), (283 : ℚ) / 10000, (71 : ℚ) / 2500, 4, (1 : ℚ) / 10311690964240⟩
def lmout_s08_836 : LagrangeMoutCert := ⟨(2400000000000 : ℚ), (141 : ℚ) / 5000, (283 : ℚ) / 10000, 4, (1 : ℚ) / 10727819648087⟩
def lmout_s08_837 : LagrangeMoutCert := ⟨(2500000000000 : ℚ), (7 : ℚ) / 250, (281 : ℚ) / 10000, 4, (1 : ℚ) / 11144452875127⟩
def lmout_s08_838 : LagrangeMoutCert := ⟨(2600000000000 : ℚ), (279 : ℚ) / 10000, (7 : ℚ) / 250, 4, (1 : ℚ) / 11558202116083⟩
def lmout_s08_839 : LagrangeMoutCert := ⟨(2700000000000 : ℚ), (277 : ℚ) / 10000, (139 : ℚ) / 5000, 4, (1 : ℚ) / 11974879094532⟩
def lmout_s08_840 : LagrangeMoutCert := ⟨(2800000000000 : ℚ), (69 : ℚ) / 2500, (277 : ℚ) / 10000, 4, (1 : ℚ) / 12386133732930⟩
def lmout_s08_841 : LagrangeMoutCert := ⟨(2900000000000 : ℚ), (11 : ℚ) / 400, (69 : ℚ) / 2500, 4, (1 : ℚ) / 12797173108649⟩
def lmout_s08_842 : LagrangeMoutCert := ⟨(3000000000000 : ℚ), (137 : ℚ) / 5000, (11 : ℚ) / 400, 4, (1 : ℚ) / 13207809034442⟩
def lmout_s08_843 : LagrangeMoutCert := ⟨(3100000000000 : ℚ), (273 : ℚ) / 10000, (137 : ℚ) / 5000, 4, (1 : ℚ) / 13617896031944⟩
def lmout_s08_844 : LagrangeMoutCert := ⟨(3200000000000 : ℚ), (17 : ℚ) / 625, (273 : ℚ) / 10000, 4, (1 : ℚ) / 14027330813566⟩
def lmout_s08_845 : LagrangeMoutCert := ⟨(3300000000000 : ℚ), (271 : ℚ) / 10000, (17 : ℚ) / 625, 4, (1 : ℚ) / 14436051549099⟩
def lmout_s08_846 : LagrangeMoutCert := ⟨(3400000000000 : ℚ), (27 : ℚ) / 1000, (271 : ℚ) / 10000, 4, (1 : ℚ) / 14844036950305⟩
def lmout_s08_847 : LagrangeMoutCert := ⟨(3500000000000 : ℚ), (269 : ℚ) / 10000, (27 : ℚ) / 1000, 4, (1 : ℚ) / 15251305205535⟩
def lmout_s08_848 : LagrangeMoutCert := ⟨(3600000000000 : ℚ), (67 : ℚ) / 2500, (269 : ℚ) / 10000, 4, (1 : ℚ) / 15657912794893⟩
def lmout_s08_849 : LagrangeMoutCert := ⟨(3800000000000 : ℚ), (133 : ℚ) / 5000, (267 : ℚ) / 10000, 4, (1 : ℚ) / 16469555637919⟩
def lmout_s08_850 : LagrangeMoutCert := ⟨(3900000000000 : ℚ), (53 : ℚ) / 2000, (133 : ℚ) / 5000, 4, (1 : ℚ) / 16874883535610⟩
def lmout_s08_851 : LagrangeMoutCert := ⟨(4000000000000 : ℚ), (33 : ℚ) / 1250, (53 : ℚ) / 2000, 4, (1 : ℚ) / 17280133281390⟩
def lmout_s08_852 : LagrangeMoutCert := ⟨(4300000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 18486993608639⟩
def lmout_s08_853 : LagrangeMoutCert := ⟨(4500000000000 : ℚ), (13 : ℚ) / 500, (261 : ℚ) / 10000, 4, (1 : ℚ) / 19294051322187⟩
def lmout_s08_854 : LagrangeMoutCert := ⟨(4600000000000 : ℚ), (13 : ℚ) / 500, (261 : ℚ) / 10000, 4, (1 : ℚ) / 19690738698215⟩
def lmout_s08_855 : LagrangeMoutCert := ⟨(4700000000000 : ℚ), (259 : ℚ) / 10000, (13 : ℚ) / 500, 4, (1 : ℚ) / 20091821802308⟩
def lmout_s08_856 : LagrangeMoutCert := ⟨(4800000000000 : ℚ), (129 : ℚ) / 5000, (259 : ℚ) / 10000, 4, (1 : ℚ) / 20494340425466⟩
def lmout_s08_857 : LagrangeMoutCert := ⟨(5000000000000 : ℚ), (257 : ℚ) / 10000, (129 : ℚ) / 5000, 4, (1 : ℚ) / 21290063019576⟩
def lmout_s08_858 : LagrangeMoutCert := ⟨(5100000000000 : ℚ), (16 : ℚ) / 625, (257 : ℚ) / 10000, 4, (1 : ℚ) / 21692039518434⟩
def lmout_s08_859 : LagrangeMoutCert := ⟨(5400000000000 : ℚ), (127 : ℚ) / 5000, (51 : ℚ) / 2000, 4, (1 : ℚ) / 22888001524624⟩
def lmout_s08_860 : LagrangeMoutCert := ⟨(5600000000000 : ℚ), (253 : ℚ) / 10000, (127 : ℚ) / 5000, 4, (1 : ℚ) / 23678892294884⟩
def lmout_s08_861 : LagrangeMoutCert := ⟨(5700000000000 : ℚ), (253 : ℚ) / 10000, (127 : ℚ) / 5000, 4, (1 : ℚ) / 24069727122118⟩
def lmout_s08_862 : LagrangeMoutCert := ⟨(5800000000000 : ℚ), (63 : ℚ) / 2500, (253 : ℚ) / 10000, 4, (1 : ℚ) / 24469098408662⟩
def lmout_s08_863 : LagrangeMoutCert := ⟨(6000000000000 : ℚ), (251 : ℚ) / 10000, (63 : ℚ) / 2500, 4, (1 : ℚ) / 25258436350450⟩
def lmout_s08_864 : LagrangeMoutCert := ⟨(6200000000000 : ℚ), (1 : ℚ) / 40, (251 : ℚ) / 10000, 4, (1 : ℚ) / 26046820677764⟩
def lmout_s08_865 : LagrangeMoutCert := ⟨(6300000000000 : ℚ), (1 : ℚ) / 40, (251 : ℚ) / 10000, 4, (1 : ℚ) / 26437432358032⟩
def lmout_s08_866 : LagrangeMoutCert := ⟨(6400000000000 : ℚ), (249 : ℚ) / 10000, (1 : ℚ) / 40, 4, (1 : ℚ) / 26834261578975⟩
def lmout_s08_867 : LagrangeMoutCert := ⟨(6500000000000 : ℚ), (249 : ℚ) / 10000, (1 : ℚ) / 40, 4, (1 : ℚ) / 27223930141738⟩
def lmout_s08_868 : LagrangeMoutCert := ⟨(6600000000000 : ℚ), (31 : ℚ) / 1250, (249 : ℚ) / 10000, 4, (1 : ℚ) / 27620862060577⟩
def lmout_s08_869 : LagrangeMoutCert := ⟨(6800000000000 : ℚ), (247 : ℚ) / 10000, (31 : ℚ) / 1250, 4, (1 : ℚ) / 28406814851666⟩
def lmout_s08_870 : LagrangeMoutCert := ⟨(6900000000000 : ℚ), (247 : ℚ) / 10000, (31 : ℚ) / 1250, 4, (1 : ℚ) / 28793447963714⟩
def lmout_s08_871 : LagrangeMoutCert := ⟨(7000000000000 : ℚ), (123 : ℚ) / 5000, (247 : ℚ) / 10000, 4, (1 : ℚ) / 29192399107403⟩
def lmout_s08_872 : LagrangeMoutCert := ⟨(7700000000000 : ℚ), (243 : ℚ) / 10000, (61 : ℚ) / 2500, 4, (1 : ℚ) / 31927640201357⟩
def lmout_s08_873 : LagrangeMoutCert := ⟨(7800000000000 : ℚ), (243 : ℚ) / 10000, (61 : ℚ) / 2500, 4, (1 : ℚ) / 32308819496847⟩
def lmout_s08_874 : LagrangeMoutCert := ⟨(7900000000000 : ℚ), (243 : ℚ) / 10000, (61 : ℚ) / 2500, 4, (1 : ℚ) / 32694547855900⟩
def lmout_s08_875 : LagrangeMoutCert := ⟨(8000000000000 : ℚ), (121 : ℚ) / 5000, (243 : ℚ) / 10000, 4, (1 : ℚ) / 33090846434608⟩
def lmout_s08_876 : LagrangeMoutCert := ⟨(8100000000000 : ℚ), (121 : ℚ) / 5000, (243 : ℚ) / 10000, 4, (1 : ℚ) / 33473055659771⟩
def lmout_s08_877 : LagrangeMoutCert := ⟨(8400000000000 : ℚ), (241 : ℚ) / 10000, (121 : ℚ) / 5000, 4, (1 : ℚ) / 34635834161383⟩
def lmout_s08_878 : LagrangeMoutCert := ⟨(8500000000000 : ℚ), (3 : ℚ) / 125, (241 : ℚ) / 10000, 4, (1 : ℚ) / 35035552795161⟩
def lmout_s08_879 : LagrangeMoutCert := ⟨(8600000000000 : ℚ), (3 : ℚ) / 125, (241 : ℚ) / 10000, 4, (1 : ℚ) / 35414165315667⟩
def lmout_s08_880 : LagrangeMoutCert := ⟨(8700000000000 : ℚ), (3 : ℚ) / 125, (241 : ℚ) / 10000, 4, (1 : ℚ) / 35796867730100⟩
def lmout_s08_881 : LagrangeMoutCert := ⟨(8900000000000 : ℚ), (239 : ℚ) / 10000, (3 : ℚ) / 125, 4, (1 : ℚ) / 36573815575442⟩
def lmout_s08_882 : LagrangeMoutCert := ⟨(9300000000000 : ℚ), (119 : ℚ) / 5000, (239 : ℚ) / 10000, 4, (1 : ℚ) / 38113378958136⟩
def lmout_s08_883 : LagrangeMoutCert := ⟨(9500000000000 : ℚ), (237 : ℚ) / 10000, (119 : ℚ) / 5000, 4, (1 : ℚ) / 38889156783915⟩
def lmout_s08_884 : LagrangeMoutCert := ⟨(9600000000000 : ℚ), (237 : ℚ) / 10000, (119 : ℚ) / 5000, 4, (1 : ℚ) / 39269095734288⟩
def lmout_s08_885 : LagrangeMoutCert := ⟨(9700000000000 : ℚ), (237 : ℚ) / 10000, (119 : ℚ) / 5000, 4, (1 : ℚ) / 39652745128710⟩
def lmout_s08_886 : LagrangeMoutCert := ⟨(10000000000000 : ℚ), (59 : ℚ) / 2500, (237 : ℚ) / 10000, 4, (1 : ℚ) / 40805303272764⟩
def lmout_s08_887 : LagrangeMoutCert := ⟨(11000000000000 : ℚ), (233 : ℚ) / 10000, (117 : ℚ) / 5000, 4, (1 : ℚ) / 44636157778489⟩
def lmout_s08_888 : LagrangeMoutCert := ⟨(12000000000000 : ℚ), (23 : ℚ) / 1000, (231 : ℚ) / 10000, 4, (1 : ℚ) / 48460484514790⟩
def lmout_s08_889 : LagrangeMoutCert := ⟨(13000000000000 : ℚ), (57 : ℚ) / 2500, (229 : ℚ) / 10000, 4, (1 : ℚ) / 52246734035633⟩
def lmout_s08_890 : LagrangeMoutCert := ⟨(14000000000000 : ℚ), (113 : ℚ) / 5000, (227 : ℚ) / 10000, 4, (1 : ℚ) / 56024703816291⟩
def lmout_s08_891 : LagrangeMoutCert := ⟨(15000000000000 : ℚ), (14 : ℚ) / 625, (9 : ℚ) / 400, 4, (1 : ℚ) / 59792949524354⟩
def lmout_s08_892 : LagrangeMoutCert := ⟨(16000000000000 : ℚ), (111 : ℚ) / 5000, (223 : ℚ) / 10000, 4, (1 : ℚ) / 63554880367228⟩
def lmout_s08_893 : LagrangeMoutCert := ⟨(17000000000000 : ℚ), (221 : ℚ) / 10000, (111 : ℚ) / 5000, 4, (1 : ℚ) / 67282692090466⟩
def lmout_s08_894 : LagrangeMoutCert := ⟨(18000000000000 : ℚ), (219 : ℚ) / 10000, (11 : ℚ) / 500, 4, (1 : ℚ) / 71019200199139⟩
def lmout_s08_895 : LagrangeMoutCert := ⟨(19000000000000 : ℚ), (109 : ℚ) / 5000, (219 : ℚ) / 10000, 4, (1 : ℚ) / 74734406026157⟩
def lmout_s08_896 : LagrangeMoutCert := ⟨(20000000000000 : ℚ), (27 : ℚ) / 1250, (217 : ℚ) / 10000, 4, (1 : ℚ) / 78457480130425⟩
def lmout_s08_897 : LagrangeMoutCert := ⟨(21000000000000 : ℚ), (43 : ℚ) / 2000, (27 : ℚ) / 1250, 4, (1 : ℚ) / 82148423480353⟩
def lmout_s08_898 : LagrangeMoutCert := ⟨(22000000000000 : ℚ), (107 : ℚ) / 5000, (43 : ℚ) / 2000, 4, (1 : ℚ) / 85839761277452⟩
def lmout_s08_899 : LagrangeMoutCert := ⟨(23000000000000 : ℚ), (53 : ℚ) / 2500, (213 : ℚ) / 10000, 4, (1 : ℚ) / 89559477678108⟩
def lmout_s08_900 : LagrangeMoutCert := ⟨(24000000000000 : ℚ), (211 : ℚ) / 10000, (53 : ℚ) / 2500, 4, (1 : ℚ) / 93227497368082⟩
def lmout_s08_901 : LagrangeMoutCert := ⟨(25000000000000 : ℚ), (21 : ℚ) / 1000, (211 : ℚ) / 10000, 4, (1 : ℚ) / 96892744601508⟩
def lmout_s08_902 : LagrangeMoutCert := ⟨(26000000000000 : ℚ), (209 : ℚ) / 10000, (21 : ℚ) / 1000, 4, (1 : ℚ) / 100554489818369⟩
def lmout_s08_903 : LagrangeMoutCert := ⟨(28000000000000 : ℚ), (207 : ℚ) / 10000, (13 : ℚ) / 625, 4, (1 : ℚ) / 107868329199243⟩
def lmout_s08_904 : LagrangeMoutCert := ⟨(29000000000000 : ℚ), (103 : ℚ) / 5000, (207 : ℚ) / 10000, 4, (1 : ℚ) / 111522657575385⟩
def lmout_s08_905 : LagrangeMoutCert := ⟨(31000000000000 : ℚ), (41 : ℚ) / 2000, (103 : ℚ) / 5000, 4, (1 : ℚ) / 118752249973657⟩
def lmout_s08_906 : LagrangeMoutCert := ⟨(32000000000000 : ℚ), (51 : ℚ) / 2500, (41 : ℚ) / 2000, 4, (1 : ℚ) / 122381515028568⟩
def lmout_s08_907 : LagrangeMoutCert := ⟨(33000000000000 : ℚ), (203 : ℚ) / 10000, (51 : ℚ) / 2500, 4, (1 : ℚ) / 126014383724286⟩
def lmout_s08_908 : LagrangeMoutCert := ⟨(34000000000000 : ℚ), (101 : ℚ) / 5000, (203 : ℚ) / 10000, 4, (1 : ℚ) / 129655211511712⟩
def lmout_s08_909 : LagrangeMoutCert := ⟨(36000000000000 : ℚ), (201 : ℚ) / 10000, (101 : ℚ) / 5000, 4, (1 : ℚ) / 136836056904608⟩
def lmout_s08_910 : LagrangeMoutCert := ⟨(37000000000000 : ℚ), (1 : ℚ) / 50, (201 : ℚ) / 10000, 4, (1 : ℚ) / 140461933397213⟩
def lmout_s08_911 : LagrangeMoutCert := ⟨(38000000000000 : ℚ), (199 : ℚ) / 10000, (1 : ℚ) / 50, 4, (1 : ℚ) / 144110007256885⟩
def lmout_s08_912 : LagrangeMoutCert := ⟨(39000000000000 : ℚ), (199 : ℚ) / 10000, (1 : ℚ) / 50, 4, (1 : ℚ) / 147626953994806⟩
def lmout_s08_913 : LagrangeMoutCert := ⟨(40000000000000 : ℚ), (99 : ℚ) / 5000, (199 : ℚ) / 10000, 4, (1 : ℚ) / 151249827057872⟩
def lmout_s08_914 : LagrangeMoutCert := ⟨(41000000000000 : ℚ), (99 : ℚ) / 5000, (199 : ℚ) / 10000, 4, (1 : ℚ) / 154793855567219⟩
def lmout_s08_915 : LagrangeMoutCert := ⟨(42000000000000 : ℚ), (197 : ℚ) / 10000, (99 : ℚ) / 5000, 4, (1 : ℚ) / 158391853890831⟩
def lmout_s08_916 : LagrangeMoutCert := ⟨(43000000000000 : ℚ), (49 : ℚ) / 2500, (197 : ℚ) / 10000, 4, (1 : ℚ) / 162031664493145⟩
def lmout_s08_917 : LagrangeMoutCert := ⟨(44000000000000 : ℚ), (49 : ℚ) / 2500, (197 : ℚ) / 10000, 4, (1 : ℚ) / 165529691154840⟩
def lmout_s08_918 : LagrangeMoutCert := ⟨(45000000000000 : ℚ), (39 : ℚ) / 2000, (49 : ℚ) / 2500, 4, (1 : ℚ) / 169154717705377⟩
def lmout_s08_919 : LagrangeMoutCert := ⟨(48000000000000 : ℚ), (97 : ℚ) / 5000, (39 : ℚ) / 2000, 4, (1 : ℚ) / 179777155380234⟩
def lmout_s08_920 : LagrangeMoutCert := ⟨(49000000000000 : ℚ), (193 : ℚ) / 10000, (97 : ℚ) / 5000, 4, (1 : ℚ) / 183387653414661⟩
def lmout_s08_921 : LagrangeMoutCert := ⟨(50000000000000 : ℚ), (193 : ℚ) / 10000, (97 : ℚ) / 5000, 4, (1 : ℚ) / 186883811289163⟩
def lmout_s08_922 : LagrangeMoutCert := ⟨(51000000000000 : ℚ), (12 : ℚ) / 625, (193 : ℚ) / 10000, 4, (1 : ℚ) / 190497346761763⟩
def lmout_s08_923 : LagrangeMoutCert := ⟨(52000000000000 : ℚ), (12 : ℚ) / 625, (193 : ℚ) / 10000, 4, (1 : ℚ) / 193980215304193⟩
def lmout_s08_924 : LagrangeMoutCert := ⟨(57000000000000 : ℚ), (19 : ℚ) / 1000, (191 : ℚ) / 10000, 4, (1 : ℚ) / 211654271685943⟩
def lmout_s08_925 : LagrangeMoutCert := ⟨(60000000000000 : ℚ), (47 : ℚ) / 2500, (189 : ℚ) / 10000, 4, (1 : ℚ) / 222349430763470⟩
def lmout_s08_926 : LagrangeMoutCert := ⟨(61000000000000 : ℚ), (47 : ℚ) / 2500, (189 : ℚ) / 10000, 4, (1 : ℚ) / 225781045307285⟩
def lmout_s08_927 : LagrangeMoutCert := ⟨(65000000000000 : ℚ), (187 : ℚ) / 10000, (47 : ℚ) / 2500, 4, (1 : ℚ) / 239802770054765⟩
def lmout_s08_928 : LagrangeMoutCert := ⟨(66000000000000 : ℚ), (93 : ℚ) / 5000, (187 : ℚ) / 10000, 4, (1 : ℚ) / 243377665055888⟩
def lmout_s08_929 : LagrangeMoutCert := ⟨(67000000000000 : ℚ), (93 : ℚ) / 5000, (187 : ℚ) / 10000, 4, (1 : ℚ) / 246824297449240⟩
def lmout_s08_930 : LagrangeMoutCert := ⟨(69000000000000 : ℚ), (37 : ℚ) / 2000, (93 : ℚ) / 5000, 4, (1 : ℚ) / 253881639893596⟩
def lmout_s08_931 : LagrangeMoutCert := ⟨(70000000000000 : ℚ), (37 : ℚ) / 2000, (93 : ℚ) / 5000, 4, (1 : ℚ) / 257324579255443⟩
def lmout_s08_932 : LagrangeMoutCert := ⟨(72000000000000 : ℚ), (23 : ℚ) / 1250, (37 : ℚ) / 2000, 4, (1 : ℚ) / 264377570814252⟩
def lmout_s08_933 : LagrangeMoutCert := ⟨(75000000000000 : ℚ), (183 : ℚ) / 10000, (23 : ℚ) / 1250, 4, (1 : ℚ) / 274868320456905⟩
def lmout_s08_934 : LagrangeMoutCert := ⟨(79000000000000 : ℚ), (91 : ℚ) / 5000, (183 : ℚ) / 10000, 4, (1 : ℚ) / 288753240227533⟩
def lmout_s08_935 : LagrangeMoutCert := ⟨(80000000000000 : ℚ), (91 : ℚ) / 5000, (183 : ℚ) / 10000, 4, (1 : ℚ) / 292187166091316⟩
def lmout_s08_936 : LagrangeMoutCert := ⟨(81000000000000 : ℚ), (181 : ℚ) / 10000, (91 : ℚ) / 5000, 4, (1 : ℚ) / 295860104849489⟩
def lmout_s08_937 : LagrangeMoutCert := ⟨(83000000000000 : ℚ), (181 : ℚ) / 10000, (91 : ℚ) / 5000, 4, (1 : ℚ) / 302630837538351⟩
def lmout_s08_938 : LagrangeMoutCert := ⟨(84000000000000 : ℚ), (181 : ℚ) / 10000, (91 : ℚ) / 5000, 4, (1 : ℚ) / 306074066163216⟩
def lmout_s08_939 : LagrangeMoutCert := ⟨(86000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 313085717839081⟩
def lmout_s08_940 : LagrangeMoutCert := ⟨(88000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 319937299679293⟩
def lmout_s08_941 : LagrangeMoutCert := ⟨(89000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 323566468533216⟩
def lmout_s08_942 : LagrangeMoutCert := ⟨(90000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 326933842980599⟩
def lmout_s08_943 : LagrangeMoutCert := ⟨(91000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 330336247962274⟩
def lmout_s08_944 : LagrangeMoutCert := ⟨(92000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 333774047326698⟩
def lmout_s08_945 : LagrangeMoutCert := ⟨(93000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 337414122069684⟩
def lmout_s08_946 : LagrangeMoutCert := ⟨(95000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 344161819372214⟩
def lmout_s08_947 : LagrangeMoutCert := ⟨(96000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 347586083541641⟩
def lmout_s08_948 : LagrangeMoutCert := ⟨(97000000000000 : ℚ), (177 : ℚ) / 10000, (89 : ℚ) / 5000, 4, (1 : ℚ) / 351262441449363⟩
def lmout_s08_949 : LagrangeMoutCert := ⟨(98000000000000 : ℚ), (177 : ℚ) / 10000, (89 : ℚ) / 5000, 4, (1 : ℚ) / 354602963103259⟩
def lmout_s08_950 : LagrangeMoutCert := ⟨(99000000000000 : ℚ), (177 : ℚ) / 10000, (89 : ℚ) / 5000, 4, (1 : ℚ) / 357975240813994⟩
def lmout_s08_951 : LagrangeMoutCert := ⟨(100000000000000 : ℚ), (177 : ℚ) / 10000, (89 : ℚ) / 5000, 4, (1 : ℚ) / 361379575996142⟩
def lmout_s08_952 : LagrangeMoutCert := ⟨(110000000000000 : ℚ), (7 : ℚ) / 400, (11 : ℚ) / 625, 4, (1 : ℚ) / 395739132671551⟩
def lmout_s08_953 : LagrangeMoutCert := ⟨(120000000000000 : ℚ), (173 : ℚ) / 10000, (87 : ℚ) / 5000, 4, (1 : ℚ) / 429984901162296⟩
def lmout_s08_954 : LagrangeMoutCert := ⟨(130000000000000 : ℚ), (171 : ℚ) / 10000, (43 : ℚ) / 2500, 4, (1 : ℚ) / 464184502496618⟩
def lmout_s08_955 : LagrangeMoutCert := ⟨(140000000000000 : ℚ), (169 : ℚ) / 10000, (17 : ℚ) / 1000, 4, (1 : ℚ) / 498491370460117⟩
def lmout_s08_956 : LagrangeMoutCert := ⟨(150000000000000 : ℚ), (21 : ℚ) / 1250, (169 : ℚ) / 10000, 4, (1 : ℚ) / 532099665895079⟩
def lmout_s08_957 : LagrangeMoutCert := ⟨(160000000000000 : ℚ), (167 : ℚ) / 10000, (21 : ℚ) / 1250, 4, (1 : ℚ) / 565817472529417⟩
def lmout_s08_958 : LagrangeMoutCert := ⟨(170000000000000 : ℚ), (33 : ℚ) / 2000, (83 : ℚ) / 5000, 4, (1 : ℚ) / 599973076924992⟩
def lmout_s08_959 : LagrangeMoutCert := ⟨(180000000000000 : ℚ), (41 : ℚ) / 2500, (33 : ℚ) / 2000, 4, (1 : ℚ) / 633470332533599⟩
def lmout_s08_960 : LagrangeMoutCert := ⟨(230000000000000 : ℚ), (159 : ℚ) / 10000, (2 : ℚ) / 125, 4, (1 : ℚ) / 800804532556362⟩
def lmout_s08_961 : LagrangeMoutCert := ⟨(240000000000000 : ℚ), (79 : ℚ) / 5000, (159 : ℚ) / 10000, 4, (1 : ℚ) / 834310927926838⟩
def lmout_s08_962 : LagrangeMoutCert := ⟨(280000000000000 : ℚ), (31 : ℚ) / 2000, (39 : ℚ) / 2500, 4, (1 : ℚ) / 966887169533354⟩
def lmout_s08_963 : LagrangeMoutCert := ⟨(360000000000000 : ℚ), (151 : ℚ) / 10000, (19 : ℚ) / 1250, 4, (1 : ℚ) / 1228966657087161⟩
def lmout_s08_964 : LagrangeMoutCert := ⟨(390000000000000 : ℚ), (149 : ℚ) / 10000, (3 : ℚ) / 200, 4, (1 : ℚ) / 1327365714497212⟩
def lmout_s08_965 : LagrangeMoutCert := ⟨(420000000000000 : ℚ), (37 : ℚ) / 2500, (149 : ℚ) / 10000, 4, (1 : ℚ) / 1424630698962922⟩
def lmout_s08_966 : LagrangeMoutCert := ⟨(490000000000000 : ℚ), (29 : ℚ) / 2000, (73 : ℚ) / 5000, 4, (1 : ℚ) / 1651726621659169⟩
def lmout_s08_967 : LagrangeMoutCert := ⟨(520000000000000 : ℚ), (9 : ℚ) / 625, (29 : ℚ) / 2000, 4, (1 : ℚ) / 1748512260559493⟩
def lmout_s08_968 : LagrangeMoutCert := ⟨(530000000000000 : ℚ), (9 : ℚ) / 625, (29 : ℚ) / 2000, 4, (1 : ℚ) / 1780669297408525⟩
def lmout_s08_969 : LagrangeMoutCert := ⟨(650000000000000 : ℚ), (7 : ℚ) / 500, (141 : ℚ) / 10000, 4, (1 : ℚ) / 2166117471091787⟩
def lmout_s08_970 : LagrangeMoutCert := ⟨(1100000000000000 : ℚ), (131 : ℚ) / 10000, (33 : ℚ) / 2500, 4, (1 : ℚ) / 3591315598648943⟩
def lmout_s08_971 : LagrangeMoutCert := ⟨(1600000000000000 : ℚ), (1 : ℚ) / 80, (63 : ℚ) / 5000, 4, (1 : ℚ) / 5150196654634223⟩
def lmout_s08_972 : LagrangeMoutCert := ⟨(2200000000000000 : ℚ), (3 : ℚ) / 250, (121 : ℚ) / 10000, 4, (1 : ℚ) / 7000137416149502⟩
def lmout_s08_973 : LagrangeMoutCert := ⟨(2400000000000000 : ℚ), (119 : ℚ) / 10000, (3 : ℚ) / 250, 4, (1 : ℚ) / 7609378719870090⟩

def hw_r1_s08_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (803319 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 19513 20000 196963 100000 28031 25000 calc_s08_3)⟩, ⟨6, (230123 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 18517 20000 39419 20000 56619 50000 calc_s08_4)⟩, ⟨7, (132923 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 1763 2000 197209 100000 114127 100000 calc_s08_5)⟩, ⟨8, (38673 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 16469 20000 39471 20000 115187 100000 calc_s08_6)⟩, ⟨9, (18103 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 967 1250 98739 50000 116027 100000 calc_s08_7)⟩, ⟨10, (26591 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 967 1250 98739 50000 116027 100000 calc_s08_7)⟩, ⟨11, (31447 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 197617 100000 2923 2500 calc_s08_8)⟩, ⟨12, (3721 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 197617 100000 2923 2500 calc_s08_8)⟩, ⟨13, (2752 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 197617 100000 2923 2500 calc_s08_8)⟩, ⟨14, (1628 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 197617 100000 2923 2500 calc_s08_8)⟩]
theorem hw_r1_s08_0_l0_i0_ok : hw_r1_s08_0_l0_i0.all (QuarticHWEntryIgnition.check 20 (63 / 50) (29 / 20) none) = true := by native_decide
def rpp_r1_s08_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 20, (201 / 25000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e0 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 20, (103 / 6250), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e1 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 20, (317 / 12500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e2 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 20, (19 / 625), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8192, (1 : ℚ) / 2048, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ)⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e3 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 20, (49 / 1250), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 8192, (1 : ℚ) / 2048, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ)⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e4 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 20, (97 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (1 : ℚ) / 20⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (4 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e5 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 20, (583 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (17 : ℚ) / 524288, (1 : ℚ) / 25⟩, ⟨(17 : ℚ) / 524288, (9 : ℚ) / 262144, (87 : ℚ) / 2000⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (29 : ℚ) / 500⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e6 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 20, (689 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 125⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (33 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (17 : ℚ) / 524288, (71 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 524288, (9 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (3 : ℚ) / 80⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (79 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e7 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 20, (201 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (15 : ℚ) / 524288, (7 : ℚ) / 250⟩, ⟨(15 : ℚ) / 524288, (1 : ℚ) / 32768, (29 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (67 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(5 : ℚ) / 65536, (3 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (13 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (3 : ℚ) / 50⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (33 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (7 : ℚ) / 100⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (3 : ℚ) / 25⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e8 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 20, (929 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (73 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (3 : ℚ) / 50⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (31 : ℚ) / 500⟩, ⟨(25 : ℚ) / 131072, (53 : ℚ) / 262144, (8 : ℚ) / 125⟩, ⟨(53 : ℚ) / 262144, (7 : ℚ) / 32768, (67 : ℚ) / 1000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (69 : ℚ) / 1000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (41 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (13 : ℚ) / 125⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (13 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (4 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e9 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 20, (213 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (13 : ℚ) / 250⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (7 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (8 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (17 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e10 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (1237 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e11 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (1419 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e12 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 14, 10, (327 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e13 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 12, 20, (1219 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (1 : ℚ) / 25⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (91 : ℚ) / 2000⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (23 : ℚ) / 500⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (51 : ℚ) / 1000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (7 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (31 : ℚ) / 400⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e14 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (1419 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e15 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 14, 11, (327 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e16 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 13, 20, (697 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (6 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (23 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(23 : ℚ) / 65536, (13 : ℚ) / 32768, (7 : ℚ) / 125⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (133 : ℚ) / 2000⟩, ⟨(19 : ℚ) / 32768, (41 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(41 : ℚ) / 65536, (11 : ℚ) / 16384, (37 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (41 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (11 : ℚ) / 125⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (21 : ℚ) / 200⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e17 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 14, 12, (327 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e18 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (331 / 12500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e19 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (341 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e20 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (211 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e21 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (51 / 1000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e22 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (121 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e23 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (353 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e24 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (409 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e25 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (471 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e26 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1079 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e27 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (1237 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e28 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 13, 1, (1419 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e29 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (121 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e30 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (353 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e31 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (409 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e32 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (471 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e33 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1079 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e34 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (1237 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e35 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 13, 5, (1419 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e36 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (471 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e37 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1079 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e38 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (1237 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e39 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (1419 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e40 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (211 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e41 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (51 / 1000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e42_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e42 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (121 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e43_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e43 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (353 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e44_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e44 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (409 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e45_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e45 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (471 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e46_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e46 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 11, 3, (1079 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e47_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e47 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 12, 3, (1237 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e48_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e48 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (489 / 25000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e49_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e49 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (331 / 12500), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e50_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e50 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (341 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e51_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e51 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (211 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e52_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e52 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (51 / 1000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e53_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e53 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (121 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e54_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e54 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (353 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e55_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e55 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (409 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e56_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e56 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e57 : QuarticRppEntryIgnition := ⟨.tang, 10, 0, (471 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e57_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e57 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e58 : QuarticRppEntryIgnition := ⟨.tang, 11, 0, (1079 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e58_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e58 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e59 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (341 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e59_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e59 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e60 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (211 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e60_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e60 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e61 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (51 / 1000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e61_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e61 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e62 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (121 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e62_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e62 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e63 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (353 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e63_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e63 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e64 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (409 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e64_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e64 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e65 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (471 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e65_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e65 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e66 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (1079 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e66_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e66 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e67 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1079 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e67_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e67 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e68 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (409 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e68_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e68 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e69 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (471 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e69_ok : QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e69 = true := by native_decide
def rpp_r1_s08_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s08_0_l0_i0_e0, rpp_r1_s08_0_l0_i0_e1, rpp_r1_s08_0_l0_i0_e2, rpp_r1_s08_0_l0_i0_e3, rpp_r1_s08_0_l0_i0_e4, rpp_r1_s08_0_l0_i0_e5, rpp_r1_s08_0_l0_i0_e6, rpp_r1_s08_0_l0_i0_e7, rpp_r1_s08_0_l0_i0_e8, rpp_r1_s08_0_l0_i0_e9, rpp_r1_s08_0_l0_i0_e10, rpp_r1_s08_0_l0_i0_e11, rpp_r1_s08_0_l0_i0_e12, rpp_r1_s08_0_l0_i0_e13, rpp_r1_s08_0_l0_i0_e14, rpp_r1_s08_0_l0_i0_e15, rpp_r1_s08_0_l0_i0_e16, rpp_r1_s08_0_l0_i0_e17, rpp_r1_s08_0_l0_i0_e18, rpp_r1_s08_0_l0_i0_e19, rpp_r1_s08_0_l0_i0_e20, rpp_r1_s08_0_l0_i0_e21, rpp_r1_s08_0_l0_i0_e22, rpp_r1_s08_0_l0_i0_e23, rpp_r1_s08_0_l0_i0_e24, rpp_r1_s08_0_l0_i0_e25, rpp_r1_s08_0_l0_i0_e26, rpp_r1_s08_0_l0_i0_e27, rpp_r1_s08_0_l0_i0_e28, rpp_r1_s08_0_l0_i0_e29, rpp_r1_s08_0_l0_i0_e30, rpp_r1_s08_0_l0_i0_e31, rpp_r1_s08_0_l0_i0_e32, rpp_r1_s08_0_l0_i0_e33, rpp_r1_s08_0_l0_i0_e34, rpp_r1_s08_0_l0_i0_e35, rpp_r1_s08_0_l0_i0_e36, rpp_r1_s08_0_l0_i0_e37, rpp_r1_s08_0_l0_i0_e38, rpp_r1_s08_0_l0_i0_e39, rpp_r1_s08_0_l0_i0_e40, rpp_r1_s08_0_l0_i0_e41, rpp_r1_s08_0_l0_i0_e42, rpp_r1_s08_0_l0_i0_e43, rpp_r1_s08_0_l0_i0_e44, rpp_r1_s08_0_l0_i0_e45, rpp_r1_s08_0_l0_i0_e46, rpp_r1_s08_0_l0_i0_e47, rpp_r1_s08_0_l0_i0_e48, rpp_r1_s08_0_l0_i0_e49, rpp_r1_s08_0_l0_i0_e50, rpp_r1_s08_0_l0_i0_e51, rpp_r1_s08_0_l0_i0_e52, rpp_r1_s08_0_l0_i0_e53, rpp_r1_s08_0_l0_i0_e54, rpp_r1_s08_0_l0_i0_e55, rpp_r1_s08_0_l0_i0_e56, rpp_r1_s08_0_l0_i0_e57, rpp_r1_s08_0_l0_i0_e58, rpp_r1_s08_0_l0_i0_e59, rpp_r1_s08_0_l0_i0_e60, rpp_r1_s08_0_l0_i0_e61, rpp_r1_s08_0_l0_i0_e62, rpp_r1_s08_0_l0_i0_e63, rpp_r1_s08_0_l0_i0_e64, rpp_r1_s08_0_l0_i0_e65, rpp_r1_s08_0_l0_i0_e66, rpp_r1_s08_0_l0_i0_e67, rpp_r1_s08_0_l0_i0_e68, rpp_r1_s08_0_l0_i0_e69]
theorem rpp_r1_s08_0_l0_i0_ok : rpp_r1_s08_0_l0_i0.all (QuarticRppEntryIgnition.check 20 (63 / 50) (29 / 20) none) = true := by
  simp only [rpp_r1_s08_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s08_0_l0_i0_e0_ok, rpp_r1_s08_0_l0_i0_e1_ok, rpp_r1_s08_0_l0_i0_e2_ok, rpp_r1_s08_0_l0_i0_e3_ok, rpp_r1_s08_0_l0_i0_e4_ok, rpp_r1_s08_0_l0_i0_e5_ok, rpp_r1_s08_0_l0_i0_e6_ok, rpp_r1_s08_0_l0_i0_e7_ok, rpp_r1_s08_0_l0_i0_e8_ok, rpp_r1_s08_0_l0_i0_e9_ok, rpp_r1_s08_0_l0_i0_e10_ok, rpp_r1_s08_0_l0_i0_e11_ok, rpp_r1_s08_0_l0_i0_e12_ok, rpp_r1_s08_0_l0_i0_e13_ok, rpp_r1_s08_0_l0_i0_e14_ok, rpp_r1_s08_0_l0_i0_e15_ok, rpp_r1_s08_0_l0_i0_e16_ok, rpp_r1_s08_0_l0_i0_e17_ok, rpp_r1_s08_0_l0_i0_e18_ok, rpp_r1_s08_0_l0_i0_e19_ok, rpp_r1_s08_0_l0_i0_e20_ok, rpp_r1_s08_0_l0_i0_e21_ok, rpp_r1_s08_0_l0_i0_e22_ok, rpp_r1_s08_0_l0_i0_e23_ok, rpp_r1_s08_0_l0_i0_e24_ok, rpp_r1_s08_0_l0_i0_e25_ok, rpp_r1_s08_0_l0_i0_e26_ok, rpp_r1_s08_0_l0_i0_e27_ok, rpp_r1_s08_0_l0_i0_e28_ok, rpp_r1_s08_0_l0_i0_e29_ok, rpp_r1_s08_0_l0_i0_e30_ok, rpp_r1_s08_0_l0_i0_e31_ok, rpp_r1_s08_0_l0_i0_e32_ok, rpp_r1_s08_0_l0_i0_e33_ok, rpp_r1_s08_0_l0_i0_e34_ok, rpp_r1_s08_0_l0_i0_e35_ok, rpp_r1_s08_0_l0_i0_e36_ok, rpp_r1_s08_0_l0_i0_e37_ok, rpp_r1_s08_0_l0_i0_e38_ok, rpp_r1_s08_0_l0_i0_e39_ok, rpp_r1_s08_0_l0_i0_e40_ok, rpp_r1_s08_0_l0_i0_e41_ok, rpp_r1_s08_0_l0_i0_e42_ok, rpp_r1_s08_0_l0_i0_e43_ok, rpp_r1_s08_0_l0_i0_e44_ok, rpp_r1_s08_0_l0_i0_e45_ok, rpp_r1_s08_0_l0_i0_e46_ok, rpp_r1_s08_0_l0_i0_e47_ok, rpp_r1_s08_0_l0_i0_e48_ok, rpp_r1_s08_0_l0_i0_e49_ok, rpp_r1_s08_0_l0_i0_e50_ok, rpp_r1_s08_0_l0_i0_e51_ok, rpp_r1_s08_0_l0_i0_e52_ok, rpp_r1_s08_0_l0_i0_e53_ok, rpp_r1_s08_0_l0_i0_e54_ok, rpp_r1_s08_0_l0_i0_e55_ok, rpp_r1_s08_0_l0_i0_e56_ok, rpp_r1_s08_0_l0_i0_e57_ok, rpp_r1_s08_0_l0_i0_e58_ok, rpp_r1_s08_0_l0_i0_e59_ok, rpp_r1_s08_0_l0_i0_e60_ok, rpp_r1_s08_0_l0_i0_e61_ok, rpp_r1_s08_0_l0_i0_e62_ok, rpp_r1_s08_0_l0_i0_e63_ok, rpp_r1_s08_0_l0_i0_e64_ok, rpp_r1_s08_0_l0_i0_e65_ok, rpp_r1_s08_0_l0_i0_e66_ok, rpp_r1_s08_0_l0_i0_e67_ok, rpp_r1_s08_0_l0_i0_e68_ok, rpp_r1_s08_0_l0_i0_e69_ok]
def hw_r1_s08_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, 43606, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 11301 10000 196807 100000 110651 100000 calc_s08_1)⟩, ⟨6, (493673 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 4213 4000 196963 100000 28031 25000 calc_s08_3)⟩, ⟨7, (56347 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 19729 20000 39419 20000 56619 50000 calc_s08_4)⟩, ⟨8, 8096, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 3711 4000 197209 100000 114127 100000 calc_s08_5)⟩, ⟨9, (23426 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 3711 4000 197209 100000 114127 100000 calc_s08_5)⟩, ⟨10, (27263 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 17041 20000 39471 20000 115187 100000 calc_s08_6)⟩, ⟨11, (7956 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 17041 20000 39471 20000 115187 100000 calc_s08_6)⟩, ⟨12, (18617 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 1569 2000 98739 50000 116027 100000 calc_s08_7)⟩, ⟨13, (5469 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 1569 2000 98739 50000 116027 100000 calc_s08_7)⟩, ⟨14, (3213 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 1569 2000 98739 50000 116027 100000 calc_s08_7)⟩]
theorem hw_r1_s08_1_l0_i0_ok : hw_r1_s08_1_l0_i0.all (QuarticHWEntryIgnition.check 20 (29 / 20) (7 / 4) none) = true := by native_decide
def rpp_r1_s08_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 20, (399 / 50000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e0 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 20, (409 / 25000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e1 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 20, (1259 / 50000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e2 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 20, (19 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e3 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 20, (49 / 1250), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e4 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 20, (97 / 2000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (1 : ℚ) / 20⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e5 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 20, (583 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (17 : ℚ) / 524288, (1 : ℚ) / 25⟩, ⟨(17 : ℚ) / 524288, (9 : ℚ) / 262144, (87 : ℚ) / 2000⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (239 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e6 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 20, (689 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 125⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (33 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (17 : ℚ) / 524288, (71 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 524288, (9 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (3 : ℚ) / 80⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (79 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (33 : ℚ) / 500⟩, ⟨(5 : ℚ) / 32768, (13 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (5 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (4 : ℚ) / 5⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e7 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 20, (201 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (15 : ℚ) / 524288, (7 : ℚ) / 250⟩, ⟨(15 : ℚ) / 524288, (1 : ℚ) / 32768, (29 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (67 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (21 : ℚ) / 500⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (33 : ℚ) / 500⟩, ⟨(23 : ℚ) / 131072, (13 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (19 : ℚ) / 250⟩, ⟨(1 : ℚ) / 4096, (7 : ℚ) / 16384, (171 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (17 : ℚ) / 100⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e8 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 20, (929 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (21 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (13 : ℚ) / 250⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (29 : ℚ) / 500⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (31 : ℚ) / 500⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (8 : ℚ) / 125⟩, ⟨(13 : ℚ) / 65536, (55 : ℚ) / 262144, (33 : ℚ) / 500⟩, ⟨(55 : ℚ) / 262144, (29 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (147 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (5 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e9 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 20, (213 / 2000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (63 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (107 : ℚ) / 2000⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (111 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (57 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (127 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 1024, (5 : ℚ) / 2048, (63 : ℚ) / 500⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e10 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (1231 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e11 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (353 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e12 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 14, 10, (1627 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e13 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 12, 20, (1219 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 32768, (43 : ℚ) / 262144, (21 : ℚ) / 500⟩, ⟨(43 : ℚ) / 262144, (89 : ℚ) / 524288, (11 : ℚ) / 250⟩, ⟨(89 : ℚ) / 524288, (23 : ℚ) / 131072, (91 : ℚ) / 2000⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (23 : ℚ) / 500⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (19 : ℚ) / 400⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (27 : ℚ) / 500⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (29 : ℚ) / 500⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (8 : ℚ) / 125⟩, ⟨(7 : ℚ) / 16384, (17 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(17 : ℚ) / 32768, (5 : ℚ) / 8192, (39 : ℚ) / 500⟩, ⟨(5 : ℚ) / 8192, (13 : ℚ) / 16384, (43 : ℚ) / 500⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (49 : ℚ) / 500⟩, ⟨(1 : ℚ) / 1024, (7 : ℚ) / 4096, (27 : ℚ) / 250⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e14 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (353 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e15 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 14, 11, (1627 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e16 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 13, 20, (1393 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(5 : ℚ) / 32768, (13 : ℚ) / 65536, (37 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (47 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (27 : ℚ) / 500⟩, ⟨(7 : ℚ) / 16384, (17 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(17 : ℚ) / 32768, (5 : ℚ) / 8192, (17 : ℚ) / 250⟩, ⟨(5 : ℚ) / 8192, (23 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(23 : ℚ) / 32768, (13 : ℚ) / 16384, (159 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (21 : ℚ) / 250⟩, ⟨(1 : ℚ) / 1024, (11 : ℚ) / 8192, (23 : ℚ) / 250⟩, ⟨(11 : ℚ) / 8192, (7 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (93 : ℚ) / 500⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e17 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 14, 12, (1627 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e18 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (331 / 12500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e19 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (17 / 500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e20 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (421 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e21 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (507 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e22 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (301 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e23 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (703 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e24 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (813 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e25 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (937 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e26 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (537 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e27 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (1231 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e28 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 13, 1, (353 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e29 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (301 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e30 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (703 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e31 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (813 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e32 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (937 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e33 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (537 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e34 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (1231 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e35 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 13, 5, (353 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e36 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (937 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e37 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (537 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e38 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (1231 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e39 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (353 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e40 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (421 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e41 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (507 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e42_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e42 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (301 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e43_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e43 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (703 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e44_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e44 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (813 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e45_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e45 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (937 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e46_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e46 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 11, 3, (537 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e47_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e47 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 12, 3, (1231 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e48_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e48 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (493 / 25000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e49_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e49 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (331 / 12500), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e50_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e50 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (17 / 500), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e51_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e51 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (421 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e52_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e52 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (507 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e53_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e53 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (301 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e54_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e54 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (703 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e55_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e55 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (813 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e56_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e56 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e57 : QuarticRppEntryIgnition := ⟨.tang, 10, 0, (937 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e57_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e57 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e58 : QuarticRppEntryIgnition := ⟨.tang, 11, 0, (537 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e58_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e58 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e59 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (17 / 500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e59_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e59 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e60 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (421 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e60_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e60 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e61 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (507 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e61_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e61 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e62 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (301 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e62_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e62 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e63 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (703 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e63_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e63 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e64 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (813 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e64_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e64 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e65 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (937 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e65_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e65 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e66 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (537 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e66_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e66 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e67 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (537 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e67_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e67 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e68 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (813 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e68_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e68 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e69 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (937 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e69_ok : QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e69 = true := by native_decide
def rpp_r1_s08_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s08_1_l0_i0_e0, rpp_r1_s08_1_l0_i0_e1, rpp_r1_s08_1_l0_i0_e2, rpp_r1_s08_1_l0_i0_e3, rpp_r1_s08_1_l0_i0_e4, rpp_r1_s08_1_l0_i0_e5, rpp_r1_s08_1_l0_i0_e6, rpp_r1_s08_1_l0_i0_e7, rpp_r1_s08_1_l0_i0_e8, rpp_r1_s08_1_l0_i0_e9, rpp_r1_s08_1_l0_i0_e10, rpp_r1_s08_1_l0_i0_e11, rpp_r1_s08_1_l0_i0_e12, rpp_r1_s08_1_l0_i0_e13, rpp_r1_s08_1_l0_i0_e14, rpp_r1_s08_1_l0_i0_e15, rpp_r1_s08_1_l0_i0_e16, rpp_r1_s08_1_l0_i0_e17, rpp_r1_s08_1_l0_i0_e18, rpp_r1_s08_1_l0_i0_e19, rpp_r1_s08_1_l0_i0_e20, rpp_r1_s08_1_l0_i0_e21, rpp_r1_s08_1_l0_i0_e22, rpp_r1_s08_1_l0_i0_e23, rpp_r1_s08_1_l0_i0_e24, rpp_r1_s08_1_l0_i0_e25, rpp_r1_s08_1_l0_i0_e26, rpp_r1_s08_1_l0_i0_e27, rpp_r1_s08_1_l0_i0_e28, rpp_r1_s08_1_l0_i0_e29, rpp_r1_s08_1_l0_i0_e30, rpp_r1_s08_1_l0_i0_e31, rpp_r1_s08_1_l0_i0_e32, rpp_r1_s08_1_l0_i0_e33, rpp_r1_s08_1_l0_i0_e34, rpp_r1_s08_1_l0_i0_e35, rpp_r1_s08_1_l0_i0_e36, rpp_r1_s08_1_l0_i0_e37, rpp_r1_s08_1_l0_i0_e38, rpp_r1_s08_1_l0_i0_e39, rpp_r1_s08_1_l0_i0_e40, rpp_r1_s08_1_l0_i0_e41, rpp_r1_s08_1_l0_i0_e42, rpp_r1_s08_1_l0_i0_e43, rpp_r1_s08_1_l0_i0_e44, rpp_r1_s08_1_l0_i0_e45, rpp_r1_s08_1_l0_i0_e46, rpp_r1_s08_1_l0_i0_e47, rpp_r1_s08_1_l0_i0_e48, rpp_r1_s08_1_l0_i0_e49, rpp_r1_s08_1_l0_i0_e50, rpp_r1_s08_1_l0_i0_e51, rpp_r1_s08_1_l0_i0_e52, rpp_r1_s08_1_l0_i0_e53, rpp_r1_s08_1_l0_i0_e54, rpp_r1_s08_1_l0_i0_e55, rpp_r1_s08_1_l0_i0_e56, rpp_r1_s08_1_l0_i0_e57, rpp_r1_s08_1_l0_i0_e58, rpp_r1_s08_1_l0_i0_e59, rpp_r1_s08_1_l0_i0_e60, rpp_r1_s08_1_l0_i0_e61, rpp_r1_s08_1_l0_i0_e62, rpp_r1_s08_1_l0_i0_e63, rpp_r1_s08_1_l0_i0_e64, rpp_r1_s08_1_l0_i0_e65, rpp_r1_s08_1_l0_i0_e66, rpp_r1_s08_1_l0_i0_e67, rpp_r1_s08_1_l0_i0_e68, rpp_r1_s08_1_l0_i0_e69]
theorem rpp_r1_s08_1_l0_i0_ok : rpp_r1_s08_1_l0_i0.all (QuarticRppEntryIgnition.check 20 (29 / 20) (7 / 4) none) = true := by
  simp only [rpp_r1_s08_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s08_1_l0_i0_e0_ok, rpp_r1_s08_1_l0_i0_e1_ok, rpp_r1_s08_1_l0_i0_e2_ok, rpp_r1_s08_1_l0_i0_e3_ok, rpp_r1_s08_1_l0_i0_e4_ok, rpp_r1_s08_1_l0_i0_e5_ok, rpp_r1_s08_1_l0_i0_e6_ok, rpp_r1_s08_1_l0_i0_e7_ok, rpp_r1_s08_1_l0_i0_e8_ok, rpp_r1_s08_1_l0_i0_e9_ok, rpp_r1_s08_1_l0_i0_e10_ok, rpp_r1_s08_1_l0_i0_e11_ok, rpp_r1_s08_1_l0_i0_e12_ok, rpp_r1_s08_1_l0_i0_e13_ok, rpp_r1_s08_1_l0_i0_e14_ok, rpp_r1_s08_1_l0_i0_e15_ok, rpp_r1_s08_1_l0_i0_e16_ok, rpp_r1_s08_1_l0_i0_e17_ok, rpp_r1_s08_1_l0_i0_e18_ok, rpp_r1_s08_1_l0_i0_e19_ok, rpp_r1_s08_1_l0_i0_e20_ok, rpp_r1_s08_1_l0_i0_e21_ok, rpp_r1_s08_1_l0_i0_e22_ok, rpp_r1_s08_1_l0_i0_e23_ok, rpp_r1_s08_1_l0_i0_e24_ok, rpp_r1_s08_1_l0_i0_e25_ok, rpp_r1_s08_1_l0_i0_e26_ok, rpp_r1_s08_1_l0_i0_e27_ok, rpp_r1_s08_1_l0_i0_e28_ok, rpp_r1_s08_1_l0_i0_e29_ok, rpp_r1_s08_1_l0_i0_e30_ok, rpp_r1_s08_1_l0_i0_e31_ok, rpp_r1_s08_1_l0_i0_e32_ok, rpp_r1_s08_1_l0_i0_e33_ok, rpp_r1_s08_1_l0_i0_e34_ok, rpp_r1_s08_1_l0_i0_e35_ok, rpp_r1_s08_1_l0_i0_e36_ok, rpp_r1_s08_1_l0_i0_e37_ok, rpp_r1_s08_1_l0_i0_e38_ok, rpp_r1_s08_1_l0_i0_e39_ok, rpp_r1_s08_1_l0_i0_e40_ok, rpp_r1_s08_1_l0_i0_e41_ok, rpp_r1_s08_1_l0_i0_e42_ok, rpp_r1_s08_1_l0_i0_e43_ok, rpp_r1_s08_1_l0_i0_e44_ok, rpp_r1_s08_1_l0_i0_e45_ok, rpp_r1_s08_1_l0_i0_e46_ok, rpp_r1_s08_1_l0_i0_e47_ok, rpp_r1_s08_1_l0_i0_e48_ok, rpp_r1_s08_1_l0_i0_e49_ok, rpp_r1_s08_1_l0_i0_e50_ok, rpp_r1_s08_1_l0_i0_e51_ok, rpp_r1_s08_1_l0_i0_e52_ok, rpp_r1_s08_1_l0_i0_e53_ok, rpp_r1_s08_1_l0_i0_e54_ok, rpp_r1_s08_1_l0_i0_e55_ok, rpp_r1_s08_1_l0_i0_e56_ok, rpp_r1_s08_1_l0_i0_e57_ok, rpp_r1_s08_1_l0_i0_e58_ok, rpp_r1_s08_1_l0_i0_e59_ok, rpp_r1_s08_1_l0_i0_e60_ok, rpp_r1_s08_1_l0_i0_e61_ok, rpp_r1_s08_1_l0_i0_e62_ok, rpp_r1_s08_1_l0_i0_e63_ok, rpp_r1_s08_1_l0_i0_e64_ok, rpp_r1_s08_1_l0_i0_e65_ok, rpp_r1_s08_1_l0_i0_e66_ok, rpp_r1_s08_1_l0_i0_e67_ok, rpp_r1_s08_1_l0_i0_e68_ok, rpp_r1_s08_1_l0_i0_e69_ok]
def hw_r1_s08_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (980593 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 27867 20000 196613 100000 108531 100000 calc_s08_0)⟩, ⟨6, (136744 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 25213 20000 196807 100000 110651 100000 calc_s08_1)⟩, ⟨7, (61571 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 24051 20000 24611 12500 22289 20000 calc_s08_2)⟩, ⟨8, (174547 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 22983 20000 196963 100000 28031 25000 calc_s08_3)⟩, ⟨9, (19877 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 5271 5000 39419 20000 56619 50000 calc_s08_4)⟩, ⟨10, 2855, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 5271 5000 39419 20000 56619 50000 calc_s08_4)⟩, ⟨11, (16447 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 197209 100000 114127 100000 calc_s08_5)⟩, ⟨12, (4759 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 197209 100000 114127 100000 calc_s08_5)⟩, ⟨13, (2754 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 197209 100000 114127 100000 calc_s08_5)⟩, ⟨14, (1275 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 197209 100000 114127 100000 calc_s08_5)⟩]
theorem hw_r1_s08_2_l0_i0_ok : hw_r1_s08_2_l0_i0.all (QuarticHWEntryIgnition.check 20 (7 / 4) (21 / 10) none) = true := by native_decide
def rpp_r1_s08_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 20, (793 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e0 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 20, (13 / 800), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e1 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 20, (2501 / 100000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e2 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 20, (339 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e3 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 20, (49 / 1250), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e4 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 20, (97 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (1 : ℚ) / 20⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e5 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 20, (583 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (17 : ℚ) / 524288, (1 : ℚ) / 25⟩, ⟨(17 : ℚ) / 524288, (9 : ℚ) / 262144, (87 : ℚ) / 2000⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (239 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e6 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 20, (689 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 125⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (33 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (17 : ℚ) / 524288, (71 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 524288, (9 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (3 : ℚ) / 80⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (79 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (33 : ℚ) / 500⟩, ⟨(5 : ℚ) / 32768, (13 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (5 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (4 : ℚ) / 5⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e7 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 20, (201 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (15 : ℚ) / 524288, (7 : ℚ) / 250⟩, ⟨(15 : ℚ) / 524288, (1 : ℚ) / 32768, (29 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (67 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (21 : ℚ) / 500⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (33 : ℚ) / 500⟩, ⟨(23 : ℚ) / 131072, (13 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (19 : ℚ) / 250⟩, ⟨(1 : ℚ) / 4096, (7 : ℚ) / 16384, (171 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (17 : ℚ) / 100⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e8 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 20, (929 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (21 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (13 : ℚ) / 250⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (29 : ℚ) / 500⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (31 : ℚ) / 500⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (8 : ℚ) / 125⟩, ⟨(13 : ℚ) / 65536, (55 : ℚ) / 262144, (33 : ℚ) / 500⟩, ⟨(55 : ℚ) / 262144, (29 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (139 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (9 : ℚ) / 125⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (5 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e9 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 20, (213 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (63 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (107 : ℚ) / 2000⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (11 : ℚ) / 200⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (57 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (63 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 1024, (5 : ℚ) / 2048, (63 : ℚ) / 500⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e10 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (613 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e11 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (281 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e12 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 14, 10, (81 / 500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e13 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 12, 20, (1219 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 32768, (43 : ℚ) / 262144, (21 : ℚ) / 500⟩, ⟨(43 : ℚ) / 262144, (89 : ℚ) / 524288, (11 : ℚ) / 250⟩, ⟨(89 : ℚ) / 524288, (23 : ℚ) / 131072, (91 : ℚ) / 2000⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (23 : ℚ) / 500⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (19 : ℚ) / 400⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (27 : ℚ) / 500⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (29 : ℚ) / 500⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (31 : ℚ) / 500⟩, ⟨(7 : ℚ) / 16384, (17 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(17 : ℚ) / 32768, (5 : ℚ) / 8192, (39 : ℚ) / 500⟩, ⟨(5 : ℚ) / 8192, (13 : ℚ) / 16384, (43 : ℚ) / 500⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (49 : ℚ) / 500⟩, ⟨(1 : ℚ) / 1024, (7 : ℚ) / 4096, (27 : ℚ) / 250⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e14 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (281 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e15 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 14, 11, (81 / 500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e16 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 13, 20, (1393 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(5 : ℚ) / 32768, (13 : ℚ) / 65536, (37 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (27 : ℚ) / 500⟩, ⟨(7 : ℚ) / 16384, (17 : ℚ) / 32768, (123 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 32768, (5 : ℚ) / 8192, (17 : ℚ) / 250⟩, ⟨(5 : ℚ) / 8192, (43 : ℚ) / 65536, (9 : ℚ) / 125⟩, ⟨(43 : ℚ) / 65536, (23 : ℚ) / 32768, (19 : ℚ) / 250⟩, ⟨(23 : ℚ) / 32768, (13 : ℚ) / 16384, (79 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (21 : ℚ) / 250⟩, ⟨(1 : ℚ) / 1024, (11 : ℚ) / 8192, (23 : ℚ) / 250⟩, ⟨(11 : ℚ) / 8192, (7 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (93 : ℚ) / 500⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e17 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 14, 12, (81 / 500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e18 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (33 / 1250), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e19 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (339 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e20 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (21 / 500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e21 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (253 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e22 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (299 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e23 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (7 / 100), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e24 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (81 / 1000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e25 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (933 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e26 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1069 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e27 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (613 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e28 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 13, 1, (281 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e29 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (299 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e30 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (7 / 100), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e31 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (81 / 1000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e32 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (933 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e33 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1069 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e34 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (613 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e35 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 13, 5, (281 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e36 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (933 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e37 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1069 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e38 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (613 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e39 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (281 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e40 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (21 / 500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e41 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (253 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e42_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e42 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (299 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e43_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e43 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (7 / 100), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e44_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e44 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (81 / 1000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e45_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e45 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (933 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e46_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e46 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 11, 3, (1069 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e47_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e47 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 12, 3, (613 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e48_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e48 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (2003 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e49_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e49 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (33 / 1250), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e50_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e50 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (339 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e51_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e51 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (21 / 500), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e52_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e52 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (253 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e53_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e53 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (299 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e54_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e54 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (7 / 100), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e55_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e55 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (81 / 1000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e56_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e56 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e57 : QuarticRppEntryIgnition := ⟨.tang, 10, 0, (933 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e57_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e57 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e58 : QuarticRppEntryIgnition := ⟨.tang, 11, 0, (1069 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e58_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e58 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e59 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (339 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e59_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e59 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e60 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (21 / 500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e60_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e60 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e61 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (253 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e61_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e61 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e62 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (299 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e62_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e62 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e63 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (7 / 100), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e63_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e63 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e64 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (81 / 1000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e64_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e64 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e65 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (933 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e65_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e65 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e66 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (1069 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e66_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e66 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e67 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1069 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e67_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e67 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e68 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (81 / 1000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e68_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e68 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e69 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (933 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e69_ok : QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e69 = true := by native_decide
def rpp_r1_s08_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s08_2_l0_i0_e0, rpp_r1_s08_2_l0_i0_e1, rpp_r1_s08_2_l0_i0_e2, rpp_r1_s08_2_l0_i0_e3, rpp_r1_s08_2_l0_i0_e4, rpp_r1_s08_2_l0_i0_e5, rpp_r1_s08_2_l0_i0_e6, rpp_r1_s08_2_l0_i0_e7, rpp_r1_s08_2_l0_i0_e8, rpp_r1_s08_2_l0_i0_e9, rpp_r1_s08_2_l0_i0_e10, rpp_r1_s08_2_l0_i0_e11, rpp_r1_s08_2_l0_i0_e12, rpp_r1_s08_2_l0_i0_e13, rpp_r1_s08_2_l0_i0_e14, rpp_r1_s08_2_l0_i0_e15, rpp_r1_s08_2_l0_i0_e16, rpp_r1_s08_2_l0_i0_e17, rpp_r1_s08_2_l0_i0_e18, rpp_r1_s08_2_l0_i0_e19, rpp_r1_s08_2_l0_i0_e20, rpp_r1_s08_2_l0_i0_e21, rpp_r1_s08_2_l0_i0_e22, rpp_r1_s08_2_l0_i0_e23, rpp_r1_s08_2_l0_i0_e24, rpp_r1_s08_2_l0_i0_e25, rpp_r1_s08_2_l0_i0_e26, rpp_r1_s08_2_l0_i0_e27, rpp_r1_s08_2_l0_i0_e28, rpp_r1_s08_2_l0_i0_e29, rpp_r1_s08_2_l0_i0_e30, rpp_r1_s08_2_l0_i0_e31, rpp_r1_s08_2_l0_i0_e32, rpp_r1_s08_2_l0_i0_e33, rpp_r1_s08_2_l0_i0_e34, rpp_r1_s08_2_l0_i0_e35, rpp_r1_s08_2_l0_i0_e36, rpp_r1_s08_2_l0_i0_e37, rpp_r1_s08_2_l0_i0_e38, rpp_r1_s08_2_l0_i0_e39, rpp_r1_s08_2_l0_i0_e40, rpp_r1_s08_2_l0_i0_e41, rpp_r1_s08_2_l0_i0_e42, rpp_r1_s08_2_l0_i0_e43, rpp_r1_s08_2_l0_i0_e44, rpp_r1_s08_2_l0_i0_e45, rpp_r1_s08_2_l0_i0_e46, rpp_r1_s08_2_l0_i0_e47, rpp_r1_s08_2_l0_i0_e48, rpp_r1_s08_2_l0_i0_e49, rpp_r1_s08_2_l0_i0_e50, rpp_r1_s08_2_l0_i0_e51, rpp_r1_s08_2_l0_i0_e52, rpp_r1_s08_2_l0_i0_e53, rpp_r1_s08_2_l0_i0_e54, rpp_r1_s08_2_l0_i0_e55, rpp_r1_s08_2_l0_i0_e56, rpp_r1_s08_2_l0_i0_e57, rpp_r1_s08_2_l0_i0_e58, rpp_r1_s08_2_l0_i0_e59, rpp_r1_s08_2_l0_i0_e60, rpp_r1_s08_2_l0_i0_e61, rpp_r1_s08_2_l0_i0_e62, rpp_r1_s08_2_l0_i0_e63, rpp_r1_s08_2_l0_i0_e64, rpp_r1_s08_2_l0_i0_e65, rpp_r1_s08_2_l0_i0_e66, rpp_r1_s08_2_l0_i0_e67, rpp_r1_s08_2_l0_i0_e68, rpp_r1_s08_2_l0_i0_e69]
theorem rpp_r1_s08_2_l0_i0_ok : rpp_r1_s08_2_l0_i0.all (QuarticRppEntryIgnition.check 20 (7 / 4) (21 / 10) none) = true := by
  simp only [rpp_r1_s08_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s08_2_l0_i0_e0_ok, rpp_r1_s08_2_l0_i0_e1_ok, rpp_r1_s08_2_l0_i0_e2_ok, rpp_r1_s08_2_l0_i0_e3_ok, rpp_r1_s08_2_l0_i0_e4_ok, rpp_r1_s08_2_l0_i0_e5_ok, rpp_r1_s08_2_l0_i0_e6_ok, rpp_r1_s08_2_l0_i0_e7_ok, rpp_r1_s08_2_l0_i0_e8_ok, rpp_r1_s08_2_l0_i0_e9_ok, rpp_r1_s08_2_l0_i0_e10_ok, rpp_r1_s08_2_l0_i0_e11_ok, rpp_r1_s08_2_l0_i0_e12_ok, rpp_r1_s08_2_l0_i0_e13_ok, rpp_r1_s08_2_l0_i0_e14_ok, rpp_r1_s08_2_l0_i0_e15_ok, rpp_r1_s08_2_l0_i0_e16_ok, rpp_r1_s08_2_l0_i0_e17_ok, rpp_r1_s08_2_l0_i0_e18_ok, rpp_r1_s08_2_l0_i0_e19_ok, rpp_r1_s08_2_l0_i0_e20_ok, rpp_r1_s08_2_l0_i0_e21_ok, rpp_r1_s08_2_l0_i0_e22_ok, rpp_r1_s08_2_l0_i0_e23_ok, rpp_r1_s08_2_l0_i0_e24_ok, rpp_r1_s08_2_l0_i0_e25_ok, rpp_r1_s08_2_l0_i0_e26_ok, rpp_r1_s08_2_l0_i0_e27_ok, rpp_r1_s08_2_l0_i0_e28_ok, rpp_r1_s08_2_l0_i0_e29_ok, rpp_r1_s08_2_l0_i0_e30_ok, rpp_r1_s08_2_l0_i0_e31_ok, rpp_r1_s08_2_l0_i0_e32_ok, rpp_r1_s08_2_l0_i0_e33_ok, rpp_r1_s08_2_l0_i0_e34_ok, rpp_r1_s08_2_l0_i0_e35_ok, rpp_r1_s08_2_l0_i0_e36_ok, rpp_r1_s08_2_l0_i0_e37_ok, rpp_r1_s08_2_l0_i0_e38_ok, rpp_r1_s08_2_l0_i0_e39_ok, rpp_r1_s08_2_l0_i0_e40_ok, rpp_r1_s08_2_l0_i0_e41_ok, rpp_r1_s08_2_l0_i0_e42_ok, rpp_r1_s08_2_l0_i0_e43_ok, rpp_r1_s08_2_l0_i0_e44_ok, rpp_r1_s08_2_l0_i0_e45_ok, rpp_r1_s08_2_l0_i0_e46_ok, rpp_r1_s08_2_l0_i0_e47_ok, rpp_r1_s08_2_l0_i0_e48_ok, rpp_r1_s08_2_l0_i0_e49_ok, rpp_r1_s08_2_l0_i0_e50_ok, rpp_r1_s08_2_l0_i0_e51_ok, rpp_r1_s08_2_l0_i0_e52_ok, rpp_r1_s08_2_l0_i0_e53_ok, rpp_r1_s08_2_l0_i0_e54_ok, rpp_r1_s08_2_l0_i0_e55_ok, rpp_r1_s08_2_l0_i0_e56_ok, rpp_r1_s08_2_l0_i0_e57_ok, rpp_r1_s08_2_l0_i0_e58_ok, rpp_r1_s08_2_l0_i0_e59_ok, rpp_r1_s08_2_l0_i0_e60_ok, rpp_r1_s08_2_l0_i0_e61_ok, rpp_r1_s08_2_l0_i0_e62_ok, rpp_r1_s08_2_l0_i0_e63_ok, rpp_r1_s08_2_l0_i0_e64_ok, rpp_r1_s08_2_l0_i0_e65_ok, rpp_r1_s08_2_l0_i0_e66_ok, rpp_r1_s08_2_l0_i0_e67_ok, rpp_r1_s08_2_l0_i0_e68_ok, rpp_r1_s08_2_l0_i0_e69_ok]
end LonelyRunner.StagedCellsN2Delta21
