
import LonelyRunner.Sieve.StagedCellsN2Delta18_Base


namespace LonelyRunner.StagedCellsN2Delta18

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

def calc_s10_0 : QuarticCalcNegCert := ⟨(2439 : ℚ) / 50000, (4881 : ℚ) / 100000, 8, (39333 : ℚ) / 50000, (7867 : ℚ) / 10000, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s10_1 : QuarticCalcNegCert := ⟨(559 : ℚ) / 4000, (6989 : ℚ) / 50000, 8, (7291 : ℚ) / 10000, (4557 : ℚ) / 6250, 4, (49283 : ℚ) / 50000, (9857 : ℚ) / 10000, 4⟩
def calc_s10_2 : QuarticCalcNegCert := ⟨(18231 : ℚ) / 100000, (9117 : ℚ) / 50000, 8, (17837 : ℚ) / 25000, (1427 : ℚ) / 2000, 4, (47561 : ℚ) / 50000, (47563 : ℚ) / 50000, 4⟩
def calc_s10_3 : QuarticCalcNegCert := ⟨(22313 : ℚ) / 100000, (5579 : ℚ) / 25000, 8, (2192 : ℚ) / 3125, (35073 : ℚ) / 50000, 4, (23147 : ℚ) / 25000, (5787 : ℚ) / 6250, 4⟩
def calc_s10_4 : QuarticCalcPosCert := ⟨(0 : ℚ), (0 : ℚ), 1, false, (11111 : ℚ) / 12500, (8889 : ℚ) / 10000, 4⟩
def lmin_s10_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s10_1 : LagrangeMinCert := ⟨(15 : ℚ) / 4, (59 : ℚ) / 64, (119 : ℚ) / 128, 4, (16 : ℚ) / 79⟩
def lmin_s10_2 : LagrangeMinCert := ⟨(4 : ℚ), (117 : ℚ) / 128, (59 : ℚ) / 64, 4, (7 : ℚ) / 37⟩
def lmin_s10_3 : LagrangeMinCert := ⟨(31 : ℚ) / 4, (107 : ℚ) / 128, (27 : ℚ) / 32, 4, (5 : ℚ) / 53⟩
def lmin_s10_4 : LagrangeMinCert := ⟨(35 : ℚ) / 4, (53 : ℚ) / 64, (107 : ℚ) / 128, 4, (12 : ℚ) / 145⟩
def lmin_s10_5 : LagrangeMinCert := ⟨(39 : ℚ) / 4, (13 : ℚ) / 16, (105 : ℚ) / 128, 4, (2 : ℚ) / 27⟩
def lmin_s10_6 : LagrangeMinCert := ⟨(43 : ℚ) / 4, (103 : ℚ) / 128, (13 : ℚ) / 16, 4, (1 : ℚ) / 15⟩
def lmin_s10_7 : LagrangeMinCert := ⟨(12 : ℚ), (101 : ℚ) / 128, (51 : ℚ) / 64, 4, (5 : ℚ) / 84⟩
def lmin_s10_8 : LagrangeMinCert := ⟨(13 : ℚ), (25 : ℚ) / 32, (101 : ℚ) / 128, 4, (4 : ℚ) / 73⟩
def lmin_s10_9 : LagrangeMinCert := ⟨(27 : ℚ) / 2, (25 : ℚ) / 32, (101 : ℚ) / 128, 4, (1 : ℚ) / 19⟩
def lmin_s10_10 : LagrangeMinCert := ⟨(61 : ℚ) / 4, (49 : ℚ) / 64, (99 : ℚ) / 128, 4, (5 : ℚ) / 108⟩
def lmin_s10_11 : LagrangeMinCert := ⟨(17 : ℚ), (97 : ℚ) / 128, (49 : ℚ) / 64, 4, (5 : ℚ) / 121⟩
def lmin_s10_12 : LagrangeMinCert := ⟨(19 : ℚ), (95 : ℚ) / 128, (3 : ℚ) / 4, 4, (4 : ℚ) / 109⟩
def lmin_s10_13 : LagrangeMinCert := ⟨(20 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 4, (3 : ℚ) / 86⟩
def lmin_s10_14 : LagrangeMinCert := ⟨(21 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 4, (5 : ℚ) / 151⟩
def lmin_s10_15 : LagrangeMinCert := ⟨(22 : ℚ), (93 : ℚ) / 128, (47 : ℚ) / 64, 4, (3 : ℚ) / 95⟩
def lmin_s10_16 : LagrangeMinCert := ⟨(23 : ℚ), (93 : ℚ) / 128, (47 : ℚ) / 64, 4, (4 : ℚ) / 133⟩
def lmin_s10_17 : LagrangeMinCert := ⟨(24 : ℚ), (23 : ℚ) / 32, (93 : ℚ) / 128, 4, (3 : ℚ) / 104⟩
def lmin_s10_18 : LagrangeMinCert := ⟨(26 : ℚ), (91 : ℚ) / 128, (23 : ℚ) / 32, 4, (3 : ℚ) / 113⟩
def lmin_s10_19 : LagrangeMinCert := ⟨(28 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (4 : ℚ) / 163⟩
def lmin_s10_20 : LagrangeMinCert := ⟨(29 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (3 : ℚ) / 127⟩
def lmin_s10_21 : LagrangeMinCert := ⟨(31 : ℚ), (89 : ℚ) / 128, (45 : ℚ) / 64, 4, (3 : ℚ) / 136⟩
def lmin_s10_22 : LagrangeMinCert := ⟨(32 : ℚ), (89 : ℚ) / 128, (45 : ℚ) / 64, 4, (4 : ℚ) / 187⟩
def lmin_s10_23 : LagrangeMinCert := ⟨(35 : ℚ), (11 : ℚ) / 16, (89 : ℚ) / 128, 4, (2 : ℚ) / 103⟩
def lmin_s10_24 : LagrangeMinCert := ⟨(36 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 4, (1 : ℚ) / 53⟩
def lmin_s10_25 : LagrangeMinCert := ⟨(38 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 4, (1 : ℚ) / 56⟩
def lmin_s10_26 : LagrangeMinCert := ⟨(42 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (1 : ℚ) / 62⟩
def lmin_s10_27 : LagrangeMinCert := ⟨(43 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 191⟩
def lmin_s10_28 : LagrangeMinCert := ⟨(44 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 196⟩
def lmin_s10_29 : LagrangeMinCert := ⟨(45 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 200⟩
def lmin_s10_30 : LagrangeMinCert := ⟨(47 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (1 : ℚ) / 70⟩
def lmin_s10_31 : LagrangeMinCert := ⟨(49 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (1 : ℚ) / 73⟩
def lmin_s10_32 : LagrangeMinCert := ⟨(50 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (2 : ℚ) / 149⟩
def lmin_s10_33 : LagrangeMinCert := ⟨(54 : ℚ), (83 : ℚ) / 128, (21 : ℚ) / 32, 4, (3 : ℚ) / 242⟩
def lmin_s10_34 : LagrangeMinCert := ⟨(55 : ℚ), (83 : ℚ) / 128, (21 : ℚ) / 32, 4, (3 : ℚ) / 247⟩
def lmin_s10_35 : LagrangeMinCert := ⟨(57 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 4, (2 : ℚ) / 171⟩
def lmin_s10_36 : LagrangeMinCert := ⟨(59 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 4, (2 : ℚ) / 177⟩
def lmin_s10_37 : LagrangeMinCert := ⟨(63 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (1 : ℚ) / 95⟩
def lmin_s10_38 : LagrangeMinCert := ⟨(65 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (1 : ℚ) / 98⟩
def lmin_s10_39 : LagrangeMinCert := ⟨(67 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (2 : ℚ) / 203⟩
def lmin_s10_40 : LagrangeMinCert := ⟨(71 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (2 : ℚ) / 215⟩
def lmin_s10_41 : LagrangeMinCert := ⟨(96 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 147⟩
def lmin_s10_42 : LagrangeMinCert := ⟨(101 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 155⟩
def lmin_s10_43 : LagrangeMinCert := ⟨(109 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 168⟩
def lmin_s10_44 : LagrangeMinCert := ⟨(111 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 171⟩
def lmin_s10_45 : LagrangeMinCert := ⟨(133 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 206⟩
def lmin_s10_46 : LagrangeMinCert := ⟨(135 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 209⟩
def lmin_s10_47 : LagrangeMinCert := ⟨(144 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 223⟩
def lmin_s10_48 : LagrangeMinCert := ⟨(152 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 236⟩
def lmin_s10_49 : LagrangeMinCert := ⟨(163 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 253⟩
def lmin_s10_50 : LagrangeMinCert := ⟨(164 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 256⟩
def lmin_s10_51 : LagrangeMinCert := ⟨(170 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 265⟩
def lmin_s10_52 : LagrangeMinCert := ⟨(171 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 267⟩
def lmin_s10_53 : LagrangeMinCert := ⟨(174 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 271⟩
def lmin_s10_54 : LagrangeMinCert := ⟨(177 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 276⟩
def lmin_s10_55 : LagrangeMinCert := ⟨(182 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 285⟩
def lmin_s10_56 : LagrangeMinCert := ⟨(190 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 297⟩
def lmin_s10_57 : LagrangeMinCert := ⟨(193 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 302⟩
def lmin_s10_58 : LagrangeMinCert := ⟨(200 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 313⟩
def lmin_s10_59 : LagrangeMinCert := ⟨(210 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 330⟩
def lmin_s10_60 : LagrangeMinCert := ⟨(220 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 345⟩
def lmin_s10_61 : LagrangeMinCert := ⟨(230 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 362⟩
def lmin_s10_62 : LagrangeMinCert := ⟨(250 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 394⟩
def lmin_s10_63 : LagrangeMinCert := ⟨(260 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 411⟩
def lmin_s10_64 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s10_65 : LagrangeMinCert := ⟨(280 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 442⟩
def lmin_s10_66 : LagrangeMinCert := ⟨(290 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 460⟩
def lmin_s10_67 : LagrangeMinCert := ⟨(300 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 475⟩
def lmin_s10_68 : LagrangeMinCert := ⟨(310 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 491⟩
def lmin_s10_69 : LagrangeMinCert := ⟨(320 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 510⟩
def lmin_s10_70 : LagrangeMinCert := ⟨(350 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 556⟩
def lmin_s10_71 : LagrangeMinCert := ⟨(360 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 575⟩
def lmin_s10_72 : LagrangeMinCert := ⟨(370 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 590⟩
def lmin_s10_73 : LagrangeMinCert := ⟨(390 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 622⟩
def lmin_s10_74 : LagrangeMinCert := ⟨(410 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 657⟩
def lmin_s10_75 : LagrangeMinCert := ⟨(420 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 672⟩
def lmin_s10_76 : LagrangeMinCert := ⟨(440 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 704⟩
def lmin_s10_77 : LagrangeMinCert := ⟨(470 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 755⟩
def lmin_s10_78 : LagrangeMinCert := ⟨(480 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 770⟩
def lmin_s10_79 : LagrangeMinCert := ⟨(490 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 786⟩
def lmin_s10_80 : LagrangeMinCert := ⟨(500 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 802⟩
def lmin_s10_81 : LagrangeMinCert := ⟨(540 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 869⟩
def lmin_s10_82 : LagrangeMinCert := ⟨(550 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 885⟩
def lmin_s10_83 : LagrangeMinCert := ⟨(560 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 901⟩
def lmin_s10_84 : LagrangeMinCert := ⟨(590 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 954⟩
def lmin_s10_85 : LagrangeMinCert := ⟨(610 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 985⟩
def lmin_s10_86 : LagrangeMinCert := ⟨(640 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1033⟩
def lmin_s10_87 : LagrangeMinCert := ⟨(650 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1050⟩
def lmin_s10_88 : LagrangeMinCert := ⟨(660 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1072⟩
def lmin_s10_89 : LagrangeMinCert := ⟨(670 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1087⟩
def lmin_s10_90 : LagrangeMinCert := ⟨(710 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1150⟩
def lmin_s10_91 : LagrangeMinCert := ⟨(750 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1222⟩
def lmin_s10_92 : LagrangeMinCert := ⟨(760 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1238⟩
def lmin_s10_93 : LagrangeMinCert := ⟨(770 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1253⟩
def lmin_s10_94 : LagrangeMinCert := ⟨(790 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1284⟩
def lmin_s10_95 : LagrangeMinCert := ⟨(810 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1316⟩
def lmin_s10_96 : LagrangeMinCert := ⟨(830 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1348⟩
def lmin_s10_97 : LagrangeMinCert := ⟨(880 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1436⟩
def lmin_s10_98 : LagrangeMinCert := ⟨(890 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1451⟩
def lmin_s10_99 : LagrangeMinCert := ⟨(900 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1467⟩
def lmin_s10_100 : LagrangeMinCert := ⟨(930 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1515⟩
def lmin_s10_101 : LagrangeMinCert := ⟨(940 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1531⟩
def lmin_s10_102 : LagrangeMinCert := ⟨(960 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1564⟩
def lmin_s10_103 : LagrangeMinCert := ⟨(980 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1607⟩
def lmin_s10_104 : LagrangeMinCert := ⟨(990 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1622⟩
def lmin_s10_105 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s10_106 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s10_107 : LagrangeMinCert := ⟨(1200 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 4, (1 : ℚ) / 1967⟩
def lmin_s10_108 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s10_109 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s10_110 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s10_111 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s10_112 : LagrangeMinCert := ⟨(1700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2824⟩
def lmin_s10_113 : LagrangeMinCert := ⟨(1800 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2977⟩
def lmin_s10_114 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s10_115 : LagrangeMinCert := ⟨(2000 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3327⟩
def lmin_s10_116 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s10_117 : LagrangeMinCert := ⟨(2200 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3643⟩
def lmin_s10_118 : LagrangeMinCert := ⟨(2300 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3841⟩
def lmin_s10_119 : LagrangeMinCert := ⟨(2400 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3993⟩
def lmin_s10_120 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s10_121 : LagrangeMinCert := ⟨(2600 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4317⟩
def lmin_s10_122 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s10_123 : LagrangeMinCert := ⟨(2900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4829⟩
def lmin_s10_124 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s10_125 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s10_126 : LagrangeMinCert := ⟨(3400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5675⟩
def lmin_s10_127 : LagrangeMinCert := ⟨(3700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6223⟩
def lmin_s10_128 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s10_129 : LagrangeMinCert := ⟨(3900 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6531⟩
def lmin_s10_130 : LagrangeMinCert := ⟨(4000 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6691⟩
def lmin_s10_131 : LagrangeMinCert := ⟨(4100 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6854⟩
def lmin_s10_132 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s10_133 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s10_134 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s10_135 : LagrangeMinCert := ⟨(4600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7720⟩
def lmin_s10_136 : LagrangeMinCert := ⟨(4700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7880⟩
def lmin_s10_137 : LagrangeMinCert := ⟨(4800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8043⟩
def lmin_s10_138 : LagrangeMinCert := ⟨(4900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8209⟩
def lmin_s10_139 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s10_140 : LagrangeMinCert := ⟨(5300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8931⟩
def lmin_s10_141 : LagrangeMinCert := ⟨(5500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9244⟩
def lmin_s10_142 : LagrangeMinCert := ⟨(5800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9736⟩
def lmin_s10_143 : LagrangeMinCert := ⟨(6000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10183⟩
def lmin_s10_144 : LagrangeMinCert := ⟨(6100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10332⟩
def lmin_s10_145 : LagrangeMinCert := ⟨(6200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10483⟩
def lmin_s10_146 : LagrangeMinCert := ⟨(6300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10636⟩
def lmin_s10_147 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s10_148 : LagrangeMinCert := ⟨(6500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10949⟩
def lmin_s10_149 : LagrangeMinCert := ⟨(6600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11109⟩
def lmin_s10_150 : LagrangeMinCert := ⟨(6700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11272⟩
def lmin_s10_151 : LagrangeMinCert := ⟨(6800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11436⟩
def lmin_s10_152 : LagrangeMinCert := ⟨(7400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12535⟩
def lmin_s10_153 : LagrangeMinCert := ⟨(7600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12843⟩
def lmin_s10_154 : LagrangeMinCert := ⟨(7700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13000⟩
def lmin_s10_155 : LagrangeMinCert := ⟨(7800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13158⟩
def lmin_s10_156 : LagrangeMinCert := ⟨(8200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13813⟩
def lmin_s10_157 : LagrangeMinCert := ⟨(8400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14153⟩
def lmin_s10_158 : LagrangeMinCert := ⟨(8600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14644⟩
def lmin_s10_159 : LagrangeMinCert := ⟨(8700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14793⟩
def lmin_s10_160 : LagrangeMinCert := ⟨(9100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15404⟩
def lmin_s10_161 : LagrangeMinCert := ⟨(9200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15560⟩
def lmin_s10_162 : LagrangeMinCert := ⟨(9500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16040⟩
def lmin_s10_163 : LagrangeMinCert := ⟨(9600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16203⟩
def lmin_s10_164 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s10_165 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s10_166 : LagrangeMinCert := ⟨(12000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 20273⟩
def lmin_s10_167 : LagrangeMinCert := ⟨(13000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 22104⟩
def lmin_s10_168 : LagrangeMinCert := ⟨(14000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 23690⟩
def lmin_s10_169 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s10_170 : LagrangeMinCert := ⟨(16000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 27203⟩
def lmin_s10_171 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s10_172 : LagrangeMinCert := ⟨(18000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 30483⟩
def lmin_s10_173 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s10_174 : LagrangeMinCert := ⟨(20000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 33971⟩
def lmin_s10_175 : LagrangeMinCert := ⟨(21000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 35589⟩
def lmin_s10_176 : LagrangeMinCert := ⟨(22000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 37283⟩
def lmin_s10_177 : LagrangeMinCert := ⟨(23000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 39352⟩
def lmin_s10_178 : LagrangeMinCert := ⟨(24000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 40868⟩
def lmin_s10_179 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s10_180 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s10_181 : LagrangeMinCert := ⟨(27000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 45777⟩
def lmin_s10_182 : LagrangeMinCert := ⟨(28000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 48026⟩
def lmin_s10_183 : LagrangeMinCert := ⟨(29000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 49516⟩
def lmin_s10_184 : LagrangeMinCert := ⟨(30000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 51052⟩
def lmin_s10_185 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s10_186 : LagrangeMinCert := ⟨(32000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 54269⟩
def lmin_s10_187 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s10_188 : LagrangeMinCert := ⟨(34000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 58541⟩
def lmin_s10_189 : LagrangeMinCert := ⟨(35000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 59995⟩
def lmin_s10_190 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s10_191 : LagrangeMinCert := ⟨(38000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 64579⟩
def lmin_s10_192 : LagrangeMinCert := ⟨(39000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 66183⟩
def lmin_s10_193 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s10_194 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s10_195 : LagrangeMinCert := ⟨(42000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 72467⟩
def lmin_s10_196 : LagrangeMinCert := ⟨(43000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 73900⟩
def lmin_s10_197 : LagrangeMinCert := ⟨(44000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 75361⟩
def lmin_s10_198 : LagrangeMinCert := ⟨(45000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 76852⟩
def lmin_s10_199 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s10_200 : LagrangeMinCert := ⟨(47000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 79921⟩
def lmin_s10_201 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s10_202 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s10_203 : LagrangeMinCert := ⟨(50000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 84756⟩
def lmin_s10_204 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s10_205 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s10_206 : LagrangeMinCert := ⟨(54000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 92809⟩
def lmin_s10_207 : LagrangeMinCert := ⟨(55000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 94260⟩
def lmin_s10_208 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s10_209 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s10_210 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s10_211 : LagrangeMinCert := ⟨(61000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 103457⟩
def lmin_s10_212 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s10_213 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s10_214 : LagrangeMinCert := ⟨(64000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 108386⟩
def lmin_s10_215 : LagrangeMinCert := ⟨(65000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 110081⟩
def lmin_s10_216 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s10_217 : LagrangeMinCert := ⟨(67000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 115504⟩
def lmin_s10_218 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s10_219 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s10_220 : LagrangeMinCert := ⟨(70000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 119812⟩
def lmin_s10_221 : LagrangeMinCert := ⟨(71000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 121283⟩
def lmin_s10_222 : LagrangeMinCert := ⟨(72000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 122773⟩
def lmin_s10_223 : LagrangeMinCert := ⟨(73000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 124280⟩
def lmin_s10_224 : LagrangeMinCert := ⟨(76000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 128916⟩
def lmin_s10_225 : LagrangeMinCert := ⟨(79000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 133724⟩
def lmin_s10_226 : LagrangeMinCert := ⟨(80000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 135366⟩
def lmin_s10_227 : LagrangeMinCert := ⟨(81000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 137028⟩
def lmin_s10_228 : LagrangeMinCert := ⟨(82000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 138711⟩
def lmin_s10_229 : LagrangeMinCert := ⟨(83000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 140414⟩
def lmin_s10_230 : LagrangeMinCert := ⟨(84000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 142139⟩
def lmin_s10_231 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s10_232 : LagrangeMinCert := ⟨(88000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 150824⟩
def lmin_s10_233 : LagrangeMinCert := ⟨(89000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 152268⟩
def lmin_s10_234 : LagrangeMinCert := ⟨(91000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 155198⟩
def lmin_s10_235 : LagrangeMinCert := ⟨(93000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 158183⟩
def lmin_s10_236 : LagrangeMinCert := ⟨(95000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 161227⟩
def lmin_s10_237 : LagrangeMinCert := ⟨(97000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 164328⟩
def lmin_s10_238 : LagrangeMinCert := ⟨(98000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 165901⟩
def lmin_s10_239 : LagrangeMinCert := ⟨(100000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 169093⟩
def lmin_s10_240 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s10_241 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s10_242 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s10_243 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s10_244 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s10_245 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s10_246 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s10_247 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s10_248 : LagrangeMinCert := ⟨(190000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 366434⟩
def lmin_s10_249 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s10_250 : LagrangeMinCert := ⟨(210000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 406535⟩
def lmin_s10_251 : LagrangeMinCert := ⟨(220000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 424404⟩
def lmin_s10_252 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s10_253 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s10_254 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s10_255 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s10_256 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s10_257 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s10_258 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s10_259 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s10_260 : LagrangeMinCert := ⟨(310000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 597872⟩
def lmin_s10_261 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s10_262 : LagrangeMinCert := ⟨(330000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 638763⟩
def lmin_s10_263 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s10_264 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s10_265 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s10_266 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s10_267 : LagrangeMinCert := ⟨(380000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 736316⟩
def lmin_s10_268 : LagrangeMinCert := ⟨(390000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 754266⟩
def lmin_s10_269 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s10_270 : LagrangeMinCert := ⟨(410000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 791488⟩
def lmin_s10_271 : LagrangeMinCert := ⟨(420000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 810782⟩
def lmin_s10_272 : LagrangeMinCert := ⟨(430000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 835765⟩
def lmin_s10_273 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s10_274 : LagrangeMinCert := ⟨(460000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 889277⟩
def lmin_s10_275 : LagrangeMinCert := ⟨(470000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 907865⟩
def lmin_s10_276 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s10_277 : LagrangeMinCert := ⟨(500000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 972474⟩
def lmin_s10_278 : LagrangeMinCert := ⟨(510000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 989854⟩
def lmin_s10_279 : LagrangeMinCert := ⟨(520000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1007545⟩
def lmin_s10_280 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s10_281 : LagrangeMinCert := ⟨(540000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1043880⟩
def lmin_s10_282 : LagrangeMinCert := ⟨(550000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1062536⟩
def lmin_s10_283 : LagrangeMinCert := ⟨(560000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1081525⟩
def lmin_s10_284 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s10_285 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s10_286 : LagrangeMinCert := ⟨(600000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1164159⟩
def lmin_s10_287 : LagrangeMinCert := ⟨(610000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1181895⟩
def lmin_s10_288 : LagrangeMinCert := ⟨(620000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1199901⟩
def lmin_s10_289 : LagrangeMinCert := ⟨(630000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1218181⟩
def lmin_s10_290 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s10_291 : LagrangeMinCert := ⟨(650000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1255580⟩
def lmin_s10_292 : LagrangeMinCert := ⟨(670000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1294127⟩
def lmin_s10_293 : LagrangeMinCert := ⟨(680000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1324584⟩
def lmin_s10_294 : LagrangeMinCert := ⟨(690000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1341732⟩
def lmin_s10_295 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s10_296 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s10_297 : LagrangeMinCert := ⟨(720000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1394520⟩
def lmin_s10_298 : LagrangeMinCert := ⟨(730000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1412573⟩
def lmin_s10_299 : LagrangeMinCert := ⟨(740000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1430860⟩
def lmin_s10_300 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s10_301 : LagrangeMinCert := ⟨(760000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1468147⟩
def lmin_s10_302 : LagrangeMinCert := ⟨(770000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1487153⟩
def lmin_s10_303 : LagrangeMinCert := ⟨(780000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1506405⟩
def lmin_s10_304 : LagrangeMinCert := ⟨(790000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1525906⟩
def lmin_s10_305 : LagrangeMinCert := ⟨(800000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1558572⟩
def lmin_s10_306 : LagrangeMinCert := ⟨(810000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1575661⟩
def lmin_s10_307 : LagrangeMinCert := ⟨(820000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1592938⟩
def lmin_s10_308 : LagrangeMinCert := ⟨(830000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1610404⟩
def lmin_s10_309 : LagrangeMinCert := ⟨(850000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1645912⟩
def lmin_s10_310 : LagrangeMinCert := ⟨(870000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1682203⟩
def lmin_s10_311 : LagrangeMinCert := ⟨(880000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1700647⟩
def lmin_s10_312 : LagrangeMinCert := ⟨(890000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1719294⟩
def lmin_s10_313 : LagrangeMinCert := ⟨(900000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1738144⟩
def lmin_s10_314 : LagrangeMinCert := ⟨(910000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1757202⟩
def lmin_s10_315 : LagrangeMinCert := ⟨(920000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1776468⟩
def lmin_s10_316 : LagrangeMinCert := ⟨(930000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1795946⟩
def lmin_s10_317 : LagrangeMinCert := ⟨(950000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1849493⟩
def lmin_s10_318 : LagrangeMinCert := ⟨(960000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1866608⟩
def lmin_s10_319 : LagrangeMinCert := ⟨(970000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1883883⟩
def lmin_s10_320 : LagrangeMinCert := ⟨(980000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1901316⟩
def lmin_s10_321 : LagrangeMinCert := ⟨(990000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1918912⟩
def lmin_s10_322 : LagrangeMinCert := ⟨(1000000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1936670⟩
def lmin_s10_323 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s10_324 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s10_325 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s10_326 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s10_327 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s10_328 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s10_329 : LagrangeMinCert := ⟨(1700000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3285866⟩
def lmin_s10_330 : LagrangeMinCert := ⟨(1800000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3469027⟩
def lmin_s10_331 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s10_332 : LagrangeMinCert := ⟨(2000000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3869565⟩
def lmin_s10_333 : LagrangeMinCert := ⟨(2100000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4048027⟩
def lmin_s10_334 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s10_335 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s10_336 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s10_337 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s10_338 : LagrangeMinCert := ⟨(2700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5191014⟩
def lmin_s10_339 : LagrangeMinCert := ⟨(2800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5433943⟩
def lmin_s10_340 : LagrangeMinCert := ⟨(2900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5603486⟩
def lmin_s10_341 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s10_342 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s10_343 : LagrangeMinCert := ⟨(3200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6144505⟩
def lmin_s10_344 : LagrangeMinCert := ⟨(3300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6336208⟩
def lmin_s10_345 : LagrangeMinCert := ⟨(3400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6592372⟩
def lmin_s10_346 : LagrangeMinCert := ⟨(3600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6932806⟩
def lmin_s10_347 : LagrangeMinCert := ⟨(3700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7109557⟩
def lmin_s10_348 : LagrangeMinCert := ⟨(3900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7476687⟩
def lmin_s10_349 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s10_350 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s10_351 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s10_352 : LagrangeMinCert := ⟨(4300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8288795⟩
def lmin_s10_353 : LagrangeMinCert := ⟨(4400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8460649⟩
def lmin_s10_354 : LagrangeMinCert := ⟨(4500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8636065⟩
def lmin_s10_355 : LagrangeMinCert := ⟨(4700000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8997880⟩
def lmin_s10_356 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s10_357 : LagrangeMinCert := ⟨(4900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9374846⟩
def lmin_s10_358 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s10_359 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s10_360 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s10_361 : LagrangeMinCert := ⟨(5300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10195652⟩
def lmin_s10_362 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s10_363 : LagrangeMinCert := ⟨(5600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10717382⟩
def lmin_s10_364 : LagrangeMinCert := ⟨(5700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10897157⟩
def lmin_s10_365 : LagrangeMinCert := ⟨(5800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11079946⟩
def lmin_s10_366 : LagrangeMinCert := ⟨(5900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11265800⟩
def lmin_s10_367 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s10_368 : LagrangeMinCert := ⟨(6200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 11999328⟩
def lmin_s10_369 : LagrangeMinCert := ⟨(6400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12325428⟩
def lmin_s10_370 : LagrangeMinCert := ⟨(6500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12491786⟩
def lmin_s10_371 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s10_372 : LagrangeMinCert := ⟨(6800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13004447⟩
def lmin_s10_373 : LagrangeMinCert := ⟨(7000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13357853⟩
def lmin_s10_374 : LagrangeMinCert := ⟨(7100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13538139⟩
def lmin_s10_375 : LagrangeMinCert := ⟨(7500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14283939⟩
def lmin_s10_376 : LagrangeMinCert := ⟨(7600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14716048⟩
def lmin_s10_377 : LagrangeMinCert := ⟨(7800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15035524⟩
def lmin_s10_378 : LagrangeMinCert := ⟨(8000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15361934⟩
def lmin_s10_379 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s10_380 : LagrangeMinCert := ⟨(8800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16739961⟩
def lmin_s10_381 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s10_382 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s10_383 : LagrangeMinCert := ⟨(9400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17853978⟩
def lmin_s10_384 : LagrangeMinCert := ⟨(9500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18356430⟩
def lmin_s10_385 : LagrangeMinCert := ⟨(10000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 19157729⟩
def lmin_s10_386 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s10_387 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s10_388 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s10_389 : LagrangeMinCert := ⟨(14000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 26456926⟩
def lmin_s10_390 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s10_391 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s10_392 : LagrangeMinCert := ⟨(18000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 33869477⟩
def lmin_s10_393 : LagrangeMinCert := ⟨(19000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 35712112⟩
def lmin_s10_394 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s10_395 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s10_396 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s10_397 : LagrangeMinCert := ⟨(25000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 47699722⟩
def lmin_s10_398 : LagrangeMinCert := ⟨(26000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 49242651⟩
def lmin_s10_399 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s10_400 : LagrangeMinCert := ⟨(29000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 54177302⟩
def lmin_s10_401 : LagrangeMinCert := ⟨(30000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 55929684⟩
def lmin_s10_402 : LagrangeMinCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 60996854⟩
def lmin_s10_403 : LagrangeMinCert := ⟨(36000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 67238914⟩
def lmin_s10_404 : LagrangeMinCert := ⟨(37000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 68896761⟩
def lmin_s10_405 : LagrangeMinCert := ⟨(40000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 74119515⟩
def lmin_s10_406 : LagrangeMinCert := ⟨(41000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 75946939⟩
def lmin_s10_407 : LagrangeMinCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 79672826⟩
def lmin_s10_408 : LagrangeMinCert := ⟨(45000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 84209681⟩
def lmin_s10_409 : LagrangeMinCert := ⟨(46000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 85778650⟩
def lmin_s10_410 : LagrangeMinCert := ⟨(47000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 87376843⟩
def lmin_s10_411 : LagrangeMinCert := ⟨(48000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 89004803⟩
def lmin_s10_412 : LagrangeMinCert := ⟨(49000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 90663083⟩
def lmin_s10_413 : LagrangeMinCert := ⟨(53000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 97610847⟩
def lmin_s10_414 : LagrangeMinCert := ⟨(54000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 99429401⟩
def lmin_s10_415 : LagrangeMinCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 104065238⟩
def lmin_s10_416 : LagrangeMinCert := ⟨(60000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 111526622⟩
def lmin_s10_417 : LagrangeMinCert := ⟨(68000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 124593053⟩
def lmin_s10_418 : LagrangeMinCert := ⟨(71000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 129878283⟩
def lmin_s10_419 : LagrangeMinCert := ⟨(72000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 131689364⟩
def lmin_s10_420 : LagrangeMinCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 140467903⟩
def lmin_s10_421 : LagrangeMinCert := ⟨(81000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 149401366⟩
def lmin_s10_422 : LagrangeMinCert := ⟨(91000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 165570351⟩
def lmin_s10_423 : LagrangeMinCert := ⟨(93000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 169008275⟩
def lmin_s10_424 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s10_425 : LagrangeMinCert := ⟨(130000000 : ℚ), (49 : ℚ) / 500, (981 : ℚ) / 10000, 4, (1 : ℚ) / 317632941⟩
def lmin_s10_426 : LagrangeMinCert := ⟨(160000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 391752284⟩
def lmin_s10_427 : LagrangeMinCert := ⟨(170000000 : ℚ), (947 : ℚ) / 10000, (237 : ℚ) / 2500, 4, (1 : ℚ) / 416493302⟩
def lmin_s10_428 : LagrangeMinCert := ⟨(180000000 : ℚ), (47 : ℚ) / 500, (941 : ℚ) / 10000, 4, (1 : ℚ) / 441244879⟩
def lmin_s10_429 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s10_430 : LagrangeMinCert := ⟨(220000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 540332998⟩
def lmin_s10_431 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s10_432 : LagrangeMinCert := ⟨(300000000 : ℚ), (441 : ℚ) / 5000, (883 : ℚ) / 10000, 4, (1 : ℚ) / 738944770⟩
def lmin_s10_433 : LagrangeMinCert := ⟨(390000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 962879106⟩
def lmin_s10_434 : LagrangeMinCert := ⟨(440000000 : ℚ), (21 : ℚ) / 250, (841 : ℚ) / 10000, 4, (1 : ℚ) / 1087462921⟩
def lmin_s10_435 : LagrangeMinCert := ⟨(460000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 1137338079⟩
def lmin_s10_436 : LagrangeMinCert := ⟨(470000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 1162263489⟩
def lmin_s10_437 : LagrangeMinCert := ⟨(490000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 1212144872⟩
def lmin_s10_438 : LagrangeMinCert := ⟨(510000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 1262076763⟩
def lmin_s10_439 : LagrangeMinCert := ⟨(530000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 1311992628⟩
def lmin_s10_440 : LagrangeMinCert := ⟨(540000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 1336961754⟩
def lmin_s10_441 : LagrangeMinCert := ⟨(650000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 1611762739⟩
def lmin_s10_442 : LagrangeMinCert := ⟨(730000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 1811757159⟩
def lmin_s10_443 : LagrangeMinCert := ⟨(920000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 2287458500⟩
def lmin_s10_444 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s10_445 : LagrangeMinCert := ⟨(1500000000 : ℚ), (719 : ℚ) / 10000, (9 : ℚ) / 125, 4, (1 : ℚ) / 3743046009⟩
def lmin_s10_446 : LagrangeMinCert := ⟨(1600000000 : ℚ), (713 : ℚ) / 10000, (357 : ℚ) / 5000, 4, (1 : ℚ) / 3994457653⟩
def lmin_s10_447 : LagrangeMinCert := ⟨(2300000000 : ℚ), (341 : ℚ) / 5000, (683 : ℚ) / 10000, 4, (1 : ℚ) / 5755911234⟩
def lmin_s10_448 : LagrangeMinCert := ⟨(4700000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 11814044246⟩
def lmin_s10_449 : LagrangeMinCert := ⟨(12000000000 : ℚ), (553 : ℚ) / 10000, (277 : ℚ) / 5000, 4, (1 : ℚ) / 30314615115⟩
def lmout_s10_0 : LagrangeMoutCert := ⟨(0 : ℚ), (113 : ℚ) / 128, (57 : ℚ) / 64, 1, (263104658380064637749556633925582848 : ℚ) / 31209709320485314764017124510323904157681⟩
def lmout_s10_1 : LagrangeMoutCert := ⟨(15 : ℚ) / 4, (89 : ℚ) / 128, (45 : ℚ) / 64, 2, (1 : ℚ) / 148355⟩
def lmout_s10_2 : LagrangeMoutCert := ⟨(4 : ℚ), (89 : ℚ) / 128, (45 : ℚ) / 64, 2, (1 : ℚ) / 149555⟩
def lmout_s10_3 : LagrangeMoutCert := ⟨(31 : ℚ) / 4, (21 : ℚ) / 32, (85 : ℚ) / 128, 2, (1 : ℚ) / 164138⟩
def lmout_s10_4 : LagrangeMoutCert := ⟨(35 : ℚ) / 4, (83 : ℚ) / 128, (21 : ℚ) / 32, 2, (1 : ℚ) / 167328⟩
def lmout_s10_5 : LagrangeMoutCert := ⟨(39 : ℚ) / 4, (41 : ℚ) / 64, (83 : ℚ) / 128, 2, (1 : ℚ) / 170320⟩
def lmout_s10_6 : LagrangeMoutCert := ⟨(43 : ℚ) / 4, (81 : ℚ) / 128, (41 : ℚ) / 64, 2, (1 : ℚ) / 173161⟩
def lmout_s10_7 : LagrangeMoutCert := ⟨(12 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 2, (1 : ℚ) / 176528⟩
def lmout_s10_8 : LagrangeMoutCert := ⟨(13 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 2, (1 : ℚ) / 179075⟩
def lmout_s10_9 : LagrangeMoutCert := ⟨(27 : ℚ) / 2, (79 : ℚ) / 128, (5 : ℚ) / 8, 2, (1 : ℚ) / 180323⟩
def lmout_s10_10 : LagrangeMoutCert := ⟨(61 : ℚ) / 4, (39 : ℚ) / 64, (79 : ℚ) / 128, 2, (1 : ℚ) / 184467⟩
def lmout_s10_11 : LagrangeMoutCert := ⟨(17 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 2, (1 : ℚ) / 188321⟩
def lmout_s10_12 : LagrangeMoutCert := ⟨(19 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 2, (1 : ℚ) / 192469⟩
def lmout_s10_13 : LagrangeMoutCert := ⟨(20 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 194498⟩
def lmout_s10_14 : LagrangeMoutCert := ⟨(21 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 196392⟩
def lmout_s10_15 : LagrangeMoutCert := ⟨(22 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 198305⟩
def lmout_s10_16 : LagrangeMoutCert := ⟨(23 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 200159⟩
def lmout_s10_17 : LagrangeMoutCert := ⟨(24 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 201920⟩
def lmout_s10_18 : LagrangeMoutCert := ⟨(26 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 205455⟩
def lmout_s10_19 : LagrangeMoutCert := ⟨(28 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 208730⟩
def lmout_s10_20 : LagrangeMoutCert := ⟨(29 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 210387⟩
def lmout_s10_21 : LagrangeMoutCert := ⟨(31 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 213490⟩
def lmout_s10_22 : LagrangeMoutCert := ⟨(32 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 215017⟩
def lmout_s10_23 : LagrangeMoutCert := ⟨(35 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 219469⟩
def lmout_s10_24 : LagrangeMoutCert := ⟨(36 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 220882⟩
def lmout_s10_25 : LagrangeMoutCert := ⟨(38 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 223734⟩
def lmout_s10_26 : LagrangeMoutCert := ⟨(42 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 2, (1 : ℚ) / 229050⟩
def lmout_s10_27 : LagrangeMoutCert := ⟨(43 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 2, (1 : ℚ) / 230374⟩
def lmout_s10_28 : LagrangeMoutCert := ⟨(44 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 231748⟩
def lmout_s10_29 : LagrangeMoutCert := ⟨(45 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 232950⟩
def lmout_s10_30 : LagrangeMoutCert := ⟨(47 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 235372⟩
def lmout_s10_31 : LagrangeMoutCert := ⟨(49 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 237819⟩
def lmout_s10_32 : LagrangeMoutCert := ⟨(50 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 239052⟩
def lmout_s10_33 : LagrangeMoutCert := ⟨(54 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 243634⟩
def lmout_s10_34 : LagrangeMoutCert := ⟨(55 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 244765⟩
def lmout_s10_35 : LagrangeMoutCert := ⟨(57 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 247044⟩
def lmout_s10_36 : LagrangeMoutCert := ⟨(59 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 249270⟩
def lmout_s10_37 : LagrangeMoutCert := ⟨(63 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 253436⟩
def lmout_s10_38 : LagrangeMoutCert := ⟨(65 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 255545⟩
def lmout_s10_39 : LagrangeMoutCert := ⟨(67 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 257690⟩
def lmout_s10_40 : LagrangeMoutCert := ⟨(71 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 261531⟩
def lmout_s10_41 : LagrangeMoutCert := ⟨(96 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 284015⟩
def lmout_s10_42 : LagrangeMoutCert := ⟨(101 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 288211⟩
def lmout_s10_43 : LagrangeMoutCert := ⟨(109 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 294466⟩
def lmout_s10_44 : LagrangeMoutCert := ⟨(111 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 296003⟩
def lmout_s10_45 : LagrangeMoutCert := ⟨(133 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 312162⟩
def lmout_s10_46 : LagrangeMoutCert := ⟨(135 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 313606⟩
def lmout_s10_47 : LagrangeMoutCert := ⟨(144 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 319663⟩
def lmout_s10_48 : LagrangeMoutCert := ⟨(152 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 324926⟩
def lmout_s10_49 : LagrangeMoutCert := ⟨(163 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 332056⟩
def lmout_s10_50 : LagrangeMoutCert := ⟨(164 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 332655⟩
def lmout_s10_51 : LagrangeMoutCert := ⟨(170 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 336270⟩
def lmout_s10_52 : LagrangeMoutCert := ⟨(171 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 336877⟩
def lmout_s10_53 : LagrangeMoutCert := ⟨(174 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 338703⟩
def lmout_s10_54 : LagrangeMoutCert := ⟨(177 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 340538⟩
def lmout_s10_55 : LagrangeMoutCert := ⟨(182 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 343898⟩
def lmout_s10_56 : LagrangeMoutCert := ⟨(190 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 348292⟩
def lmout_s10_57 : LagrangeMoutCert := ⟨(193 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 349954⟩
def lmout_s10_58 : LagrangeMoutCert := ⟨(200 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 353863⟩
def lmout_s10_59 : LagrangeMoutCert := ⟨(210 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 359524⟩
def lmout_s10_60 : LagrangeMoutCert := ⟨(220 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 365010⟩
def lmout_s10_61 : LagrangeMoutCert := ⟨(230 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 370137⟩
def lmout_s10_62 : LagrangeMoutCert := ⟨(250 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 380749⟩
def lmout_s10_63 : LagrangeMoutCert := ⟨(260 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 385434⟩
def lmout_s10_64 : LagrangeMoutCert := ⟨(270 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 390177⟩
def lmout_s10_65 : LagrangeMoutCert := ⟨(280 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 394978⟩
def lmout_s10_66 : LagrangeMoutCert := ⟨(290 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 400123⟩
def lmout_s10_67 : LagrangeMoutCert := ⟨(300 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 404426⟩
def lmout_s10_68 : LagrangeMoutCert := ⟨(310 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 408777⟩
def lmout_s10_69 : LagrangeMoutCert := ⟨(320 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 413174⟩
def lmout_s10_70 : LagrangeMoutCert := ⟨(350 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 426360⟩
def lmout_s10_71 : LagrangeMoutCert := ⟨(360 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 430360⟩
def lmout_s10_72 : LagrangeMoutCert := ⟨(370 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 434397⟩
def lmout_s10_73 : LagrangeMoutCert := ⟨(390 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 442585⟩
def lmout_s10_74 : LagrangeMoutCert := ⟨(410 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 450645⟩
def lmout_s10_75 : LagrangeMoutCert := ⟨(420 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 454323⟩
def lmout_s10_76 : LagrangeMoutCert := ⟨(440 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 461769⟩
def lmout_s10_77 : LagrangeMoutCert := ⟨(470 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 473477⟩
def lmout_s10_78 : LagrangeMoutCert := ⟨(480 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 476830⟩
def lmout_s10_79 : LagrangeMoutCert := ⟨(490 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 480206⟩
def lmout_s10_80 : LagrangeMoutCert := ⟨(500 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 483607⟩
def lmout_s10_81 : LagrangeMoutCert := ⟨(540 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 497452⟩
def lmout_s10_82 : LagrangeMoutCert := ⟨(550 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 501510⟩
def lmout_s10_83 : LagrangeMoutCert := ⟨(560 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 504584⟩
def lmout_s10_84 : LagrangeMoutCert := ⟨(590 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 513918⟩
def lmout_s10_85 : LagrangeMoutCert := ⟨(610 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 520237⟩
def lmout_s10_86 : LagrangeMoutCert := ⟨(640 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 529861⟩
def lmout_s10_87 : LagrangeMoutCert := ⟨(650 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 533703⟩
def lmout_s10_88 : LagrangeMoutCert := ⟨(660 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 536526⟩
def lmout_s10_89 : LagrangeMoutCert := ⟨(670 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 539364⟩
def lmout_s10_90 : LagrangeMoutCert := ⟨(710 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 550866⟩
def lmout_s10_91 : LagrangeMoutCert := ⟨(750 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 562614⟩
def lmout_s10_92 : LagrangeMoutCert := ⟨(760 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 566670⟩
def lmout_s10_93 : LagrangeMoutCert := ⟨(770 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 569250⟩
def lmout_s10_94 : LagrangeMoutCert := ⟨(790 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 574444⟩
def lmout_s10_95 : LagrangeMoutCert := ⟨(810 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 579686⟩
def lmout_s10_96 : LagrangeMoutCert := ⟨(830 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 584975⟩
def lmout_s10_97 : LagrangeMoutCert := ⟨(880 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 598411⟩
def lmout_s10_98 : LagrangeMoutCert := ⟨(890 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 601135⟩
def lmout_s10_99 : LagrangeMoutCert := ⟨(900 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 603872⟩
def lmout_s10_100 : LagrangeMoutCert := ⟨(930 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 612308⟩
def lmout_s10_101 : LagrangeMoutCert := ⟨(940 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 614700⟩
def lmout_s10_102 : LagrangeMoutCert := ⟨(960 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 619511⟩
def lmout_s10_103 : LagrangeMoutCert := ⟨(980 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 624359⟩
def lmout_s10_104 : LagrangeMoutCert := ⟨(990 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 626798⟩
def lmout_s10_105 : LagrangeMoutCert := ⟨(1000 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 629246⟩
def lmout_s10_106 : LagrangeMoutCert := ⟨(1100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 654728⟩
def lmout_s10_107 : LagrangeMoutCert := ⟨(1200 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 676931⟩
def lmout_s10_108 : LagrangeMoutCert := ⟨(1300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 700913⟩
def lmout_s10_109 : LagrangeMoutCert := ⟨(1400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 721133⟩
def lmout_s10_110 : LagrangeMoutCert := ⟨(1500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 741936⟩
def lmout_s10_111 : LagrangeMoutCert := ⟨(1600 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 763149⟩
def lmout_s10_112 : LagrangeMoutCert := ⟨(1700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 781818⟩
def lmout_s10_113 : LagrangeMoutCert := ⟨(1800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 800944⟩
def lmout_s10_114 : LagrangeMoutCert := ⟨(1900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 821067⟩
def lmout_s10_115 : LagrangeMoutCert := ⟨(2000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 838043⟩
def lmout_s10_116 : LagrangeMoutCert := ⟨(2100 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 855371⟩
def lmout_s10_117 : LagrangeMoutCert := ⟨(2200 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 873056⟩
def lmout_s10_118 : LagrangeMoutCert := ⟨(2300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 891511⟩
def lmout_s10_119 : LagrangeMoutCert := ⟨(2400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 907037⟩
def lmout_s10_120 : LagrangeMoutCert := ⟨(2500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 922832⟩
def lmout_s10_121 : LagrangeMoutCert := ⟨(2600 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 938902⟩
def lmout_s10_122 : LagrangeMoutCert := ⟨(2700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 957971⟩
def lmout_s10_123 : LagrangeMoutCert := ⟨(2900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 986174⟩
def lmout_s10_124 : LagrangeMoutCert := ⟨(3000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1000585⟩
def lmout_s10_125 : LagrangeMoutCert := ⟨(3300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1047773⟩
def lmout_s10_126 : LagrangeMoutCert := ⟨(3400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1060572⟩
def lmout_s10_127 : LagrangeMoutCert := ⟨(3700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1099913⟩
def lmout_s10_128 : LagrangeMoutCert := ⟨(3800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1113348⟩
def lmout_s10_129 : LagrangeMoutCert := ⟨(3900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1126947⟩
def lmout_s10_130 : LagrangeMoutCert := ⟨(4000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1144422⟩
def lmout_s10_131 : LagrangeMoutCert := ⟨(4100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1156059⟩
def lmout_s10_132 : LagrangeMoutCert := ⟨(4200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1167814⟩
def lmout_s10_133 : LagrangeMoutCert := ⟨(4300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1179689⟩
def lmout_s10_134 : LagrangeMoutCert := ⟨(4400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1191684⟩
def lmout_s10_135 : LagrangeMoutCert := ⟨(4600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1216041⟩
def lmout_s10_136 : LagrangeMoutCert := ⟨(4700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1228406⟩
def lmout_s10_137 : LagrangeMoutCert := ⟨(4800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1240896⟩
def lmout_s10_138 : LagrangeMoutCert := ⟨(4900 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1257845⟩
def lmout_s10_139 : LagrangeMoutCert := ⟨(5200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1289916⟩
def lmout_s10_140 : LagrangeMoutCert := ⟨(5300 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1300787⟩
def lmout_s10_141 : LagrangeMoutCert := ⟨(5500 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1322804⟩
def lmout_s10_142 : LagrangeMoutCert := ⟨(5800 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1356530⟩
def lmout_s10_143 : LagrangeMoutCert := ⟨(6000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1385145⟩
def lmout_s10_144 : LagrangeMoutCert := ⟨(6100 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1394776⟩
def lmout_s10_145 : LagrangeMoutCert := ⟨(6200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1404474⟩
def lmout_s10_146 : LagrangeMoutCert := ⟨(6300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1414239⟩
def lmout_s10_147 : LagrangeMoutCert := ⟨(6400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1424072⟩
def lmout_s10_148 : LagrangeMoutCert := ⟨(6500 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1433974⟩
def lmout_s10_149 : LagrangeMoutCert := ⟨(6600 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1443944⟩
def lmout_s10_150 : LagrangeMoutCert := ⟨(6700 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1453984⟩
def lmout_s10_151 : LagrangeMoutCert := ⟨(6800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1464093⟩
def lmout_s10_152 : LagrangeMoutCert := ⟨(7400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1533197⟩
def lmout_s10_153 : LagrangeMoutCert := ⟨(7600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1550752⟩
def lmout_s10_154 : LagrangeMoutCert := ⟨(7700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1559605⟩
def lmout_s10_155 : LagrangeMoutCert := ⟨(7800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1568508⟩
def lmout_s10_156 : LagrangeMoutCert := ⟨(8200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1604631⟩
def lmout_s10_157 : LagrangeMoutCert := ⟨(8400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1623004⟩
def lmout_s10_158 : LagrangeMoutCert := ⟨(8600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1641586⟩
def lmout_s10_159 : LagrangeMoutCert := ⟨(8700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1650957⟩
def lmout_s10_160 : LagrangeMoutCert := ⟨(9100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1688978⟩
def lmout_s10_161 : LagrangeMoutCert := ⟨(9200 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1706692⟩
def lmout_s10_162 : LagrangeMoutCert := ⟨(9500 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1730679⟩
def lmout_s10_163 : LagrangeMoutCert := ⟨(9600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1738749⟩
def lmout_s10_164 : LagrangeMoutCert := ⟨(10000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1771408⟩
def lmout_s10_165 : LagrangeMoutCert := ⟨(11000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1855760⟩
def lmout_s10_166 : LagrangeMoutCert := ⟨(12000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 1945232⟩
def lmout_s10_167 : LagrangeMoutCert := ⟨(13000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2020190⟩
def lmout_s10_168 : LagrangeMoutCert := ⟨(14000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2098035⟩
def lmout_s10_169 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2181379⟩
def lmout_s10_170 : LagrangeMoutCert := ⟨(16000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2249057⟩
def lmout_s10_171 : LagrangeMoutCert := ⟨(17000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2318832⟩
def lmout_s10_172 : LagrangeMoutCert := ⟨(18000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2407423⟩
def lmout_s10_173 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2467229⟩
def lmout_s10_174 : LagrangeMoutCert := ⟨(20000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2528518⟩
def lmout_s10_175 : LagrangeMoutCert := ⟨(21000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2591329⟩
def lmout_s10_176 : LagrangeMoutCert := ⟨(22000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2655699⟩
def lmout_s10_177 : LagrangeMoutCert := ⟨(23000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2739978⟩
def lmout_s10_178 : LagrangeMoutCert := ⟨(24000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2794155⟩
def lmout_s10_179 : LagrangeMoutCert := ⟨(25000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2849402⟩
def lmout_s10_180 : LagrangeMoutCert := ⟨(26000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2905740⟩
def lmout_s10_181 : LagrangeMoutCert := ⟨(27000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2963191⟩
def lmout_s10_182 : LagrangeMoutCert := ⟨(28000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3021777⟩
def lmout_s10_183 : LagrangeMoutCert := ⟨(29000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3081520⟩
def lmout_s10_184 : LagrangeMoutCert := ⟨(30000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3157337⟩
def lmout_s10_185 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3206707⟩
def lmout_s10_186 : LagrangeMoutCert := ⟨(32000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3256849⟩
def lmout_s10_187 : LagrangeMoutCert := ⟨(33000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3307774⟩
def lmout_s10_188 : LagrangeMoutCert := ⟨(34000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3359494⟩
def lmout_s10_189 : LagrangeMoutCert := ⟨(35000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3412022⟩
def lmout_s10_190 : LagrangeMoutCert := ⟨(37000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3519552⟩
def lmout_s10_191 : LagrangeMoutCert := ⟨(38000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3600173⟩
def lmout_s10_192 : LagrangeMoutCert := ⟨(39000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3644386⟩
def lmout_s10_193 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3689140⟩
def lmout_s10_194 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3734444⟩
def lmout_s10_195 : LagrangeMoutCert := ⟨(42000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3780304⟩
def lmout_s10_196 : LagrangeMoutCert := ⟨(43000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3826726⟩
def lmout_s10_197 : LagrangeMoutCert := ⟨(44000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3873718⟩
def lmout_s10_198 : LagrangeMoutCert := ⟨(45000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3921286⟩
def lmout_s10_199 : LagrangeMoutCert := ⟨(46000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3969438⟩
def lmout_s10_200 : LagrangeMoutCert := ⟨(47000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4018180⟩
def lmout_s10_201 : LagrangeMoutCert := ⟨(48000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4067519⟩
def lmout_s10_202 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4152054⟩
def lmout_s10_203 : LagrangeMoutCert := ⟨(50000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4191802⟩
def lmout_s10_204 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4231930⟩
def lmout_s10_205 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4272442⟩
def lmout_s10_206 : LagrangeMoutCert := ⟨(54000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4354632⟩
def lmout_s10_207 : LagrangeMoutCert := ⟨(55000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4396318⟩
def lmout_s10_208 : LagrangeMoutCert := ⟨(56000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4438402⟩
def lmout_s10_209 : LagrangeMoutCert := ⟨(57000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4480888⟩
def lmout_s10_210 : LagrangeMoutCert := ⟨(60000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4610801⟩
def lmout_s10_211 : LagrangeMoutCert := ⟨(61000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4654935⟩
def lmout_s10_212 : LagrangeMoutCert := ⟨(62000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4699492⟩
def lmout_s10_213 : LagrangeMoutCert := ⟨(63000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 4744614⟩
def lmout_s10_214 : LagrangeMoutCert := ⟨(64000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4833282⟩
def lmout_s10_215 : LagrangeMoutCert := ⟨(65000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4869062⟩
def lmout_s10_216 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4905107⟩
def lmout_s10_217 : LagrangeMoutCert := ⟨(67000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4941418⟩
def lmout_s10_218 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4977998⟩
def lmout_s10_219 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5014849⟩
def lmout_s10_220 : LagrangeMoutCert := ⟨(70000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5051972⟩
def lmout_s10_221 : LagrangeMoutCert := ⟨(71000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5089369⟩
def lmout_s10_222 : LagrangeMoutCert := ⟨(72000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5127043⟩
def lmout_s10_223 : LagrangeMoutCert := ⟨(73000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5164996⟩
def lmout_s10_224 : LagrangeMoutCert := ⟨(76000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5280546⟩
def lmout_s10_225 : LagrangeMoutCert := ⟨(79000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5398677⟩
def lmout_s10_226 : LagrangeMoutCert := ⟨(80000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5438638⟩
def lmout_s10_227 : LagrangeMoutCert := ⟨(81000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5478894⟩
def lmout_s10_228 : LagrangeMoutCert := ⟨(82000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 4, (1 : ℚ) / 5519616⟩
def lmout_s10_229 : LagrangeMoutCert := ⟨(83000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5627118⟩
def lmout_s10_230 : LagrangeMoutCert := ⟨(84000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5659054⟩
def lmout_s10_231 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5691172⟩
def lmout_s10_232 : LagrangeMoutCert := ⟨(88000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5788621⟩
def lmout_s10_233 : LagrangeMoutCert := ⟨(89000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5821473⟩
def lmout_s10_234 : LagrangeMoutCert := ⟨(91000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5887737⟩
def lmout_s10_235 : LagrangeMoutCert := ⟨(93000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5954755⟩
def lmout_s10_236 : LagrangeMoutCert := ⟨(95000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6022535⟩
def lmout_s10_237 : LagrangeMoutCert := ⟨(97000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6091085⟩
def lmout_s10_238 : LagrangeMoutCert := ⟨(98000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6125651⟩
def lmout_s10_239 : LagrangeMoutCert := ⟨(100000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6195374⟩
def lmout_s10_240 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 7525184⟩
def lmout_s10_241 : LagrangeMoutCert := ⟨(120000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 7906226⟩
def lmout_s10_242 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 8321027⟩
def lmout_s10_243 : LagrangeMoutCert := ⟨(140000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 8686985⟩
def lmout_s10_244 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 9088578⟩
def lmout_s10_245 : LagrangeMoutCert := ⟨(160000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 9434516⟩
def lmout_s10_246 : LagrangeMoutCert := ⟨(170000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 9793978⟩
def lmout_s10_247 : LagrangeMoutCert := ⟨(180000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 10160985⟩
def lmout_s10_248 : LagrangeMoutCert := ⟨(190000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 10495512⟩
def lmout_s10_249 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 10881372⟩
def lmout_s10_250 : LagrangeMoutCert := ⟨(210000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 11189865⟩
def lmout_s10_251 : LagrangeMoutCert := ⟨(220000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 11507471⟩
def lmout_s10_252 : LagrangeMoutCert := ⟨(230000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 11833777⟩
def lmout_s10_253 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 12186704⟩
def lmout_s10_254 : LagrangeMoutCert := ⟨(250000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 12484120⟩
def lmout_s10_255 : LagrangeMoutCert := ⟨(260000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 12788480⟩
def lmout_s10_256 : LagrangeMoutCert := ⟨(270000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 13100258⟩
def lmout_s10_257 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 13445402⟩
def lmout_s10_258 : LagrangeMoutCert := ⟨(290000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 13726408⟩
def lmout_s10_259 : LagrangeMoutCert := ⟨(300000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 14013759⟩
def lmout_s10_260 : LagrangeMoutCert := ⟨(310000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 14306706⟩
def lmout_s10_261 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 14674710⟩
def lmout_s10_262 : LagrangeMoutCert := ⟨(330000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 14936943⟩
def lmout_s10_263 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 15204309⟩
def lmout_s10_264 : LagrangeMoutCert := ⟨(350000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 15476059⟩
def lmout_s10_265 : LagrangeMoutCert := ⟨(360000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 15752665⟩
def lmout_s10_266 : LagrangeMoutCert := ⟨(370000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 16034215⟩
def lmout_s10_267 : LagrangeMoutCert := ⟨(380000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 16388907⟩
def lmout_s10_268 : LagrangeMoutCert := ⟨(390000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 16638555⟩
def lmout_s10_269 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 16892515⟩
def lmout_s10_270 : LagrangeMoutCert := ⟨(410000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17149888⟩
def lmout_s10_271 : LagrangeMoutCert := ⟨(420000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17411182⟩
def lmout_s10_272 : LagrangeMoutCert := ⟨(430000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17676455⟩
def lmout_s10_273 : LagrangeMoutCert := ⟨(440000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17945770⟩
def lmout_s10_274 : LagrangeMoutCert := ⟨(460000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 18532550⟩
def lmout_s10_275 : LagrangeMoutCert := ⟨(470000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 18773004⟩
def lmout_s10_276 : LagrangeMoutCert := ⟨(490000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19262253⟩
def lmout_s10_277 : LagrangeMoutCert := ⟨(500000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19511638⟩
def lmout_s10_278 : LagrangeMoutCert := ⟨(510000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19764251⟩
def lmout_s10_279 : LagrangeMoutCert := ⟨(520000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 20020134⟩
def lmout_s10_280 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 20383779⟩
def lmout_s10_281 : LagrangeMoutCert := ⟨(540000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 20607248⟩
def lmout_s10_282 : LagrangeMoutCert := ⟨(550000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 20833163⟩
def lmout_s10_283 : LagrangeMoutCert := ⟨(560000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21062223⟩
def lmout_s10_284 : LagrangeMoutCert := ⟨(580000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21526664⟩
def lmout_s10_285 : LagrangeMoutCert := ⟨(590000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21762710⟩
def lmout_s10_286 : LagrangeMoutCert := ⟨(600000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 22001344⟩
def lmout_s10_287 : LagrangeMoutCert := ⟨(610000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 22242595⟩
def lmout_s10_288 : LagrangeMoutCert := ⟨(620000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 22486491⟩
def lmout_s10_289 : LagrangeMoutCert := ⟨(630000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 22858931⟩
def lmout_s10_290 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 23070442⟩
def lmout_s10_291 : LagrangeMoutCert := ⟨(650000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 23283908⟩
def lmout_s10_292 : LagrangeMoutCert := ⟨(670000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 23717570⟩
def lmout_s10_293 : LagrangeMoutCert := ⟨(680000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 23937073⟩
def lmout_s10_294 : LagrangeMoutCert := ⟨(690000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24158606⟩
def lmout_s10_295 : LagrangeMoutCert := ⟨(700000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24382190⟩
def lmout_s10_296 : LagrangeMoutCert := ⟨(710000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24607842⟩
def lmout_s10_297 : LagrangeMoutCert := ⟨(720000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24835582⟩
def lmout_s10_298 : LagrangeMoutCert := ⟨(730000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 25065430⟩
def lmout_s10_299 : LagrangeMoutCert := ⟨(740000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 25297405⟩
def lmout_s10_300 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 25689304⟩
def lmout_s10_301 : LagrangeMoutCert := ⟨(760000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 25889194⟩
def lmout_s10_302 : LagrangeMoutCert := ⟨(770000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 26090638⟩
def lmout_s10_303 : LagrangeMoutCert := ⟨(780000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26294446⟩
def lmout_s10_304 : LagrangeMoutCert := ⟨(790000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26499088⟩
def lmout_s10_305 : LagrangeMoutCert := ⟨(800000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26705322⟩
def lmout_s10_306 : LagrangeMoutCert := ⟨(810000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26913161⟩
def lmout_s10_307 : LagrangeMoutCert := ⟨(820000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27122617⟩
def lmout_s10_308 : LagrangeMoutCert := ⟨(830000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27333704⟩
def lmout_s10_309 : LagrangeMoutCert := ⟨(850000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27760817⟩
def lmout_s10_310 : LagrangeMoutCert := ⟨(870000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 28194603⟩
def lmout_s10_311 : LagrangeMoutCert := ⟨(880000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 28414030⟩
def lmout_s10_312 : LagrangeMoutCert := ⟨(890000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 28635166⟩
def lmout_s10_313 : LagrangeMoutCert := ⟨(900000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 29042315⟩
def lmout_s10_314 : LagrangeMoutCert := ⟨(910000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 29231620⟩
def lmout_s10_315 : LagrangeMoutCert := ⟨(920000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 29422157⟩
def lmout_s10_316 : LagrangeMoutCert := ⟨(930000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 29614834⟩
def lmout_s10_317 : LagrangeMoutCert := ⟨(950000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30002249⟩
def lmout_s10_318 : LagrangeMoutCert := ⟨(960000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30197853⟩
def lmout_s10_319 : LagrangeMoutCert := ⟨(970000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30394732⟩
def lmout_s10_320 : LagrangeMoutCert := ⟨(980000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30592894⟩
def lmout_s10_321 : LagrangeMoutCert := ⟨(990000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30792348⟩
def lmout_s10_322 : LagrangeMoutCert := ⟨(1000000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30993102⟩
def lmout_s10_323 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 33236333⟩
def lmout_s10_324 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 35090158⟩
def lmout_s10_325 : LagrangeMoutCert := ⟨(1300000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 37046310⟩
def lmout_s10_326 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 39063036⟩
def lmout_s10_327 : LagrangeMoutCert := ⟨(1500000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 40864732⟩
def lmout_s10_328 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 43031673⟩
def lmout_s10_329 : LagrangeMoutCert := ⟨(1700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 44668793⟩
def lmout_s10_330 : LagrangeMoutCert := ⟨(1800000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 46366860⟩
def lmout_s10_331 : LagrangeMoutCert := ⟨(1900000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 48129468⟩
def lmout_s10_332 : LagrangeMoutCert := ⟨(2000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 50147067⟩
def lmout_s10_333 : LagrangeMoutCert := ⟨(2100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 51711776⟩
def lmout_s10_334 : LagrangeMoutCert := ⟨(2200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 53325300⟩
def lmout_s10_335 : LagrangeMoutCert := ⟨(2300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 54989162⟩
def lmout_s10_336 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 57094710⟩
def lmout_s10_337 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 60043281⟩
def lmout_s10_338 : LagrangeMoutCert := ⟨(2700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 61574179⟩
def lmout_s10_339 : LagrangeMoutCert := ⟨(2800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 63144103⟩
def lmout_s10_340 : LagrangeMoutCert := ⟨(2900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 64754047⟩
def lmout_s10_341 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 66750143⟩
def lmout_s10_342 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 68134183⟩
def lmout_s10_343 : LagrangeMoutCert := ⟨(3200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 69546917⟩
def lmout_s10_344 : LagrangeMoutCert := ⟨(3300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 70988938⟩
def lmout_s10_345 : LagrangeMoutCert := ⟨(3400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 72460854⟩
def lmout_s10_346 : LagrangeMoutCert := ⟨(3600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 76251632⟩
def lmout_s10_347 : LagrangeMoutCert := ⟨(3700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 77533047⟩
def lmout_s10_348 : LagrangeMoutCert := ⟨(3900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 80156170⟩
def lmout_s10_349 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 81500822⟩
def lmout_s10_350 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 82868027⟩
def lmout_s10_351 : LagrangeMoutCert := ⟨(4200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 84258163⟩
def lmout_s10_352 : LagrangeMoutCert := ⟨(4300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 85671615⟩
def lmout_s10_353 : LagrangeMoutCert := ⟨(4400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 87108773⟩
def lmout_s10_354 : LagrangeMoutCert := ⟨(4500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 89454022⟩
def lmout_s10_355 : LagrangeMoutCert := ⟨(4700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 91885186⟩
def lmout_s10_356 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 93125432⟩
def lmout_s10_357 : LagrangeMoutCert := ⟨(4900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 94382415⟩
def lmout_s10_358 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 95656363⟩
def lmout_s10_359 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 96947503⟩
def lmout_s10_360 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 98256067⟩
def lmout_s10_361 : LagrangeMoutCert := ⟨(5300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 99582291⟩
def lmout_s10_362 : LagrangeMoutCert := ⟨(5500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 102288673⟩
def lmout_s10_363 : LagrangeMoutCert := ⟨(5600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 104861605⟩
def lmout_s10_364 : LagrangeMoutCert := ⟨(5700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 105993781⟩
def lmout_s10_365 : LagrangeMoutCert := ⟨(5800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 107138179⟩
def lmout_s10_366 : LagrangeMoutCert := ⟨(5900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 108294932⟩
def lmout_s10_367 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 110646034⟩
def lmout_s10_368 : LagrangeMoutCert := ⟨(6200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 111840655⟩
def lmout_s10_369 : LagrangeMoutCert := ⟨(6400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 114268724⟩
def lmout_s10_370 : LagrangeMoutCert := ⟨(6500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 115502452⟩
def lmout_s10_371 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 116749497⟩
def lmout_s10_372 : LagrangeMoutCert := ⟨(6800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 119284117⟩
def lmout_s10_373 : LagrangeMoutCert := ⟨(7000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 121873753⟩
def lmout_s10_374 : LagrangeMoutCert := ⟨(7100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 124567376⟩
def lmout_s10_375 : LagrangeMoutCert := ⟨(7500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 128899017⟩
def lmout_s10_376 : LagrangeMoutCert := ⟨(7600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 130005258⟩
def lmout_s10_377 : LagrangeMoutCert := ⟨(7800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 132246299⟩
def lmout_s10_378 : LagrangeMoutCert := ⟨(8000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 134525966⟩
def lmout_s10_379 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 138019345⟩
def lmout_s10_380 : LagrangeMoutCert := ⟨(8800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 144044357⟩
def lmout_s10_381 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 148278764⟩
def lmout_s10_382 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 150295135⟩
def lmout_s10_383 : LagrangeMoutCert := ⟨(9400000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 152338923⟩
def lmout_s10_384 : LagrangeMoutCert := ⟨(9500000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 153371214⟩
def lmout_s10_385 : LagrangeMoutCert := ⟨(10000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 158638532⟩
def lmout_s10_386 : LagrangeMoutCert := ⟨(11000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 169721977⟩
def lmout_s10_387 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 182536926⟩
def lmout_s10_388 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 192468593⟩
def lmout_s10_389 : LagrangeMoutCert := ⟨(14000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 202940534⟩
def lmout_s10_390 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 225444028⟩
def lmout_s10_391 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 234935722⟩
def lmout_s10_392 : LagrangeMoutCert := ⟨(18000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 244826964⟩
def lmout_s10_393 : LagrangeMoutCert := ⟨(19000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 259240898⟩
def lmout_s10_394 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 267626807⟩
def lmout_s10_395 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 285221075⟩
def lmout_s10_396 : LagrangeMoutCert := ⟨(24000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 303971801⟩
def lmout_s10_397 : LagrangeMoutCert := ⟨(25000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 318816080⟩
def lmout_s10_398 : LagrangeMoutCert := ⟨(26000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 326677314⟩
def lmout_s10_399 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 334732359⟩
def lmout_s10_400 : LagrangeMoutCert := ⟨(29000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 351443101⟩
def lmout_s10_401 : LagrangeMoutCert := ⟨(30000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 360108702⟩
def lmout_s10_402 : LagrangeMoutCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 378086039⟩
def lmout_s10_403 : LagrangeMoutCert := ⟨(36000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 416426245⟩
def lmout_s10_404 : LagrangeMoutCert := ⟨(37000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 424185264⟩
def lmout_s10_405 : LagrangeMoutCert := ⟨(40000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 448340400⟩
def lmout_s10_406 : LagrangeMoutCert := ⟨(41000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 456693940⟩
def lmout_s10_407 : LagrangeMoutCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 465203089⟩
def lmout_s10_408 : LagrangeMoutCert := ⟨(45000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 498251511⟩
def lmout_s10_409 : LagrangeMoutCert := ⟨(46000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 505200056⟩
def lmout_s10_410 : LagrangeMoutCert := ⟨(47000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 512245491⟩
def lmout_s10_411 : LagrangeMoutCert := ⟨(48000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 519389166⟩
def lmout_s10_412 : LagrangeMoutCert := ⟨(49000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 526632449⟩
def lmout_s10_413 : LagrangeMoutCert := ⟨(53000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 556629714⟩
def lmout_s10_414 : LagrangeMoutCert := ⟨(54000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 564392245⟩
def lmout_s10_415 : LagrangeMoutCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 572263007⟩
def lmout_s10_416 : LagrangeMoutCert := ⟨(60000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 623429474⟩
def lmout_s10_417 : LagrangeMoutCert := ⟨(68000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 676848800⟩
def lmout_s10_418 : LagrangeMoutCert := ⟨(71000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 698040565⟩
def lmout_s10_419 : LagrangeMoutCert := ⟨(72000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 705250890⟩
def lmout_s10_420 : LagrangeMoutCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 727331720⟩
def lmout_s10_421 : LagrangeMoutCert := ⟨(81000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 788841845⟩
def lmout_s10_422 : LagrangeMoutCert := ⟨(91000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 850583686⟩
def lmout_s10_423 : LagrangeMoutCert := ⟨(93000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 863500163⟩
def lmout_s10_424 : LagrangeMoutCert := ⟨(120000000 : ℚ), (241 : ℚ) / 2500, (193 : ℚ) / 2000, 4, (1 : ℚ) / 1430809315⟩
def lmout_s10_425 : LagrangeMoutCert := ⟨(130000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 1528075296⟩
def lmout_s10_426 : LagrangeMoutCert := ⟨(160000000 : ℚ), (931 : ℚ) / 10000, (233 : ℚ) / 2500, 4, (1 : ℚ) / 1813474754⟩
def lmout_s10_427 : LagrangeMoutCert := ⟨(170000000 : ℚ), (231 : ℚ) / 2500, (37 : ℚ) / 400, 4, (1 : ℚ) / 1906751400⟩
def lmout_s10_428 : LagrangeMoutCert := ⟨(180000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 1999240189⟩
def lmout_s10_429 : LagrangeMoutCert := ⟨(190000000 : ℚ), (911 : ℚ) / 10000, (57 : ℚ) / 625, 4, (1 : ℚ) / 2090940193⟩
def lmout_s10_430 : LagrangeMoutCert := ⟨(220000000 : ℚ), (179 : ℚ) / 2000, (56 : ℚ) / 625, 4, (1 : ℚ) / 2361975425⟩
def lmout_s10_431 : LagrangeMoutCert := ⟨(230000000 : ℚ), (89 : ℚ) / 1000, (891 : ℚ) / 10000, 4, (1 : ℚ) / 2451107021⟩
def lmout_s10_432 : LagrangeMoutCert := ⟨(300000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 3060917990⟩
def lmout_s10_433 : LagrangeMoutCert := ⟨(390000000 : ℚ), (417 : ℚ) / 5000, (167 : ℚ) / 2000, 4, (1 : ℚ) / 3816534587⟩
def lmout_s10_434 : LagrangeMoutCert := ⟨(440000000 : ℚ), (821 : ℚ) / 10000, (411 : ℚ) / 5000, 4, (1 : ℚ) / 4225856391⟩
def lmout_s10_435 : LagrangeMoutCert := ⟨(460000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 4387678773⟩
def lmout_s10_436 : LagrangeMoutCert := ⟨(470000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 4468268749⟩
def lmout_s10_437 : LagrangeMoutCert := ⟨(490000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 4628793314⟩
def lmout_s10_438 : LagrangeMoutCert := ⟨(510000000 : ℚ), (807 : ℚ) / 10000, (101 : ℚ) / 1250, 4, (1 : ℚ) / 4788453182⟩
def lmout_s10_439 : LagrangeMoutCert := ⟨(530000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 4947289763⟩
def lmout_s10_440 : LagrangeMoutCert := ⟨(540000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 5026421380⟩
def lmout_s10_441 : LagrangeMoutCert := ⟨(650000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 5884993908⟩
def lmout_s10_442 : LagrangeMoutCert := ⟨(730000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 6497573464⟩
def lmout_s10_443 : LagrangeMoutCert := ⟨(920000000 : ℚ), (3 : ℚ) / 40, (751 : ℚ) / 10000, 4, (1 : ℚ) / 7920412980⟩
def lmout_s10_444 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (89 : ℚ) / 1250, (713 : ℚ) / 10000, 4, (1 : ℚ) / 11370577653⟩
def lmout_s10_445 : LagrangeMoutCert := ⟨(1500000000 : ℚ), (353 : ℚ) / 5000, (707 : ℚ) / 10000, 4, (1 : ℚ) / 12069845046⟩
def lmout_s10_446 : LagrangeMoutCert := ⟨(1600000000 : ℚ), (7 : ℚ) / 100, (701 : ℚ) / 10000, 4, (1 : ℚ) / 12763849142⟩
def lmout_s10_447 : LagrangeMoutCert := ⟨(2300000000 : ℚ), (669 : ℚ) / 10000, (67 : ℚ) / 1000, 4, (1 : ℚ) / 17498267347⟩
def lmout_s10_448 : LagrangeMoutCert := ⟨(4700000000 : ℚ), (613 : ℚ) / 10000, (307 : ℚ) / 5000, 4, (1 : ℚ) / 32748866563⟩
def lmout_s10_449 : LagrangeMoutCert := ⟨(12000000000 : ℚ), (109 : ℚ) / 2000, (273 : ℚ) / 5000, 4, (1 : ℚ) / 75292320579⟩

def hw_r1_s10_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (153441 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 64697 20000 100411 50000 25617 25000 calc_s10_0)⟩, ⟨6, (39146 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 64697 20000 100411 50000 25617 25000 calc_s10_0)⟩, ⟨7, (81923 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 47919 20000 50481 25000 53597 50000 calc_s10_1)⟩, ⟨8, (4349 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 47919 20000 50481 25000 53597 50000 calc_s10_1)⟩, ⟨9, (5814 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 1041 500 202289 100000 21799 20000 calc_s10_2)⟩, ⟨10, (1253 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 1041 500 202289 100000 21799 20000 calc_s10_2)⟩, ⟨11, (6757 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 6331 3125 110383 100000 calc_s10_3)⟩, ⟨12, (3681 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 6331 3125 110383 100000 calc_s10_3)⟩, ⟨13, (401 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 6331 3125 110383 100000 calc_s10_3)⟩]
theorem hw_r1_s10_0_l0_i0_ok : hw_r1_s10_0_l0_i0.all (QuarticHWEntryIgnition.check 17 (19 / 5) (93 / 20) none) = true := by native_decide
def rpp_r1_s10_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 17, (971 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e0 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 17, (1999 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e1 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 17, (3091 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e2 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (223 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e3 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e4 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e5 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e6 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e7 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e8 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e9 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e10 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 4, 17, (17 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e11 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 5, 17, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e12 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 6, 17, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e13 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e14 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e15 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e16 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e17 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e18 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 7, 17, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e19 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 8, 17, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e20 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 9, 17, (1069 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (21 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (23 : ℚ) / 500⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (101 : ℚ) / 2000⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (27 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (17 : ℚ) / 250⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (43 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (17 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e21 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e22 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e23 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 10, 17, (1253 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (79 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (17 : ℚ) / 400⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (57 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (8 : ℚ) / 125⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (17 : ℚ) / 200⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (47 : ℚ) / 500⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (18 : ℚ) / 125⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e24 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(0 : ℚ), (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e25 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 11, 17, (1463 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(0 : ℚ), (4 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (79 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (27 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (35 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(35 : ℚ) / 65536, (19 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(19 : ℚ) / 32768, (41 : ℚ) / 65536, (131 : ℚ) / 2000⟩, ⟨(41 : ℚ) / 65536, (85 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(85 : ℚ) / 131072, (11 : ℚ) / 16384, (69 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (43 : ℚ) / 500⟩, ⟨(5 : ℚ) / 4096, (13 : ℚ) / 8192, (47 : ℚ) / 500⟩, ⟨(13 : ℚ) / 8192, (1 : ℚ) / 512, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (3 : ℚ) / 25⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (23 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e26 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e27 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e28 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (1773 / 50000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e29 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (223 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e30 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e31 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e32 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e33 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e34 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e35 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e36 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e37 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e38 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e39 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e40 = true := by native_decide
def rpp_r1_s10_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r1_s10_0_l0_i0_e41 = true := by native_decide
def rpp_r1_s10_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s10_0_l0_i0_e0, rpp_r1_s10_0_l0_i0_e1, rpp_r1_s10_0_l0_i0_e2, rpp_r1_s10_0_l0_i0_e3, rpp_r1_s10_0_l0_i0_e4, rpp_r1_s10_0_l0_i0_e5, rpp_r1_s10_0_l0_i0_e6, rpp_r1_s10_0_l0_i0_e7, rpp_r1_s10_0_l0_i0_e8, rpp_r1_s10_0_l0_i0_e9, rpp_r1_s10_0_l0_i0_e10, rpp_r1_s10_0_l0_i0_e11, rpp_r1_s10_0_l0_i0_e12, rpp_r1_s10_0_l0_i0_e13, rpp_r1_s10_0_l0_i0_e14, rpp_r1_s10_0_l0_i0_e15, rpp_r1_s10_0_l0_i0_e16, rpp_r1_s10_0_l0_i0_e17, rpp_r1_s10_0_l0_i0_e18, rpp_r1_s10_0_l0_i0_e19, rpp_r1_s10_0_l0_i0_e20, rpp_r1_s10_0_l0_i0_e21, rpp_r1_s10_0_l0_i0_e22, rpp_r1_s10_0_l0_i0_e23, rpp_r1_s10_0_l0_i0_e24, rpp_r1_s10_0_l0_i0_e25, rpp_r1_s10_0_l0_i0_e26, rpp_r1_s10_0_l0_i0_e27, rpp_r1_s10_0_l0_i0_e28, rpp_r1_s10_0_l0_i0_e29, rpp_r1_s10_0_l0_i0_e30, rpp_r1_s10_0_l0_i0_e31, rpp_r1_s10_0_l0_i0_e32, rpp_r1_s10_0_l0_i0_e33, rpp_r1_s10_0_l0_i0_e34, rpp_r1_s10_0_l0_i0_e35, rpp_r1_s10_0_l0_i0_e36, rpp_r1_s10_0_l0_i0_e37, rpp_r1_s10_0_l0_i0_e38, rpp_r1_s10_0_l0_i0_e39, rpp_r1_s10_0_l0_i0_e40, rpp_r1_s10_0_l0_i0_e41]
theorem rpp_r1_s10_0_l0_i0_ok : rpp_r1_s10_0_l0_i0.all (QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none) = true := by
  simp only [rpp_r1_s10_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s10_0_l0_i0_e0_ok, rpp_r1_s10_0_l0_i0_e1_ok, rpp_r1_s10_0_l0_i0_e2_ok, rpp_r1_s10_0_l0_i0_e3_ok, rpp_r1_s10_0_l0_i0_e4_ok, rpp_r1_s10_0_l0_i0_e5_ok, rpp_r1_s10_0_l0_i0_e6_ok, rpp_r1_s10_0_l0_i0_e7_ok, rpp_r1_s10_0_l0_i0_e8_ok, rpp_r1_s10_0_l0_i0_e9_ok, rpp_r1_s10_0_l0_i0_e10_ok, rpp_r1_s10_0_l0_i0_e11_ok, rpp_r1_s10_0_l0_i0_e12_ok, rpp_r1_s10_0_l0_i0_e13_ok, rpp_r1_s10_0_l0_i0_e14_ok, rpp_r1_s10_0_l0_i0_e15_ok, rpp_r1_s10_0_l0_i0_e16_ok, rpp_r1_s10_0_l0_i0_e17_ok, rpp_r1_s10_0_l0_i0_e18_ok, rpp_r1_s10_0_l0_i0_e19_ok, rpp_r1_s10_0_l0_i0_e20_ok, rpp_r1_s10_0_l0_i0_e21_ok, rpp_r1_s10_0_l0_i0_e22_ok, rpp_r1_s10_0_l0_i0_e23_ok, rpp_r1_s10_0_l0_i0_e24_ok, rpp_r1_s10_0_l0_i0_e25_ok, rpp_r1_s10_0_l0_i0_e26_ok, rpp_r1_s10_0_l0_i0_e27_ok, rpp_r1_s10_0_l0_i0_e28_ok, rpp_r1_s10_0_l0_i0_e29_ok, rpp_r1_s10_0_l0_i0_e30_ok, rpp_r1_s10_0_l0_i0_e31_ok, rpp_r1_s10_0_l0_i0_e32_ok, rpp_r1_s10_0_l0_i0_e33_ok, rpp_r1_s10_0_l0_i0_e34_ok, rpp_r1_s10_0_l0_i0_e35_ok, rpp_r1_s10_0_l0_i0_e36_ok, rpp_r1_s10_0_l0_i0_e37_ok, rpp_r1_s10_0_l0_i0_e38_ok, rpp_r1_s10_0_l0_i0_e39_ok, rpp_r1_s10_0_l0_i0_e40_ok, rpp_r1_s10_0_l0_i0_e41_ok]
def hw_r1_s10_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (373027 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨6, (186839 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨7, (23449 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 75953 20000 100411 50000 25617 25000 calc_s10_0)⟩, ⟨8, (47859 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 75953 20000 100411 50000 25617 25000 calc_s10_0)⟩, ⟨9, (12543 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 50481 25000 53597 50000 calc_s10_1)⟩, ⟨10, (13317 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 50481 25000 53597 50000 calc_s10_1)⟩, ⟨11, (1415 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 202289 100000 21799 20000 calc_s10_2)⟩, ⟨12, (953 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 202289 100000 21799 20000 calc_s10_2)⟩, ⟨13, (1027 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 202289 100000 21799 20000 calc_s10_2)⟩]
theorem hw_r1_s10_1_l0_i0_ok : hw_r1_s10_1_l0_i0.all (QuarticHWEntryIgnition.check 17 (93 / 20) (57 / 10) none) = true := by native_decide
def rpp_r1_s10_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 17, (6 / 625), ⟨[]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e0 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 17, (99 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e1 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 17, (307 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e2 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (113 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e3 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (551 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e4 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e5 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e6 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e7 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e8 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e9 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e10 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 4, 17, (211 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e11 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 5, 17, (273 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e12 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 6, 17, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e13 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e14 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e15 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e16 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e17 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e18 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 7, 17, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (1 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e19 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 8, 17, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (1 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e20 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 9, 17, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e21 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e22 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e23 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 10, 17, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩], [⟨(3 : ℚ) / 20, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e24 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e25 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 11, 17, (1463 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (4 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (79 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (27 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (35 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(35 : ℚ) / 65536, (19 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(19 : ℚ) / 32768, (41 : ℚ) / 65536, (13 : ℚ) / 200⟩, ⟨(41 : ℚ) / 65536, (85 : ℚ) / 131072, (27 : ℚ) / 400⟩, ⟨(85 : ℚ) / 131072, (11 : ℚ) / 16384, (69 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (43 : ℚ) / 500⟩, ⟨(5 : ℚ) / 4096, (13 : ℚ) / 8192, (47 : ℚ) / 500⟩, ⟨(13 : ℚ) / 8192, (1 : ℚ) / 512, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (11 : ℚ) / 4096, (59 : ℚ) / 500⟩, ⟨(11 : ℚ) / 4096, (7 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (23 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e26 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e27 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e28 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (179 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e29 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (113 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e30 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (551 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e31 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e32 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e33 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e34 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e35 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (551 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e36 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e37 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e38 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e39 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e40 = true := by native_decide
def rpp_r1_s10_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r1_s10_1_l0_i0_e41 = true := by native_decide
def rpp_r1_s10_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s10_1_l0_i0_e0, rpp_r1_s10_1_l0_i0_e1, rpp_r1_s10_1_l0_i0_e2, rpp_r1_s10_1_l0_i0_e3, rpp_r1_s10_1_l0_i0_e4, rpp_r1_s10_1_l0_i0_e5, rpp_r1_s10_1_l0_i0_e6, rpp_r1_s10_1_l0_i0_e7, rpp_r1_s10_1_l0_i0_e8, rpp_r1_s10_1_l0_i0_e9, rpp_r1_s10_1_l0_i0_e10, rpp_r1_s10_1_l0_i0_e11, rpp_r1_s10_1_l0_i0_e12, rpp_r1_s10_1_l0_i0_e13, rpp_r1_s10_1_l0_i0_e14, rpp_r1_s10_1_l0_i0_e15, rpp_r1_s10_1_l0_i0_e16, rpp_r1_s10_1_l0_i0_e17, rpp_r1_s10_1_l0_i0_e18, rpp_r1_s10_1_l0_i0_e19, rpp_r1_s10_1_l0_i0_e20, rpp_r1_s10_1_l0_i0_e21, rpp_r1_s10_1_l0_i0_e22, rpp_r1_s10_1_l0_i0_e23, rpp_r1_s10_1_l0_i0_e24, rpp_r1_s10_1_l0_i0_e25, rpp_r1_s10_1_l0_i0_e26, rpp_r1_s10_1_l0_i0_e27, rpp_r1_s10_1_l0_i0_e28, rpp_r1_s10_1_l0_i0_e29, rpp_r1_s10_1_l0_i0_e30, rpp_r1_s10_1_l0_i0_e31, rpp_r1_s10_1_l0_i0_e32, rpp_r1_s10_1_l0_i0_e33, rpp_r1_s10_1_l0_i0_e34, rpp_r1_s10_1_l0_i0_e35, rpp_r1_s10_1_l0_i0_e36, rpp_r1_s10_1_l0_i0_e37, rpp_r1_s10_1_l0_i0_e38, rpp_r1_s10_1_l0_i0_e39, rpp_r1_s10_1_l0_i0_e40, rpp_r1_s10_1_l0_i0_e41]
theorem rpp_r1_s10_1_l0_i0_ok : rpp_r1_s10_1_l0_i0.all (QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none) = true := by
  simp only [rpp_r1_s10_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s10_1_l0_i0_e0_ok, rpp_r1_s10_1_l0_i0_e1_ok, rpp_r1_s10_1_l0_i0_e2_ok, rpp_r1_s10_1_l0_i0_e3_ok, rpp_r1_s10_1_l0_i0_e4_ok, rpp_r1_s10_1_l0_i0_e5_ok, rpp_r1_s10_1_l0_i0_e6_ok, rpp_r1_s10_1_l0_i0_e7_ok, rpp_r1_s10_1_l0_i0_e8_ok, rpp_r1_s10_1_l0_i0_e9_ok, rpp_r1_s10_1_l0_i0_e10_ok, rpp_r1_s10_1_l0_i0_e11_ok, rpp_r1_s10_1_l0_i0_e12_ok, rpp_r1_s10_1_l0_i0_e13_ok, rpp_r1_s10_1_l0_i0_e14_ok, rpp_r1_s10_1_l0_i0_e15_ok, rpp_r1_s10_1_l0_i0_e16_ok, rpp_r1_s10_1_l0_i0_e17_ok, rpp_r1_s10_1_l0_i0_e18_ok, rpp_r1_s10_1_l0_i0_e19_ok, rpp_r1_s10_1_l0_i0_e20_ok, rpp_r1_s10_1_l0_i0_e21_ok, rpp_r1_s10_1_l0_i0_e22_ok, rpp_r1_s10_1_l0_i0_e23_ok, rpp_r1_s10_1_l0_i0_e24_ok, rpp_r1_s10_1_l0_i0_e25_ok, rpp_r1_s10_1_l0_i0_e26_ok, rpp_r1_s10_1_l0_i0_e27_ok, rpp_r1_s10_1_l0_i0_e28_ok, rpp_r1_s10_1_l0_i0_e29_ok, rpp_r1_s10_1_l0_i0_e30_ok, rpp_r1_s10_1_l0_i0_e31_ok, rpp_r1_s10_1_l0_i0_e32_ok, rpp_r1_s10_1_l0_i0_e33_ok, rpp_r1_s10_1_l0_i0_e34_ok, rpp_r1_s10_1_l0_i0_e35_ok, rpp_r1_s10_1_l0_i0_e36_ok, rpp_r1_s10_1_l0_i0_e37_ok, rpp_r1_s10_1_l0_i0_e38_ok, rpp_r1_s10_1_l0_i0_e39_ok, rpp_r1_s10_1_l0_i0_e40_ok, rpp_r1_s10_1_l0_i0_e41_ok]
def hw_r1_s10_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (457259 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨6, (229029 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨7, (57357 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨8, (57457 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨9, (28779 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s10_4)⟩, ⟨10, (1451 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 44227 10000 100411 50000 25617 25000 calc_s10_0)⟩, ⟨11, (7483 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 50481 25000 53597 50000 calc_s10_1)⟩, ⟨12, (993 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 50481 25000 53597 50000 calc_s10_1)⟩, ⟨13, (527 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 50481 25000 53597 50000 calc_s10_1)⟩]
theorem hw_r1_s10_2_l0_i0_ok : hw_r1_s10_2_l0_i0.all (QuarticHWEntryIgnition.check 17 (57 / 10) 7 none) = true := by native_decide
def rpp_r1_s10_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 17, (19 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e0 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 17, (197 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (1 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e1 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 17, (19 / 625), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (1 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e2 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (457 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e3 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (559 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e4 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e5 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e6 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e7 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e8 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e9 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e10 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 4, 17, (419 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (1 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e11 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 5, 17, (34 / 625), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e12 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 6, 17, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (1 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e13 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e14 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e15 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e16 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e17 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e18 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 7, 17, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (1 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e19 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 8, 17, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (1 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e20 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 9, 17, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e21 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e22 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e23 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 10, 17, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (4 : ℚ), (1 : ℚ)⟩], [⟨(6 : ℚ) / 5, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e24 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e25 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 11, 17, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩]), ([⟨(7 : ℚ) / 10, (7 : ℚ) / 2, (1 : ℚ)⟩], [⟨(7 : ℚ) / 10, (7 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e26 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e27 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e28 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (9 / 250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e29 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (457 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e30 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (559 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e31 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e32 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e33 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e34 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e35 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (559 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e36 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e37 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e38 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e39 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e40 = true := by native_decide
def rpp_r1_s10_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s10_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r1_s10_2_l0_i0_e41 = true := by native_decide
def rpp_r1_s10_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s10_2_l0_i0_e0, rpp_r1_s10_2_l0_i0_e1, rpp_r1_s10_2_l0_i0_e2, rpp_r1_s10_2_l0_i0_e3, rpp_r1_s10_2_l0_i0_e4, rpp_r1_s10_2_l0_i0_e5, rpp_r1_s10_2_l0_i0_e6, rpp_r1_s10_2_l0_i0_e7, rpp_r1_s10_2_l0_i0_e8, rpp_r1_s10_2_l0_i0_e9, rpp_r1_s10_2_l0_i0_e10, rpp_r1_s10_2_l0_i0_e11, rpp_r1_s10_2_l0_i0_e12, rpp_r1_s10_2_l0_i0_e13, rpp_r1_s10_2_l0_i0_e14, rpp_r1_s10_2_l0_i0_e15, rpp_r1_s10_2_l0_i0_e16, rpp_r1_s10_2_l0_i0_e17, rpp_r1_s10_2_l0_i0_e18, rpp_r1_s10_2_l0_i0_e19, rpp_r1_s10_2_l0_i0_e20, rpp_r1_s10_2_l0_i0_e21, rpp_r1_s10_2_l0_i0_e22, rpp_r1_s10_2_l0_i0_e23, rpp_r1_s10_2_l0_i0_e24, rpp_r1_s10_2_l0_i0_e25, rpp_r1_s10_2_l0_i0_e26, rpp_r1_s10_2_l0_i0_e27, rpp_r1_s10_2_l0_i0_e28, rpp_r1_s10_2_l0_i0_e29, rpp_r1_s10_2_l0_i0_e30, rpp_r1_s10_2_l0_i0_e31, rpp_r1_s10_2_l0_i0_e32, rpp_r1_s10_2_l0_i0_e33, rpp_r1_s10_2_l0_i0_e34, rpp_r1_s10_2_l0_i0_e35, rpp_r1_s10_2_l0_i0_e36, rpp_r1_s10_2_l0_i0_e37, rpp_r1_s10_2_l0_i0_e38, rpp_r1_s10_2_l0_i0_e39, rpp_r1_s10_2_l0_i0_e40, rpp_r1_s10_2_l0_i0_e41]
theorem rpp_r1_s10_2_l0_i0_ok : rpp_r1_s10_2_l0_i0.all (QuarticRppEntryIgnition.check 17 (57 / 10) 7 none) = true := by
  simp only [rpp_r1_s10_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s10_2_l0_i0_e0_ok, rpp_r1_s10_2_l0_i0_e1_ok, rpp_r1_s10_2_l0_i0_e2_ok, rpp_r1_s10_2_l0_i0_e3_ok, rpp_r1_s10_2_l0_i0_e4_ok, rpp_r1_s10_2_l0_i0_e5_ok, rpp_r1_s10_2_l0_i0_e6_ok, rpp_r1_s10_2_l0_i0_e7_ok, rpp_r1_s10_2_l0_i0_e8_ok, rpp_r1_s10_2_l0_i0_e9_ok, rpp_r1_s10_2_l0_i0_e10_ok, rpp_r1_s10_2_l0_i0_e11_ok, rpp_r1_s10_2_l0_i0_e12_ok, rpp_r1_s10_2_l0_i0_e13_ok, rpp_r1_s10_2_l0_i0_e14_ok, rpp_r1_s10_2_l0_i0_e15_ok, rpp_r1_s10_2_l0_i0_e16_ok, rpp_r1_s10_2_l0_i0_e17_ok, rpp_r1_s10_2_l0_i0_e18_ok, rpp_r1_s10_2_l0_i0_e19_ok, rpp_r1_s10_2_l0_i0_e20_ok, rpp_r1_s10_2_l0_i0_e21_ok, rpp_r1_s10_2_l0_i0_e22_ok, rpp_r1_s10_2_l0_i0_e23_ok, rpp_r1_s10_2_l0_i0_e24_ok, rpp_r1_s10_2_l0_i0_e25_ok, rpp_r1_s10_2_l0_i0_e26_ok, rpp_r1_s10_2_l0_i0_e27_ok, rpp_r1_s10_2_l0_i0_e28_ok, rpp_r1_s10_2_l0_i0_e29_ok, rpp_r1_s10_2_l0_i0_e30_ok, rpp_r1_s10_2_l0_i0_e31_ok, rpp_r1_s10_2_l0_i0_e32_ok, rpp_r1_s10_2_l0_i0_e33_ok, rpp_r1_s10_2_l0_i0_e34_ok, rpp_r1_s10_2_l0_i0_e35_ok, rpp_r1_s10_2_l0_i0_e36_ok, rpp_r1_s10_2_l0_i0_e37_ok, rpp_r1_s10_2_l0_i0_e38_ok, rpp_r1_s10_2_l0_i0_e39_ok, rpp_r1_s10_2_l0_i0_e40_ok, rpp_r1_s10_2_l0_i0_e41_ok]
end LonelyRunner.StagedCellsN2Delta18
