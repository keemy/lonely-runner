
import LonelyRunner.Sieve.StagedCellsN2Delta20_Base


namespace LonelyRunner.StagedCellsN2Delta20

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

def calc_s15_0 : QuarticCalcNegCert := ⟨(2439 : ℚ) / 50000, (4881 : ℚ) / 100000, 8, (17329 : ℚ) / 25000, (1733 : ℚ) / 2500, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s15_1 : QuarticCalcNegCert := ⟨(953 : ℚ) / 10000, (9533 : ℚ) / 100000, 8, (33699 : ℚ) / 50000, (33701 : ℚ) / 50000, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s15_2 : QuarticCalcNegCert := ⟨(559 : ℚ) / 4000, (6989 : ℚ) / 50000, 8, (4129 : ℚ) / 6250, (16517 : ℚ) / 25000, 4, (9711 : ℚ) / 10000, (48557 : ℚ) / 50000, 4⟩
def calc_s15_3 : QuarticCalcNegCert := ⟨(18231 : ℚ) / 100000, (9117 : ℚ) / 50000, 8, (8131 : ℚ) / 12500, (1301 : ℚ) / 2000, 4, (46859 : ℚ) / 50000, (46861 : ℚ) / 50000, 4⟩
def calc_s15_4 : QuarticCalcNegCert := ⟨(22313 : ℚ) / 100000, (5579 : ℚ) / 25000, 8, (6423 : ℚ) / 10000, (8029 : ℚ) / 12500, 4, (11403 : ℚ) / 12500, (45613 : ℚ) / 50000, 4⟩
def calc_s15_5 : QuarticCalcNegCert := ⟨(5247 : ℚ) / 20000, (13119 : ℚ) / 50000, 8, (1271 : ℚ) / 2000, (1986 : ℚ) / 3125, 4, (11159 : ℚ) / 12500, (22319 : ℚ) / 25000, 4⟩
def calc_s15_6 : QuarticCalcNegCert := ⟨(30009 : ℚ) / 100000, (7503 : ℚ) / 25000, 8, (6297 : ℚ) / 10000, (15743 : ℚ) / 25000, 4, (10961 : ℚ) / 12500, (8769 : ℚ) / 10000, 4⟩
def calc_s15_7 : QuarticCalcNegCert := ⟨(16823 : ℚ) / 50000, (33649 : ℚ) / 100000, 8, (31233 : ℚ) / 50000, (15617 : ℚ) / 25000, 4, (2159 : ℚ) / 2500, (21591 : ℚ) / 25000, 4⟩
def calc_s15_8 : QuarticCalcNegCert := ⟨(8109 : ℚ) / 20000, (10137 : ℚ) / 25000, 8, (30813 : ℚ) / 50000, (15407 : ℚ) / 25000, 4, (1053 : ℚ) / 1250, (21061 : ℚ) / 25000, 4⟩
def calc_s15_9 : QuarticCalcPosCert := ⟨(0 : ℚ), (0 : ℚ), 1, false, (36363 : ℚ) / 50000, (9091 : ℚ) / 12500, 4⟩
def lmin_s15_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s15_1 : LagrangeMinCert := ⟨(2 : ℚ), (1 : ℚ), (1 : ℚ), 4, (7 : ℚ) / 19⟩
def lmin_s15_2 : LagrangeMinCert := ⟨(5 : ℚ) / 2, (125 : ℚ) / 128, (63 : ℚ) / 64, 4, (9 : ℚ) / 29⟩
def lmin_s15_3 : LagrangeMinCert := ⟨(3 : ℚ), (61 : ℚ) / 64, (123 : ℚ) / 128, 4, (10 : ℚ) / 39⟩
def lmin_s15_4 : LagrangeMinCert := ⟨(13 : ℚ) / 4, (15 : ℚ) / 16, (121 : ℚ) / 128, 4, (4 : ℚ) / 17⟩
def lmin_s15_5 : LagrangeMinCert := ⟨(4 : ℚ), (117 : ℚ) / 128, (59 : ℚ) / 64, 4, (7 : ℚ) / 37⟩
def lmin_s15_6 : LagrangeMinCert := ⟨(5 : ℚ), (57 : ℚ) / 64, (115 : ℚ) / 128, 4, (10 : ℚ) / 67⟩
def lmin_s15_7 : LagrangeMinCert := ⟨(47 : ℚ) / 4, (101 : ℚ) / 128, (51 : ℚ) / 64, 4, (2 : ℚ) / 33⟩
def lmin_s15_8 : LagrangeMinCert := ⟨(51 : ℚ) / 4, (25 : ℚ) / 32, (101 : ℚ) / 128, 4, (9 : ℚ) / 161⟩
def lmin_s15_9 : LagrangeMinCert := ⟨(14 : ℚ), (99 : ℚ) / 128, (25 : ℚ) / 32, 4, (4 : ℚ) / 79⟩
def lmin_s15_10 : LagrangeMinCert := ⟨(59 : ℚ) / 4, (49 : ℚ) / 64, (99 : ℚ) / 128, 4, (7 : ℚ) / 146⟩
def lmin_s15_11 : LagrangeMinCert := ⟨(61 : ℚ) / 4, (49 : ℚ) / 64, (99 : ℚ) / 128, 4, (5 : ℚ) / 108⟩
def lmin_s15_12 : LagrangeMinCert := ⟨(35 : ℚ) / 2, (3 : ℚ) / 4, (97 : ℚ) / 128, 4, (1 : ℚ) / 25⟩
def lmin_s15_13 : LagrangeMinCert := ⟨(77 : ℚ) / 4, (95 : ℚ) / 128, (3 : ℚ) / 4, 4, (2 : ℚ) / 55⟩
def lmin_s15_14 : LagrangeMinCert := ⟨(24 : ℚ), (23 : ℚ) / 32, (93 : ℚ) / 128, 4, (3 : ℚ) / 104⟩
def lmin_s15_15 : LagrangeMinCert := ⟨(30 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (4 : ℚ) / 175⟩
def lmin_s15_16 : LagrangeMinCert := ⟨(32 : ℚ), (89 : ℚ) / 128, (45 : ℚ) / 64, 4, (4 : ℚ) / 187⟩
def lmin_s15_17 : LagrangeMinCert := ⟨(37 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 4, (2 : ℚ) / 109⟩
def lmin_s15_18 : LagrangeMinCert := ⟨(38 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 4, (1 : ℚ) / 56⟩
def lmin_s15_19 : LagrangeMinCert := ⟨(44 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 196⟩
def lmin_s15_20 : LagrangeMinCert := ⟨(64 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (2 : ℚ) / 193⟩
def lmin_s15_21 : LagrangeMinCert := ⟨(71 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (2 : ℚ) / 215⟩
def lmin_s15_22 : LagrangeMinCert := ⟨(102 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 156⟩
def lmin_s15_23 : LagrangeMinCert := ⟨(106 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (2 : ℚ) / 325⟩
def lmin_s15_24 : LagrangeMinCert := ⟨(131 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 202⟩
def lmin_s15_25 : LagrangeMinCert := ⟨(134 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 208⟩
def lmin_s15_26 : LagrangeMinCert := ⟨(137 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 212⟩
def lmin_s15_27 : LagrangeMinCert := ⟨(147 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 229⟩
def lmin_s15_28 : LagrangeMinCert := ⟨(155 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 241⟩
def lmin_s15_29 : LagrangeMinCert := ⟨(159 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 247⟩
def lmin_s15_30 : LagrangeMinCert := ⟨(160 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 249⟩
def lmin_s15_31 : LagrangeMinCert := ⟨(162 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 252⟩
def lmin_s15_32 : LagrangeMinCert := ⟨(163 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 253⟩
def lmin_s15_33 : LagrangeMinCert := ⟨(167 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 260⟩
def lmin_s15_34 : LagrangeMinCert := ⟨(169 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 263⟩
def lmin_s15_35 : LagrangeMinCert := ⟨(170 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 265⟩
def lmin_s15_36 : LagrangeMinCert := ⟨(173 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 270⟩
def lmin_s15_37 : LagrangeMinCert := ⟨(179 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 279⟩
def lmin_s15_38 : LagrangeMinCert := ⟨(181 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 282⟩
def lmin_s15_39 : LagrangeMinCert := ⟨(187 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 293⟩
def lmin_s15_40 : LagrangeMinCert := ⟨(200 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 313⟩
def lmin_s15_41 : LagrangeMinCert := ⟨(210 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 330⟩
def lmin_s15_42 : LagrangeMinCert := ⟨(220 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 345⟩
def lmin_s15_43 : LagrangeMinCert := ⟨(230 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 362⟩
def lmin_s15_44 : LagrangeMinCert := ⟨(240 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 378⟩
def lmin_s15_45 : LagrangeMinCert := ⟨(250 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 394⟩
def lmin_s15_46 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s15_47 : LagrangeMinCert := ⟨(280 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 442⟩
def lmin_s15_48 : LagrangeMinCert := ⟨(290 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 460⟩
def lmin_s15_49 : LagrangeMinCert := ⟨(310 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 491⟩
def lmin_s15_50 : LagrangeMinCert := ⟨(320 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 510⟩
def lmin_s15_51 : LagrangeMinCert := ⟨(330 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 525⟩
def lmin_s15_52 : LagrangeMinCert := ⟨(370 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 590⟩
def lmin_s15_53 : LagrangeMinCert := ⟨(390 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 622⟩
def lmin_s15_54 : LagrangeMinCert := ⟨(400 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 638⟩
def lmin_s15_55 : LagrangeMinCert := ⟨(420 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 672⟩
def lmin_s15_56 : LagrangeMinCert := ⟨(450 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 720⟩
def lmin_s15_57 : LagrangeMinCert := ⟨(520 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 839⟩
def lmin_s15_58 : LagrangeMinCert := ⟨(530 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 854⟩
def lmin_s15_59 : LagrangeMinCert := ⟨(540 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 869⟩
def lmin_s15_60 : LagrangeMinCert := ⟨(550 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 885⟩
def lmin_s15_61 : LagrangeMinCert := ⟨(560 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 901⟩
def lmin_s15_62 : LagrangeMinCert := ⟨(570 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 918⟩
def lmin_s15_63 : LagrangeMinCert := ⟨(590 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 954⟩
def lmin_s15_64 : LagrangeMinCert := ⟨(620 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1001⟩
def lmin_s15_65 : LagrangeMinCert := ⟨(650 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1050⟩
def lmin_s15_66 : LagrangeMinCert := ⟨(660 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1072⟩
def lmin_s15_67 : LagrangeMinCert := ⟨(700 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1134⟩
def lmin_s15_68 : LagrangeMinCert := ⟨(720 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1166⟩
def lmin_s15_69 : LagrangeMinCert := ⟨(730 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1182⟩
def lmin_s15_70 : LagrangeMinCert := ⟨(740 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1199⟩
def lmin_s15_71 : LagrangeMinCert := ⟨(750 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1222⟩
def lmin_s15_72 : LagrangeMinCert := ⟨(780 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1268⟩
def lmin_s15_73 : LagrangeMinCert := ⟨(810 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1316⟩
def lmin_s15_74 : LagrangeMinCert := ⟨(840 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1365⟩
def lmin_s15_75 : LagrangeMinCert := ⟨(850 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1381⟩
def lmin_s15_76 : LagrangeMinCert := ⟨(870 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1421⟩
def lmin_s15_77 : LagrangeMinCert := ⟨(880 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1436⟩
def lmin_s15_78 : LagrangeMinCert := ⟨(890 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1451⟩
def lmin_s15_79 : LagrangeMinCert := ⟨(900 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1467⟩
def lmin_s15_80 : LagrangeMinCert := ⟨(970 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1581⟩
def lmin_s15_81 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s15_82 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s15_83 : LagrangeMinCert := ⟨(1200 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 4, (1 : ℚ) / 1967⟩
def lmin_s15_84 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s15_85 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s15_86 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s15_87 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s15_88 : LagrangeMinCert := ⟨(1700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2824⟩
def lmin_s15_89 : LagrangeMinCert := ⟨(1800 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2977⟩
def lmin_s15_90 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s15_91 : LagrangeMinCert := ⟨(2000 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3327⟩
def lmin_s15_92 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s15_93 : LagrangeMinCert := ⟨(2200 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3643⟩
def lmin_s15_94 : LagrangeMinCert := ⟨(2300 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3841⟩
def lmin_s15_95 : LagrangeMinCert := ⟨(2400 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3993⟩
def lmin_s15_96 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s15_97 : LagrangeMinCert := ⟨(2600 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4317⟩
def lmin_s15_98 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s15_99 : LagrangeMinCert := ⟨(2800 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4671⟩
def lmin_s15_100 : LagrangeMinCert := ⟨(2900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4829⟩
def lmin_s15_101 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s15_102 : LagrangeMinCert := ⟨(3100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 5162⟩
def lmin_s15_103 : LagrangeMinCert := ⟨(3200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5361⟩
def lmin_s15_104 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s15_105 : LagrangeMinCert := ⟨(3400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5675⟩
def lmin_s15_106 : LagrangeMinCert := ⟨(3500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5838⟩
def lmin_s15_107 : LagrangeMinCert := ⟨(3600 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 6007⟩
def lmin_s15_108 : LagrangeMinCert := ⟨(3700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6223⟩
def lmin_s15_109 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s15_110 : LagrangeMinCert := ⟨(3900 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6531⟩
def lmin_s15_111 : LagrangeMinCert := ⟨(4000 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6691⟩
def lmin_s15_112 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s15_113 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s15_114 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s15_115 : LagrangeMinCert := ⟨(4500 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7564⟩
def lmin_s15_116 : LagrangeMinCert := ⟨(4700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7880⟩
def lmin_s15_117 : LagrangeMinCert := ⟨(4800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8043⟩
def lmin_s15_118 : LagrangeMinCert := ⟨(5000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8379⟩
def lmin_s15_119 : LagrangeMinCert := ⟨(5100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8628⟩
def lmin_s15_120 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s15_121 : LagrangeMinCert := ⟨(5300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8931⟩
def lmin_s15_122 : LagrangeMinCert := ⟨(5400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9086⟩
def lmin_s15_123 : LagrangeMinCert := ⟨(5500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9244⟩
def lmin_s15_124 : LagrangeMinCert := ⟨(5600 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9405⟩
def lmin_s15_125 : LagrangeMinCert := ⟨(5800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9736⟩
def lmin_s15_126 : LagrangeMinCert := ⟨(5900 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9905⟩
def lmin_s15_127 : LagrangeMinCert := ⟨(6000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10183⟩
def lmin_s15_128 : LagrangeMinCert := ⟨(6100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10332⟩
def lmin_s15_129 : LagrangeMinCert := ⟨(6200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10483⟩
def lmin_s15_130 : LagrangeMinCert := ⟨(6300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10636⟩
def lmin_s15_131 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s15_132 : LagrangeMinCert := ⟨(6500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10949⟩
def lmin_s15_133 : LagrangeMinCert := ⟨(6600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11109⟩
def lmin_s15_134 : LagrangeMinCert := ⟨(6700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11272⟩
def lmin_s15_135 : LagrangeMinCert := ⟨(6800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11436⟩
def lmin_s15_136 : LagrangeMinCert := ⟨(6900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11603⟩
def lmin_s15_137 : LagrangeMinCert := ⟨(7000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11773⟩
def lmin_s15_138 : LagrangeMinCert := ⟨(7100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11945⟩
def lmin_s15_139 : LagrangeMinCert := ⟨(7200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12234⟩
def lmin_s15_140 : LagrangeMinCert := ⟨(7300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12383⟩
def lmin_s15_141 : LagrangeMinCert := ⟨(7400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12535⟩
def lmin_s15_142 : LagrangeMinCert := ⟨(7600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12843⟩
def lmin_s15_143 : LagrangeMinCert := ⟨(7700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13000⟩
def lmin_s15_144 : LagrangeMinCert := ⟨(7800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13158⟩
def lmin_s15_145 : LagrangeMinCert := ⟨(7900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13319⟩
def lmin_s15_146 : LagrangeMinCert := ⟨(8000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13482⟩
def lmin_s15_147 : LagrangeMinCert := ⟨(8100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13646⟩
def lmin_s15_148 : LagrangeMinCert := ⟨(8200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13813⟩
def lmin_s15_149 : LagrangeMinCert := ⟨(8300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13982⟩
def lmin_s15_150 : LagrangeMinCert := ⟨(8400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14153⟩
def lmin_s15_151 : LagrangeMinCert := ⟨(8700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14793⟩
def lmin_s15_152 : LagrangeMinCert := ⟨(8800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14943⟩
def lmin_s15_153 : LagrangeMinCert := ⟨(8900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15095⟩
def lmin_s15_154 : LagrangeMinCert := ⟨(9100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15404⟩
def lmin_s15_155 : LagrangeMinCert := ⟨(9300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15719⟩
def lmin_s15_156 : LagrangeMinCert := ⟨(9400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15878⟩
def lmin_s15_157 : LagrangeMinCert := ⟨(9500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16040⟩
def lmin_s15_158 : LagrangeMinCert := ⟨(9600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16203⟩
def lmin_s15_159 : LagrangeMinCert := ⟨(9700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16368⟩
def lmin_s15_160 : LagrangeMinCert := ⟨(9900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16702⟩
def lmin_s15_161 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s15_162 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s15_163 : LagrangeMinCert := ⟨(12000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 20273⟩
def lmin_s15_164 : LagrangeMinCert := ⟨(13000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 22104⟩
def lmin_s15_165 : LagrangeMinCert := ⟨(14000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 23690⟩
def lmin_s15_166 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s15_167 : LagrangeMinCert := ⟨(16000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 27203⟩
def lmin_s15_168 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s15_169 : LagrangeMinCert := ⟨(18000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 30483⟩
def lmin_s15_170 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s15_171 : LagrangeMinCert := ⟨(20000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 33971⟩
def lmin_s15_172 : LagrangeMinCert := ⟨(21000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 35589⟩
def lmin_s15_173 : LagrangeMinCert := ⟨(22000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 37283⟩
def lmin_s15_174 : LagrangeMinCert := ⟨(23000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 39352⟩
def lmin_s15_175 : LagrangeMinCert := ⟨(24000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 40868⟩
def lmin_s15_176 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s15_177 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s15_178 : LagrangeMinCert := ⟨(27000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 45777⟩
def lmin_s15_179 : LagrangeMinCert := ⟨(28000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 48026⟩
def lmin_s15_180 : LagrangeMinCert := ⟨(29000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 49516⟩
def lmin_s15_181 : LagrangeMinCert := ⟨(30000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 51052⟩
def lmin_s15_182 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s15_183 : LagrangeMinCert := ⟨(32000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 54269⟩
def lmin_s15_184 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s15_185 : LagrangeMinCert := ⟨(34000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 58541⟩
def lmin_s15_186 : LagrangeMinCert := ⟨(35000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 59995⟩
def lmin_s15_187 : LagrangeMinCert := ⟨(36000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 61486⟩
def lmin_s15_188 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s15_189 : LagrangeMinCert := ⟨(38000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 64579⟩
def lmin_s15_190 : LagrangeMinCert := ⟨(39000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 66183⟩
def lmin_s15_191 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s15_192 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s15_193 : LagrangeMinCert := ⟨(43000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 73900⟩
def lmin_s15_194 : LagrangeMinCert := ⟨(44000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 75361⟩
def lmin_s15_195 : LagrangeMinCert := ⟨(45000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 76852⟩
def lmin_s15_196 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s15_197 : LagrangeMinCert := ⟨(47000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 79921⟩
def lmin_s15_198 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s15_199 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s15_200 : LagrangeMinCert := ⟨(50000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 84756⟩
def lmin_s15_201 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s15_202 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s15_203 : LagrangeMinCert := ⟨(53000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 91380⟩
def lmin_s15_204 : LagrangeMinCert := ⟨(54000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 92809⟩
def lmin_s15_205 : LagrangeMinCert := ⟨(55000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 94260⟩
def lmin_s15_206 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s15_207 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s15_208 : LagrangeMinCert := ⟨(58000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 98752⟩
def lmin_s15_209 : LagrangeMinCert := ⟨(59000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 100296⟩
def lmin_s15_210 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s15_211 : LagrangeMinCert := ⟨(61000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 103457⟩
def lmin_s15_212 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s15_213 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s15_214 : LagrangeMinCert := ⟨(64000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 108386⟩
def lmin_s15_215 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s15_216 : LagrangeMinCert := ⟨(67000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 115504⟩
def lmin_s15_217 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s15_218 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s15_219 : LagrangeMinCert := ⟨(70000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 119812⟩
def lmin_s15_220 : LagrangeMinCert := ⟨(73000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 124280⟩
def lmin_s15_221 : LagrangeMinCert := ⟨(75000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 127352⟩
def lmin_s15_222 : LagrangeMinCert := ⟨(76000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 128916⟩
def lmin_s15_223 : LagrangeMinCert := ⟨(77000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 130499⟩
def lmin_s15_224 : LagrangeMinCert := ⟨(78000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 132101⟩
def lmin_s15_225 : LagrangeMinCert := ⟨(79000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 133724⟩
def lmin_s15_226 : LagrangeMinCert := ⟨(81000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 137028⟩
def lmin_s15_227 : LagrangeMinCert := ⟨(82000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 138711⟩
def lmin_s15_228 : LagrangeMinCert := ⟨(83000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 140414⟩
def lmin_s15_229 : LagrangeMinCert := ⟨(84000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 142139⟩
def lmin_s15_230 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s15_231 : LagrangeMinCert := ⟨(86000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 147978⟩
def lmin_s15_232 : LagrangeMinCert := ⟨(87000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 149394⟩
def lmin_s15_233 : LagrangeMinCert := ⟨(88000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 150824⟩
def lmin_s15_234 : LagrangeMinCert := ⟨(89000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 152268⟩
def lmin_s15_235 : LagrangeMinCert := ⟨(91000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 155198⟩
def lmin_s15_236 : LagrangeMinCert := ⟨(92000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 156683⟩
def lmin_s15_237 : LagrangeMinCert := ⟨(93000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 158183⟩
def lmin_s15_238 : LagrangeMinCert := ⟨(94000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 159698⟩
def lmin_s15_239 : LagrangeMinCert := ⟨(95000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 161227⟩
def lmin_s15_240 : LagrangeMinCert := ⟨(96000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 162770⟩
def lmin_s15_241 : LagrangeMinCert := ⟨(97000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 164328⟩
def lmin_s15_242 : LagrangeMinCert := ⟨(98000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 165901⟩
def lmin_s15_243 : LagrangeMinCert := ⟨(99000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 167490⟩
def lmin_s15_244 : LagrangeMinCert := ⟨(100000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 169093⟩
def lmin_s15_245 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s15_246 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s15_247 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s15_248 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s15_249 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s15_250 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s15_251 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s15_252 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s15_253 : LagrangeMinCert := ⟨(190000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 366434⟩
def lmin_s15_254 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s15_255 : LagrangeMinCert := ⟨(210000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 406535⟩
def lmin_s15_256 : LagrangeMinCert := ⟨(220000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 424404⟩
def lmin_s15_257 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s15_258 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s15_259 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s15_260 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s15_261 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s15_262 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s15_263 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s15_264 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s15_265 : LagrangeMinCert := ⟨(310000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 597872⟩
def lmin_s15_266 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s15_267 : LagrangeMinCert := ⟨(330000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 638763⟩
def lmin_s15_268 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s15_269 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s15_270 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s15_271 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s15_272 : LagrangeMinCert := ⟨(380000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 736316⟩
def lmin_s15_273 : LagrangeMinCert := ⟨(390000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 754266⟩
def lmin_s15_274 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s15_275 : LagrangeMinCert := ⟨(410000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 791488⟩
def lmin_s15_276 : LagrangeMinCert := ⟨(420000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 810782⟩
def lmin_s15_277 : LagrangeMinCert := ⟨(430000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 835765⟩
def lmin_s15_278 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s15_279 : LagrangeMinCert := ⟨(450000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 871070⟩
def lmin_s15_280 : LagrangeMinCert := ⟨(460000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 889277⟩
def lmin_s15_281 : LagrangeMinCert := ⟨(470000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 907865⟩
def lmin_s15_282 : LagrangeMinCert := ⟨(480000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 926842⟩
def lmin_s15_283 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s15_284 : LagrangeMinCert := ⟨(500000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 972474⟩
def lmin_s15_285 : LagrangeMinCert := ⟨(510000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 989854⟩
def lmin_s15_286 : LagrangeMinCert := ⟨(520000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1007545⟩
def lmin_s15_287 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s15_288 : LagrangeMinCert := ⟨(540000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1043880⟩
def lmin_s15_289 : LagrangeMinCert := ⟨(550000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1062536⟩
def lmin_s15_290 : LagrangeMinCert := ⟨(560000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1081525⟩
def lmin_s15_291 : LagrangeMinCert := ⟨(570000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1100853⟩
def lmin_s15_292 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s15_293 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s15_294 : LagrangeMinCert := ⟨(600000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1164159⟩
def lmin_s15_295 : LagrangeMinCert := ⟨(610000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1181895⟩
def lmin_s15_296 : LagrangeMinCert := ⟨(620000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1199901⟩
def lmin_s15_297 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s15_298 : LagrangeMinCert := ⟨(660000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1274708⟩
def lmin_s15_299 : LagrangeMinCert := ⟨(670000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1294127⟩
def lmin_s15_300 : LagrangeMinCert := ⟨(680000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1324584⟩
def lmin_s15_301 : LagrangeMinCert := ⟨(690000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1341732⟩
def lmin_s15_302 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s15_303 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s15_304 : LagrangeMinCert := ⟨(720000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1394520⟩
def lmin_s15_305 : LagrangeMinCert := ⟨(730000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1412573⟩
def lmin_s15_306 : LagrangeMinCert := ⟨(740000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1430860⟩
def lmin_s15_307 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s15_308 : LagrangeMinCert := ⟨(760000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1468147⟩
def lmin_s15_309 : LagrangeMinCert := ⟨(770000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1487153⟩
def lmin_s15_310 : LagrangeMinCert := ⟨(780000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1506405⟩
def lmin_s15_311 : LagrangeMinCert := ⟨(790000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1525906⟩
def lmin_s15_312 : LagrangeMinCert := ⟨(800000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1558572⟩
def lmin_s15_313 : LagrangeMinCert := ⟨(830000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1610404⟩
def lmin_s15_314 : LagrangeMinCert := ⟨(840000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1628061⟩
def lmin_s15_315 : LagrangeMinCert := ⟨(850000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1645912⟩
def lmin_s15_316 : LagrangeMinCert := ⟨(860000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1663958⟩
def lmin_s15_317 : LagrangeMinCert := ⟨(870000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1682203⟩
def lmin_s15_318 : LagrangeMinCert := ⟨(880000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1700647⟩
def lmin_s15_319 : LagrangeMinCert := ⟨(890000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1719294⟩
def lmin_s15_320 : LagrangeMinCert := ⟨(900000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1738144⟩
def lmin_s15_321 : LagrangeMinCert := ⟨(910000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1757202⟩
def lmin_s15_322 : LagrangeMinCert := ⟨(920000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1776468⟩
def lmin_s15_323 : LagrangeMinCert := ⟨(930000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1795946⟩
def lmin_s15_324 : LagrangeMinCert := ⟨(940000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1832534⟩
def lmin_s15_325 : LagrangeMinCert := ⟨(950000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1849493⟩
def lmin_s15_326 : LagrangeMinCert := ⟨(960000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1866608⟩
def lmin_s15_327 : LagrangeMinCert := ⟨(970000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1883883⟩
def lmin_s15_328 : LagrangeMinCert := ⟨(980000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1901316⟩
def lmin_s15_329 : LagrangeMinCert := ⟨(990000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1918912⟩
def lmin_s15_330 : LagrangeMinCert := ⟨(1000000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1936670⟩
def lmin_s15_331 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s15_332 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s15_333 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s15_334 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s15_335 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s15_336 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s15_337 : LagrangeMinCert := ⟨(1700000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3285866⟩
def lmin_s15_338 : LagrangeMinCert := ⟨(1800000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3469027⟩
def lmin_s15_339 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s15_340 : LagrangeMinCert := ⟨(2000000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3869565⟩
def lmin_s15_341 : LagrangeMinCert := ⟨(2100000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4048027⟩
def lmin_s15_342 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s15_343 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s15_344 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s15_345 : LagrangeMinCert := ⟨(2500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4817793⟩
def lmin_s15_346 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s15_347 : LagrangeMinCert := ⟨(2700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5191014⟩
def lmin_s15_348 : LagrangeMinCert := ⟨(2800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5433943⟩
def lmin_s15_349 : LagrangeMinCert := ⟨(2900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5603486⟩
def lmin_s15_350 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s15_351 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s15_352 : LagrangeMinCert := ⟨(3200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6144505⟩
def lmin_s15_353 : LagrangeMinCert := ⟨(3300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6336208⟩
def lmin_s15_354 : LagrangeMinCert := ⟨(3400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6592372⟩
def lmin_s15_355 : LagrangeMinCert := ⟨(3500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6760447⟩
def lmin_s15_356 : LagrangeMinCert := ⟨(3600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6932806⟩
def lmin_s15_357 : LagrangeMinCert := ⟨(3700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7109557⟩
def lmin_s15_358 : LagrangeMinCert := ⟨(3800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7290812⟩
def lmin_s15_359 : LagrangeMinCert := ⟨(3900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7476687⟩
def lmin_s15_360 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s15_361 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s15_362 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s15_363 : LagrangeMinCert := ⟨(4300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8288795⟩
def lmin_s15_364 : LagrangeMinCert := ⟨(4400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8460649⟩
def lmin_s15_365 : LagrangeMinCert := ⟨(4500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8636065⟩
def lmin_s15_366 : LagrangeMinCert := ⟨(4600000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8815117⟩
def lmin_s15_367 : LagrangeMinCert := ⟨(4700000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8997880⟩
def lmin_s15_368 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s15_369 : LagrangeMinCert := ⟨(4900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9374846⟩
def lmin_s15_370 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s15_371 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s15_372 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s15_373 : LagrangeMinCert := ⟨(5300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10195652⟩
def lmin_s15_374 : LagrangeMinCert := ⟨(5400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10366678⟩
def lmin_s15_375 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s15_376 : LagrangeMinCert := ⟨(5600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10717382⟩
def lmin_s15_377 : LagrangeMinCert := ⟨(5700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10897157⟩
def lmin_s15_378 : LagrangeMinCert := ⟨(5800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11079946⟩
def lmin_s15_379 : LagrangeMinCert := ⟨(5900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11265800⟩
def lmin_s15_380 : LagrangeMinCert := ⟨(6000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11454770⟩
def lmin_s15_381 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s15_382 : LagrangeMinCert := ⟨(6200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 11999328⟩
def lmin_s15_383 : LagrangeMinCert := ⟨(6300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12161286⟩
def lmin_s15_384 : LagrangeMinCert := ⟨(6400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12325428⟩
def lmin_s15_385 : LagrangeMinCert := ⟨(6500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12491786⟩
def lmin_s15_386 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s15_387 : LagrangeMinCert := ⟨(6700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12831265⟩
def lmin_s15_388 : LagrangeMinCert := ⟨(6800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13004447⟩
def lmin_s15_389 : LagrangeMinCert := ⟨(6900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13179966⟩
def lmin_s15_390 : LagrangeMinCert := ⟨(7000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13357853⟩
def lmin_s15_391 : LagrangeMinCert := ⟨(7100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13538139⟩
def lmin_s15_392 : LagrangeMinCert := ⟨(7200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13720858⟩
def lmin_s15_393 : LagrangeMinCert := ⟨(7300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13906042⟩
def lmin_s15_394 : LagrangeMinCert := ⟨(7400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14093725⟩
def lmin_s15_395 : LagrangeMinCert := ⟨(7500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14283939⟩
def lmin_s15_396 : LagrangeMinCert := ⟨(7600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14716048⟩
def lmin_s15_397 : LagrangeMinCert := ⟨(7700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14874929⟩
def lmin_s15_398 : LagrangeMinCert := ⟨(7900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15197853⟩
def lmin_s15_399 : LagrangeMinCert := ⟨(8000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15361934⟩
def lmin_s15_400 : LagrangeMinCert := ⟨(8200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15695427⟩
def lmin_s15_401 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s15_402 : LagrangeMinCert := ⟨(8400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16036157⟩
def lmin_s15_403 : LagrangeMinCert := ⟨(8500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16209285⟩
def lmin_s15_404 : LagrangeMinCert := ⟨(8600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16384282⟩
def lmin_s15_405 : LagrangeMinCert := ⟨(8700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16561167⟩
def lmin_s15_406 : LagrangeMinCert := ⟨(8800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16739961⟩
def lmin_s15_407 : LagrangeMinCert := ⟨(8900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16920684⟩
def lmin_s15_408 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s15_409 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s15_410 : LagrangeMinCert := ⟨(9300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17663291⟩
def lmin_s15_411 : LagrangeMinCert := ⟨(9400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17853978⟩
def lmin_s15_412 : LagrangeMinCert := ⟨(9500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18356430⟩
def lmin_s15_413 : LagrangeMinCert := ⟨(9600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18513963⟩
def lmin_s15_414 : LagrangeMinCert := ⟨(9700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18672848⟩
def lmin_s15_415 : LagrangeMinCert := ⟨(9800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18833096⟩
def lmin_s15_416 : LagrangeMinCert := ⟨(10000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 19157729⟩
def lmin_s15_417 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s15_418 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s15_419 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s15_420 : LagrangeMinCert := ⟨(14000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 26456926⟩
def lmin_s15_421 : LagrangeMinCert := ⟨(15000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 28305209⟩
def lmin_s15_422 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s15_423 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s15_424 : LagrangeMinCert := ⟨(18000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 33869477⟩
def lmin_s15_425 : LagrangeMinCert := ⟨(19000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 35712112⟩
def lmin_s15_426 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s15_427 : LagrangeMinCert := ⟨(21000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 39689529⟩
def lmin_s15_428 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s15_429 : LagrangeMinCert := ⟨(23000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 43101709⟩
def lmin_s15_430 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s15_431 : LagrangeMinCert := ⟨(25000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 47699722⟩
def lmin_s15_432 : LagrangeMinCert := ⟨(26000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 49242651⟩
def lmin_s15_433 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s15_434 : LagrangeMinCert := ⟨(28000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 52479804⟩
def lmin_s15_435 : LagrangeMinCert := ⟨(29000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 54177302⟩
def lmin_s15_436 : LagrangeMinCert := ⟨(30000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 55929684⟩
def lmin_s15_437 : LagrangeMinCert := ⟨(31000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 57738724⟩
def lmin_s15_438 : LagrangeMinCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 60996854⟩
def lmin_s15_439 : LagrangeMinCert := ⟨(33000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 62500840⟩
def lmin_s15_440 : LagrangeMinCert := ⟨(34000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 64041900⟩
def lmin_s15_441 : LagrangeMinCert := ⟨(35000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 65620947⟩
def lmin_s15_442 : LagrangeMinCert := ⟨(36000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 67238914⟩
def lmin_s15_443 : LagrangeMinCert := ⟨(37000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 68896761⟩
def lmin_s15_444 : LagrangeMinCert := ⟨(38000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 70595469⟩
def lmin_s15_445 : LagrangeMinCert := ⟨(39000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 72336044⟩
def lmin_s15_446 : LagrangeMinCert := ⟨(40000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 74119515⟩
def lmin_s15_447 : LagrangeMinCert := ⟨(41000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 75946939⟩
def lmin_s15_448 : LagrangeMinCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 79672826⟩
def lmin_s15_449 : LagrangeMinCert := ⟨(43000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 81157288⟩
def lmin_s15_450 : LagrangeMinCert := ⟨(44000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 82669402⟩
def lmin_s15_451 : LagrangeMinCert := ⟨(45000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 84209681⟩
def lmin_s15_452 : LagrangeMinCert := ⟨(46000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 85778650⟩
def lmin_s15_453 : LagrangeMinCert := ⟨(47000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 87376843⟩
def lmin_s15_454 : LagrangeMinCert := ⟨(48000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 89004803⟩
def lmin_s15_455 : LagrangeMinCert := ⟨(49000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 90663083⟩
def lmin_s15_456 : LagrangeMinCert := ⟨(50000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 92352248⟩
def lmin_s15_457 : LagrangeMinCert := ⟨(51000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 94072872⟩
def lmin_s15_458 : LagrangeMinCert := ⟨(52000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 95825540⟩
def lmin_s15_459 : LagrangeMinCert := ⟨(53000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 97610847⟩
def lmin_s15_460 : LagrangeMinCert := ⟨(54000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 99429401⟩
def lmin_s15_461 : LagrangeMinCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 104065238⟩
def lmin_s15_462 : LagrangeMinCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 105516480⟩
def lmin_s15_463 : LagrangeMinCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 106987956⟩
def lmin_s15_464 : LagrangeMinCert := ⟨(58000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 108479947⟩
def lmin_s15_465 : LagrangeMinCert := ⟨(59000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 109992740⟩
def lmin_s15_466 : LagrangeMinCert := ⟨(60000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 111526622⟩
def lmin_s15_467 : LagrangeMinCert := ⟨(61000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 113081889⟩
def lmin_s15_468 : LagrangeMinCert := ⟨(63000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 116257771⟩
def lmin_s15_469 : LagrangeMinCert := ⟨(64000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 117878993⟩
def lmin_s15_470 : LagrangeMinCert := ⟨(65000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 119522816⟩
def lmin_s15_471 : LagrangeMinCert := ⟨(66000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 121189554⟩
def lmin_s15_472 : LagrangeMinCert := ⟨(67000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 122879525⟩
def lmin_s15_473 : LagrangeMinCert := ⟨(68000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 124593053⟩
def lmin_s15_474 : LagrangeMinCert := ⟨(69000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 126330467⟩
def lmin_s15_475 : LagrangeMinCert := ⟨(70000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 128092098⟩
def lmin_s15_476 : LagrangeMinCert := ⟨(71000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 129878283⟩
def lmin_s15_477 : LagrangeMinCert := ⟨(72000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 131689364⟩
def lmin_s15_478 : LagrangeMinCert := ⟨(73000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 133525688⟩
def lmin_s15_479 : LagrangeMinCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 141918835⟩
def lmin_s15_480 : LagrangeMinCert := ⟨(77000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 143384752⟩
def lmin_s15_481 : LagrangeMinCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 144865806⟩
def lmin_s15_482 : LagrangeMinCert := ⟨(79000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 146362154⟩
def lmin_s15_483 : LagrangeMinCert := ⟨(80000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 147873954⟩
def lmin_s15_484 : LagrangeMinCert := ⟨(82000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 150944549⟩
def lmin_s15_485 : LagrangeMinCert := ⟨(83000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 152503668⟩
def lmin_s15_486 : LagrangeMinCert := ⟨(84000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 154078886⟩
def lmin_s15_487 : LagrangeMinCert := ⟨(85000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 155670369⟩
def lmin_s15_488 : LagrangeMinCert := ⟨(87000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 158902803⟩
def lmin_s15_489 : LagrangeMinCert := ⟨(88000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 160544095⟩
def lmin_s15_490 : LagrangeMinCert := ⟨(89000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 162202334⟩
def lmin_s15_491 : LagrangeMinCert := ⟨(90000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 163877694⟩
def lmin_s15_492 : LagrangeMinCert := ⟨(91000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 165570351⟩
def lmin_s15_493 : LagrangeMinCert := ⟨(92000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 167280485⟩
def lmin_s15_494 : LagrangeMinCert := ⟨(93000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 169008275⟩
def lmin_s15_495 : LagrangeMinCert := ⟨(94000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 170753903⟩
def lmin_s15_496 : LagrangeMinCert := ⟨(96000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 174299411⟩
def lmin_s15_497 : LagrangeMinCert := ⟨(97000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 176099665⟩
def lmin_s15_498 : LagrangeMinCert := ⟨(98000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 177918504⟩
def lmin_s15_499 : LagrangeMinCert := ⟨(99000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 185340535⟩
def lmin_s15_500 : LagrangeMinCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 186742455⟩
def lmin_s15_501 : LagrangeMinCert := ⟨(110000000 : ℚ), (1001 : ℚ) / 10000, (501 : ℚ) / 5000, 4, (1 : ℚ) / 268300490⟩
def lmin_s15_502 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s15_503 : LagrangeMinCert := ⟨(130000000 : ℚ), (49 : ℚ) / 500, (981 : ℚ) / 10000, 4, (1 : ℚ) / 317632941⟩
def lmin_s15_504 : LagrangeMinCert := ⟨(140000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 342323935⟩
def lmin_s15_505 : LagrangeMinCert := ⟨(150000000 : ℚ), (481 : ℚ) / 5000, (963 : ℚ) / 10000, 4, (1 : ℚ) / 367038338⟩
def lmin_s15_506 : LagrangeMinCert := ⟨(160000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 391752284⟩
def lmin_s15_507 : LagrangeMinCert := ⟨(170000000 : ℚ), (947 : ℚ) / 10000, (237 : ℚ) / 2500, 4, (1 : ℚ) / 416493302⟩
def lmin_s15_508 : LagrangeMinCert := ⟨(180000000 : ℚ), (47 : ℚ) / 500, (941 : ℚ) / 10000, 4, (1 : ℚ) / 441244879⟩
def lmin_s15_509 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s15_510 : LagrangeMinCert := ⟨(200000000 : ℚ), (58 : ℚ) / 625, (929 : ℚ) / 10000, 4, (1 : ℚ) / 490764903⟩
def lmin_s15_511 : LagrangeMinCert := ⟨(210000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 515550463⟩
def lmin_s15_512 : LagrangeMinCert := ⟨(220000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 540332998⟩
def lmin_s15_513 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s15_514 : LagrangeMinCert := ⟨(240000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 589938856⟩
def lmin_s15_515 : LagrangeMinCert := ⟨(250000000 : ℚ), (451 : ℚ) / 5000, (903 : ℚ) / 10000, 4, (1 : ℚ) / 614760301⟩
def lmin_s15_516 : LagrangeMinCert := ⟨(260000000 : ℚ), (449 : ℚ) / 5000, (899 : ℚ) / 10000, 4, (1 : ℚ) / 639577451⟩
def lmin_s15_517 : LagrangeMinCert := ⟨(270000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 664424751⟩
def lmin_s15_518 : LagrangeMinCert := ⟨(280000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 689259934⟩
def lmin_s15_519 : LagrangeMinCert := ⟨(290000000 : ℚ), (177 : ℚ) / 2000, (443 : ℚ) / 5000, 4, (1 : ℚ) / 714108466⟩
def lmin_s15_520 : LagrangeMinCert := ⟨(300000000 : ℚ), (441 : ℚ) / 5000, (883 : ℚ) / 10000, 4, (1 : ℚ) / 738944770⟩
def lmin_s15_521 : LagrangeMinCert := ⟨(310000000 : ℚ), (439 : ℚ) / 5000, (879 : ℚ) / 10000, 4, (1 : ℚ) / 763806217⟩
def lmin_s15_522 : LagrangeMinCert := ⟨(320000000 : ℚ), (437 : ℚ) / 5000, (7 : ℚ) / 80, 4, (1 : ℚ) / 788688211⟩
def lmin_s15_523 : LagrangeMinCert := ⟨(330000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 813543949⟩
def lmin_s15_524 : LagrangeMinCert := ⟨(340000000 : ℚ), (217 : ℚ) / 2500, (869 : ℚ) / 10000, 4, (1 : ℚ) / 838415692⟩
def lmin_s15_525 : LagrangeMinCert := ⟨(350000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 863297510⟩
def lmin_s15_526 : LagrangeMinCert := ⟨(360000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 888212519⟩
def lmin_s15_527 : LagrangeMinCert := ⟨(370000000 : ℚ), (429 : ℚ) / 5000, (859 : ℚ) / 10000, 4, (1 : ℚ) / 913107501⟩
def lmin_s15_528 : LagrangeMinCert := ⟨(380000000 : ℚ), (107 : ℚ) / 1250, (857 : ℚ) / 10000, 4, (1 : ℚ) / 937975148⟩
def lmin_s15_529 : LagrangeMinCert := ⟨(390000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 962879106⟩
def lmin_s15_530 : LagrangeMinCert := ⟨(400000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 987794007⟩
def lmin_s15_531 : LagrangeMinCert := ⟨(410000000 : ℚ), (847 : ℚ) / 10000, (53 : ℚ) / 625, 4, (1 : ℚ) / 1012725825⟩
def lmin_s15_532 : LagrangeMinCert := ⟨(420000000 : ℚ), (169 : ℚ) / 2000, (423 : ℚ) / 5000, 4, (1 : ℚ) / 1037615839⟩
def lmin_s15_533 : LagrangeMinCert := ⟨(430000000 : ℚ), (421 : ℚ) / 5000, (843 : ℚ) / 10000, 4, (1 : ℚ) / 1062558518⟩
def lmin_s15_534 : LagrangeMinCert := ⟨(440000000 : ℚ), (21 : ℚ) / 250, (841 : ℚ) / 10000, 4, (1 : ℚ) / 1087462921⟩
def lmin_s15_535 : LagrangeMinCert := ⟨(450000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 1112389146⟩
def lmin_s15_536 : LagrangeMinCert := ⟨(460000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 1137338079⟩
def lmin_s15_537 : LagrangeMinCert := ⟨(470000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 1162263489⟩
def lmin_s15_538 : LagrangeMinCert := ⟨(480000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 1187200179⟩
def lmin_s15_539 : LagrangeMinCert := ⟨(490000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 1212144872⟩
def lmin_s15_540 : LagrangeMinCert := ⟨(500000000 : ℚ), (413 : ℚ) / 5000, (827 : ℚ) / 10000, 4, (1 : ℚ) / 1237129918⟩
def lmin_s15_541 : LagrangeMinCert := ⟨(510000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 1262076763⟩
def lmin_s15_542 : LagrangeMinCert := ⟨(520000000 : ℚ), (411 : ℚ) / 5000, (823 : ℚ) / 10000, 4, (1 : ℚ) / 1287031095⟩
def lmin_s15_543 : LagrangeMinCert := ⟨(530000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 1311992628⟩
def lmin_s15_544 : LagrangeMinCert := ⟨(540000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 1336961754⟩
def lmin_s15_545 : LagrangeMinCert := ⟨(550000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 1361886993⟩
def lmin_s15_546 : LagrangeMinCert := ⟨(560000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 1386855189⟩
def lmin_s15_547 : LagrangeMinCert := ⟨(570000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 1411830278⟩
def lmin_s15_548 : LagrangeMinCert := ⟨(580000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 1436815106⟩
def lmin_s15_549 : LagrangeMinCert := ⟨(590000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 1461813141⟩
def lmin_s15_550 : LagrangeMinCert := ⟨(600000000 : ℚ), (101 : ℚ) / 1250, (809 : ℚ) / 10000, 4, (1 : ℚ) / 1486759981⟩
def lmin_s15_551 : LagrangeMinCert := ⟨(610000000 : ℚ), (403 : ℚ) / 5000, (807 : ℚ) / 10000, 4, (1 : ℚ) / 1511749750⟩
def lmin_s15_552 : LagrangeMinCert := ⟨(620000000 : ℚ), (201 : ℚ) / 2500, (161 : ℚ) / 2000, 4, (1 : ℚ) / 1536760290⟩
def lmin_s15_553 : LagrangeMinCert := ⟨(630000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 1561719141⟩
def lmin_s15_554 : LagrangeMinCert := ⟨(640000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 1586724525⟩
def lmin_s15_555 : LagrangeMinCert := ⟨(650000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 1611762739⟩
def lmin_s15_556 : LagrangeMinCert := ⟨(660000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 1636710471⟩
def lmin_s15_557 : LagrangeMinCert := ⟨(670000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 1661754383⟩
def lmin_s15_558 : LagrangeMinCert := ⟨(680000000 : ℚ), (159 : ℚ) / 2000, (199 : ℚ) / 2500, 4, (1 : ℚ) / 1686712655⟩
def lmin_s15_559 : LagrangeMinCert := ⟨(690000000 : ℚ), (793 : ℚ) / 10000, (397 : ℚ) / 5000, 4, (1 : ℚ) / 1711769777⟩
def lmin_s15_560 : LagrangeMinCert := ⟨(700000000 : ℚ), (99 : ℚ) / 1250, (793 : ℚ) / 10000, 4, (1 : ℚ) / 1736730723⟩
def lmin_s15_561 : LagrangeMinCert := ⟨(710000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 1761726847⟩
def lmin_s15_562 : LagrangeMinCert := ⟨(720000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 1786769325⟩
def lmin_s15_563 : LagrangeMinCert := ⟨(730000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 1811757159⟩
def lmin_s15_564 : LagrangeMinCert := ⟨(740000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 1836837978⟩
def lmin_s15_565 : LagrangeMinCert := ⟨(760000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 1886814212⟩
def lmin_s15_566 : LagrangeMinCert := ⟨(770000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 1911834193⟩
def lmin_s15_567 : LagrangeMinCert := ⟨(780000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 1936899706⟩
def lmin_s15_568 : LagrangeMinCert := ⟨(790000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 1961901420⟩
def lmin_s15_569 : LagrangeMinCert := ⟨(800000000 : ℚ), (779 : ℚ) / 10000, (39 : ℚ) / 500, 4, (1 : ℚ) / 1986918464⟩
def lmin_s15_570 : LagrangeMinCert := ⟨(810000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 2011948818⟩
def lmin_s15_571 : LagrangeMinCert := ⟨(820000000 : ℚ), (97 : ℚ) / 1250, (777 : ℚ) / 10000, 4, (1 : ℚ) / 2037036750⟩
def lmin_s15_572 : LagrangeMinCert := ⟨(830000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 2062048098⟩
def lmin_s15_573 : LagrangeMinCert := ⟨(850000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 2112099908⟩
def lmin_s15_574 : LagrangeMinCert := ⟨(860000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 2137137524⟩
def lmin_s15_575 : LagrangeMinCert := ⟨(870000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 2162181244⟩
def lmin_s15_576 : LagrangeMinCert := ⟨(880000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 2187304638⟩
def lmin_s15_577 : LagrangeMinCert := ⟨(890000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 2212335264⟩
def lmin_s15_578 : LagrangeMinCert := ⟨(900000000 : ℚ), (767 : ℚ) / 10000, (48 : ℚ) / 625, 4, (1 : ℚ) / 2237371583⟩
def lmin_s15_579 : LagrangeMinCert := ⟨(910000000 : ℚ), (383 : ℚ) / 5000, (767 : ℚ) / 10000, 4, (1 : ℚ) / 2262412867⟩
def lmin_s15_580 : LagrangeMinCert := ⟨(920000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 2287458500⟩
def lmin_s15_581 : LagrangeMinCert := ⟨(930000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 2312507976⟩
def lmin_s15_582 : LagrangeMinCert := ⟨(940000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 2337560902⟩
def lmin_s15_583 : LagrangeMinCert := ⟨(950000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 2362616993⟩
def lmin_s15_584 : LagrangeMinCert := ⟨(960000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 2387676074⟩
def lmin_s15_585 : LagrangeMinCert := ⟨(970000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 2412738079⟩
def lmin_s15_586 : LagrangeMinCert := ⟨(990000000 : ℚ), (379 : ℚ) / 5000, (759 : ℚ) / 10000, 4, (1 : ℚ) / 2462871132⟩
def lmin_s15_587 : LagrangeMinCert := ⟨(1000000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 2487942582⟩
def lmin_s15_588 : LagrangeMinCert := ⟨(1100000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 2738683982⟩
def lmin_s15_589 : LagrangeMinCert := ⟨(1200000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 2989554589⟩
def lmin_s15_590 : LagrangeMinCert := ⟨(1300000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 3240686651⟩
def lmin_s15_591 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s15_592 : LagrangeMinCert := ⟨(1500000000 : ℚ), (719 : ℚ) / 10000, (9 : ℚ) / 125, 4, (1 : ℚ) / 3743046009⟩
def lmin_s15_593 : LagrangeMinCert := ⟨(1600000000 : ℚ), (713 : ℚ) / 10000, (357 : ℚ) / 5000, 4, (1 : ℚ) / 3994457653⟩
def lmin_s15_594 : LagrangeMinCert := ⟨(1700000000 : ℚ), (177 : ℚ) / 2500, (709 : ℚ) / 10000, 4, (1 : ℚ) / 4245752877⟩
def lmin_s15_595 : LagrangeMinCert := ⟨(1800000000 : ℚ), (703 : ℚ) / 10000, (44 : ℚ) / 625, 4, (1 : ℚ) / 4497253320⟩
def lmin_s15_596 : LagrangeMinCert := ⟨(1900000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 4748910440⟩
def lmin_s15_597 : LagrangeMinCert := ⟨(2000000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 5000489799⟩
def lmin_s15_598 : LagrangeMinCert := ⟨(2100000000 : ℚ), (689 : ℚ) / 10000, (69 : ℚ) / 1000, 4, (1 : ℚ) / 5252443533⟩
def lmin_s15_599 : LagrangeMinCert := ⟨(2200000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 5504243356⟩
def lmin_s15_600 : LagrangeMinCert := ⟨(2300000000 : ℚ), (341 : ℚ) / 5000, (683 : ℚ) / 10000, 4, (1 : ℚ) / 5755911234⟩
def lmin_s15_601 : LagrangeMinCert := ⟨(2400000000 : ℚ), (339 : ℚ) / 5000, (679 : ℚ) / 10000, 4, (1 : ℚ) / 6007865731⟩
def lmin_s15_602 : LagrangeMinCert := ⟨(2500000000 : ℚ), (337 : ℚ) / 5000, (27 : ℚ) / 400, 4, (1 : ℚ) / 6260085807⟩
def lmin_s15_603 : LagrangeMinCert := ⟨(2600000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 6511955379⟩
def lmin_s15_604 : LagrangeMinCert := ⟨(2700000000 : ℚ), (167 : ℚ) / 2500, (669 : ℚ) / 10000, 4, (1 : ℚ) / 6763987960⟩
def lmin_s15_605 : LagrangeMinCert := ⟨(2800000000 : ℚ), (133 : ℚ) / 2000, (333 : ℚ) / 5000, 4, (1 : ℚ) / 7016116983⟩
def lmin_s15_606 : LagrangeMinCert := ⟨(2900000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 7268320930⟩
def lmin_s15_607 : LagrangeMinCert := ⟨(3000000000 : ℚ), (659 : ℚ) / 10000, (33 : ℚ) / 500, 4, (1 : ℚ) / 7520622189⟩
def lmin_s15_608 : LagrangeMinCert := ⟨(3100000000 : ℚ), (41 : ℚ) / 625, (657 : ℚ) / 10000, 4, (1 : ℚ) / 7773085698⟩
def lmin_s15_609 : LagrangeMinCert := ⟨(3200000000 : ℚ), (327 : ℚ) / 5000, (131 : ℚ) / 2000, 4, (1 : ℚ) / 8025117572⟩
def lmin_s15_610 : LagrangeMinCert := ⟨(3300000000 : ℚ), (651 : ℚ) / 10000, (163 : ℚ) / 2500, 4, (1 : ℚ) / 8277662617⟩
def lmin_s15_611 : LagrangeMinCert := ⟨(3400000000 : ℚ), (649 : ℚ) / 10000, (13 : ℚ) / 200, 4, (1 : ℚ) / 8529875516⟩
def lmin_s15_612 : LagrangeMinCert := ⟨(3500000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 8782666564⟩
def lmin_s15_613 : LagrangeMinCert := ⟨(3600000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 9034910363⟩
def lmin_s15_614 : LagrangeMinCert := ⟨(3700000000 : ℚ), (321 : ℚ) / 5000, (643 : ℚ) / 10000, 4, (1 : ℚ) / 9287313615⟩
def lmin_s15_615 : LagrangeMinCert := ⟨(3800000000 : ℚ), (8 : ℚ) / 125, (641 : ℚ) / 10000, 4, (1 : ℚ) / 9539819784⟩
def lmin_s15_616 : LagrangeMinCert := ⟨(3900000000 : ℚ), (319 : ℚ) / 5000, (639 : ℚ) / 10000, 4, (1 : ℚ) / 9792388075⟩
def lmin_s15_617 : LagrangeMinCert := ⟨(4000000000 : ℚ), (159 : ℚ) / 2500, (637 : ℚ) / 10000, 4, (1 : ℚ) / 10044993250⟩
def lmin_s15_618 : LagrangeMinCert := ⟨(4100000000 : ℚ), (317 : ℚ) / 5000, (127 : ℚ) / 2000, 4, (1 : ℚ) / 10297625393⟩
def lmin_s15_619 : LagrangeMinCert := ⟨(4200000000 : ℚ), (79 : ℚ) / 1250, (633 : ℚ) / 10000, 4, (1 : ℚ) / 10550289630⟩
def lmin_s15_620 : LagrangeMinCert := ⟨(4300000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 10803005814⟩
def lmin_s15_621 : LagrangeMinCert := ⟨(4400000000 : ℚ), (157 : ℚ) / 2500, (629 : ℚ) / 10000, 4, (1 : ℚ) / 11055808183⟩
def lmin_s15_622 : LagrangeMinCert := ⟨(4500000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 11308744993⟩
def lmin_s15_623 : LagrangeMinCert := ⟨(4600000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 11561878133⟩
def lmin_s15_624 : LagrangeMinCert := ⟨(4700000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 11814044246⟩
def lmin_s15_625 : LagrangeMinCert := ⟨(4800000000 : ℚ), (621 : ℚ) / 10000, (311 : ℚ) / 5000, 4, (1 : ℚ) / 12067090038⟩
def lmin_s15_626 : LagrangeMinCert := ⟨(4900000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 12320484276⟩
def lmin_s15_627 : LagrangeMinCert := ⟨(5000000000 : ℚ), (309 : ℚ) / 5000, (619 : ℚ) / 10000, 4, (1 : ℚ) / 12572670195⟩
def lmin_s15_628 : LagrangeMinCert := ⟨(5100000000 : ℚ), (77 : ℚ) / 1250, (617 : ℚ) / 10000, 4, (1 : ℚ) / 12826090678⟩
def lmin_s15_629 : LagrangeMinCert := ⟨(5200000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 13078463504⟩
def lmin_s15_630 : LagrangeMinCert := ⟨(5300000000 : ℚ), (613 : ℚ) / 10000, (307 : ℚ) / 5000, 4, (1 : ℚ) / 13332013945⟩
def lmin_s15_631 : LagrangeMinCert := ⟨(5400000000 : ℚ), (153 : ℚ) / 2500, (613 : ℚ) / 10000, 4, (1 : ℚ) / 13584428813⟩
def lmin_s15_632 : LagrangeMinCert := ⟨(5500000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 13837294462⟩
def lmin_s15_633 : LagrangeMinCert := ⟨(5600000000 : ℚ), (609 : ℚ) / 10000, (61 : ℚ) / 1000, 4, (1 : ℚ) / 14090635738⟩
def lmin_s15_634 : LagrangeMinCert := ⟨(5700000000 : ℚ), (38 : ℚ) / 625, (609 : ℚ) / 10000, 4, (1 : ℚ) / 14343359210⟩
def lmin_s15_635 : LagrangeMinCert := ⟨(5900000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 14849806378⟩
def lmin_s15_636 : LagrangeMinCert := ⟨(6000000000 : ℚ), (151 : ℚ) / 2500, (121 : ℚ) / 2000, 4, (1 : ℚ) / 15102608095⟩
def lmin_s15_637 : LagrangeMinCert := ⟨(6100000000 : ℚ), (603 : ℚ) / 10000, (151 : ℚ) / 2500, 4, (1 : ℚ) / 15355626763⟩
def lmin_s15_638 : LagrangeMinCert := ⟨(6200000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 15609546809⟩
def lmin_s15_639 : LagrangeMinCert := ⟨(6300000000 : ℚ), (3 : ℚ) / 50, (601 : ℚ) / 10000, 4, (1 : ℚ) / 15862316001⟩
def lmin_s15_640 : LagrangeMinCert := ⟨(6400000000 : ℚ), (599 : ℚ) / 10000, (3 : ℚ) / 50, 4, (1 : ℚ) / 16115236209⟩
def lmin_s15_641 : LagrangeMinCert := ⟨(6500000000 : ℚ), (299 : ℚ) / 5000, (599 : ℚ) / 10000, 4, (1 : ℚ) / 16368280061⟩
def lmin_s15_642 : LagrangeMinCert := ⟨(6600000000 : ℚ), (597 : ℚ) / 10000, (299 : ℚ) / 5000, 4, (1 : ℚ) / 16621422729⟩
def lmin_s15_643 : LagrangeMinCert := ⟨(6700000000 : ℚ), (149 : ℚ) / 2500, (597 : ℚ) / 10000, 4, (1 : ℚ) / 16874641929⟩
def lmin_s15_644 : LagrangeMinCert := ⟨(6800000000 : ℚ), (297 : ℚ) / 5000, (119 : ℚ) / 2000, 4, (1 : ℚ) / 17128836463⟩
def lmin_s15_645 : LagrangeMinCert := ⟨(6900000000 : ℚ), (593 : ℚ) / 10000, (297 : ℚ) / 5000, 4, (1 : ℚ) / 17381878420⟩
def lmin_s15_646 : LagrangeMinCert := ⟨(7000000000 : ℚ), (37 : ℚ) / 625, (593 : ℚ) / 10000, 4, (1 : ℚ) / 17634990748⟩
def lmin_s15_647 : LagrangeMinCert := ⟨(7100000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 17888162599⟩
def lmin_s15_648 : LagrangeMinCert := ⟨(7200000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 18141385575⟩
def lmin_s15_649 : LagrangeMinCert := ⟨(7300000000 : ℚ), (589 : ℚ) / 10000, (59 : ℚ) / 1000, 4, (1 : ℚ) / 18394653703⟩
def lmin_s15_650 : LagrangeMinCert := ⟨(7400000000 : ℚ), (147 : ℚ) / 2500, (589 : ℚ) / 10000, 4, (1 : ℚ) / 18647963420⟩
def lmin_s15_651 : LagrangeMinCert := ⟨(7500000000 : ℚ), (587 : ℚ) / 10000, (147 : ℚ) / 2500, 4, (1 : ℚ) / 18901313547⟩
def lmin_s15_652 : LagrangeMinCert := ⟨(7600000000 : ℚ), (293 : ℚ) / 5000, (587 : ℚ) / 10000, 4, (1 : ℚ) / 19154705268⟩
def lmin_s15_653 : LagrangeMinCert := ⟨(7800000000 : ℚ), (73 : ℚ) / 1250, (117 : ℚ) / 2000, 4, (1 : ℚ) / 19661629861⟩
def lmin_s15_654 : LagrangeMinCert := ⟨(7900000000 : ℚ), (583 : ℚ) / 10000, (73 : ℚ) / 1250, 4, (1 : ℚ) / 19915176660⟩
def lmin_s15_655 : LagrangeMinCert := ⟨(8000000000 : ℚ), (291 : ℚ) / 5000, (583 : ℚ) / 10000, 4, (1 : ℚ) / 20168792845⟩
def lmin_s15_656 : LagrangeMinCert := ⟨(8100000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 20422490985⟩
def lmin_s15_657 : LagrangeMinCert := ⟨(8200000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 20674608487⟩
def lmin_s15_658 : LagrangeMinCert := ⟨(8300000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 20928045852⟩
def lmin_s15_659 : LagrangeMinCert := ⟨(8400000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 21181555120⟩
def lmin_s15_660 : LagrangeMinCert := ⟨(8700000000 : ℚ), (36 : ℚ) / 625, (577 : ℚ) / 10000, 4, (1 : ℚ) / 21942727635⟩
def lmin_s15_661 : LagrangeMinCert := ⟨(8800000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 22196748086⟩
def lmin_s15_662 : LagrangeMinCert := ⟨(8900000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 22448952304⟩
def lmin_s15_663 : LagrangeMinCert := ⟨(9000000000 : ℚ), (287 : ℚ) / 5000, (23 : ℚ) / 400, 4, (1 : ℚ) / 22702531992⟩
def lmin_s15_664 : LagrangeMinCert := ⟨(9100000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 22956301940⟩
def lmin_s15_665 : LagrangeMinCert := ⟨(9400000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 23716695078⟩
def lmin_s15_666 : LagrangeMinCert := ⟨(9700000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 24478879428⟩
def lmin_s15_667 : LagrangeMinCert := ⟨(9800000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 24731087041⟩
def lmin_s15_668 : LagrangeMinCert := ⟨(9900000000 : ℚ), (567 : ℚ) / 10000, (71 : ℚ) / 1250, 4, (1 : ℚ) / 24984939507⟩
def lmin_s15_669 : LagrangeMinCert := ⟨(10000000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 25239204787⟩
def lmin_s15_670 : LagrangeMinCert := ⟨(11000000000 : ℚ), (559 : ℚ) / 10000, (7 : ℚ) / 125, 4, (1 : ℚ) / 27777128150⟩
def lmin_s15_671 : LagrangeMinCert := ⟨(12000000000 : ℚ), (553 : ℚ) / 10000, (277 : ℚ) / 5000, 4, (1 : ℚ) / 30314615115⟩
def lmin_s15_672 : LagrangeMinCert := ⟨(13000000000 : ℚ), (137 : ℚ) / 2500, (549 : ℚ) / 10000, 4, (1 : ℚ) / 32851631410⟩
def lmin_s15_673 : LagrangeMinCert := ⟨(14000000000 : ℚ), (543 : ℚ) / 10000, (34 : ℚ) / 625, 4, (1 : ℚ) / 35390835618⟩
def lmin_s15_674 : LagrangeMinCert := ⟨(15000000000 : ℚ), (269 : ℚ) / 5000, (539 : ℚ) / 10000, 4, (1 : ℚ) / 37931352379⟩
def lmin_s15_675 : LagrangeMinCert := ⟨(16000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 40471298618⟩
def lmin_s15_676 : LagrangeMinCert := ⟨(17000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 43012403291⟩
def lmin_s15_677 : LagrangeMinCert := ⟨(18000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 45554146525⟩
def lmin_s15_678 : LagrangeMinCert := ⟨(19000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 48098054384⟩
def lmin_s15_679 : LagrangeMinCert := ⟨(20000000000 : ℚ), (519 : ℚ) / 10000, (13 : ℚ) / 250, 4, (1 : ℚ) / 50638952997⟩
def lmin_s15_680 : LagrangeMinCert := ⟨(21000000000 : ℚ), (129 : ℚ) / 2500, (517 : ℚ) / 10000, 4, (1 : ℚ) / 53181618181⟩
def lmin_s15_681 : LagrangeMinCert := ⟨(22000000000 : ℚ), (513 : ℚ) / 10000, (257 : ℚ) / 5000, 4, (1 : ℚ) / 55724963402⟩
def lmin_s15_682 : LagrangeMinCert := ⟨(23000000000 : ℚ), (51 : ℚ) / 1000, (511 : ℚ) / 10000, 4, (1 : ℚ) / 58268886328⟩
def lmin_s15_683 : LagrangeMinCert := ⟨(24000000000 : ℚ), (507 : ℚ) / 10000, (127 : ℚ) / 2500, 4, (1 : ℚ) / 60814233701⟩
def lmin_s15_684 : LagrangeMinCert := ⟨(25000000000 : ℚ), (63 : ℚ) / 1250, (101 : ℚ) / 2000, 4, (1 : ℚ) / 63362759535⟩
def lmin_s15_685 : LagrangeMinCert := ⟨(26000000000 : ℚ), (251 : ℚ) / 5000, (503 : ℚ) / 10000, 4, (1 : ℚ) / 65902930159⟩
def lmin_s15_686 : LagrangeMinCert := ⟨(27000000000 : ℚ), (1 : ℚ) / 20, (501 : ℚ) / 10000, 4, (1 : ℚ) / 68446885944⟩
def lmin_s15_687 : LagrangeMinCert := ⟨(29000000000 : ℚ), (99 : ℚ) / 2000, (31 : ℚ) / 625, 4, (1 : ℚ) / 73540127785⟩
def lmin_s15_688 : LagrangeMinCert := ⟨(30000000000 : ℚ), (493 : ℚ) / 10000, (247 : ℚ) / 5000, 4, (1 : ℚ) / 76085090758⟩
def lmin_s15_689 : LagrangeMinCert := ⟨(32000000000 : ℚ), (489 : ℚ) / 10000, (49 : ℚ) / 1000, 4, (1 : ℚ) / 81177678234⟩
def lmin_s15_690 : LagrangeMinCert := ⟨(33000000000 : ℚ), (487 : ℚ) / 10000, (61 : ℚ) / 1250, 4, (1 : ℚ) / 83725381244⟩
def lmin_s15_691 : LagrangeMinCert := ⟨(34000000000 : ℚ), (97 : ℚ) / 2000, (243 : ℚ) / 5000, 4, (1 : ℚ) / 86274609299⟩
def lmin_s15_692 : LagrangeMinCert := ⟨(35000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 88816320468⟩
def lmin_s15_693 : LagrangeMinCert := ⟨(36000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 91363888120⟩
def lmin_s15_694 : LagrangeMinCert := ⟨(38000000000 : ℚ), (479 : ℚ) / 10000, (6 : ℚ) / 125, 4, (1 : ℚ) / 96458375507⟩
def lmin_s15_695 : LagrangeMinCert := ⟨(39000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 99007887799⟩
def lmin_s15_696 : LagrangeMinCert := ⟨(41000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 104104047201⟩
def lmin_s15_697 : LagrangeMinCert := ⟨(43000000000 : ℚ), (471 : ℚ) / 10000, (59 : ℚ) / 1250, 4, (1 : ℚ) / 109203146628⟩
def lmin_s15_698 : LagrangeMinCert := ⟨(45000000000 : ℚ), (117 : ℚ) / 2500, (469 : ℚ) / 10000, 4, (1 : ℚ) / 114307721639⟩
def lmin_s15_699 : LagrangeMinCert := ⟨(48000000000 : ℚ), (93 : ℚ) / 2000, (233 : ℚ) / 5000, 4, (1 : ℚ) / 121942907324⟩
def lmin_s15_700 : LagrangeMinCert := ⟨(49000000000 : ℚ), (463 : ℚ) / 10000, (29 : ℚ) / 625, 4, (1 : ℚ) / 124505354677⟩
def lmin_s15_701 : LagrangeMinCert := ⟨(50000000000 : ℚ), (231 : ℚ) / 5000, (463 : ℚ) / 10000, 4, (1 : ℚ) / 127050001000⟩
def lmin_s15_702 : LagrangeMinCert := ⟨(55000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 139790722606⟩
def lmin_s15_703 : LagrangeMinCert := ⟨(59000000000 : ℚ), (453 : ℚ) / 10000, (227 : ℚ) / 5000, 4, (1 : ℚ) / 149991593723⟩
def lmin_s15_704 : LagrangeMinCert := ⟨(60000000000 : ℚ), (113 : ℚ) / 2500, (453 : ℚ) / 10000, 4, (1 : ℚ) / 152542423756⟩
def lmin_s15_705 : LagrangeMinCert := ⟨(61000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 155093654563⟩
def lmin_s15_706 : LagrangeMinCert := ⟨(63000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 160198029317⟩
def lmin_s15_707 : LagrangeMinCert := ⟨(64000000000 : ℚ), (28 : ℚ) / 625, (449 : ℚ) / 10000, 4, (1 : ℚ) / 162751649427⟩
def lmin_s15_708 : LagrangeMinCert := ⟨(69000000000 : ℚ), (111 : ℚ) / 2500, (89 : ℚ) / 2000, 4, (1 : ℚ) / 175502780908⟩
def lmin_s15_709 : LagrangeMinCert := ⟨(70000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 178058710787⟩
def lmin_s15_710 : LagrangeMinCert := ⟨(71000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 180617651726⟩
def lmin_s15_711 : LagrangeMinCert := ⟨(72000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 183154722631⟩
def lmin_s15_712 : LagrangeMinCert := ⟨(73000000000 : ℚ), (441 : ℚ) / 10000, (221 : ℚ) / 5000, 4, (1 : ℚ) / 185706992867⟩
def lmin_s15_713 : LagrangeMinCert := ⟨(74000000000 : ℚ), (11 : ℚ) / 250, (441 : ℚ) / 10000, 4, (1 : ℚ) / 188263013869⟩
def lmin_s15_714 : LagrangeMinCert := ⟨(76000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 193361575036⟩
def lmin_s15_715 : LagrangeMinCert := ⟨(81000000000 : ℚ), (87 : ℚ) / 2000, (109 : ℚ) / 2500, 4, (1 : ℚ) / 206127976927⟩
def lmin_s15_716 : LagrangeMinCert := ⟨(83000000000 : ℚ), (217 : ℚ) / 5000, (87 : ℚ) / 2000, 4, (1 : ℚ) / 211226424557⟩
def lmin_s15_717 : LagrangeMinCert := ⟨(85000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 216354180599⟩
def lmin_s15_718 : LagrangeMinCert := ⟨(87000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 221446622128⟩
def lmin_s15_719 : LagrangeMinCert := ⟨(88000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 223988691097⟩
def lmin_s15_720 : LagrangeMinCert := ⟨(90000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 229112950436⟩
def lmin_s15_721 : LagrangeMinCert := ⟨(91000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 231646922376⟩
def lmin_s15_722 : LagrangeMinCert := ⟨(93000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 236752356417⟩
def lmin_s15_723 : LagrangeMinCert := ⟨(94000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 239310326757⟩
def lmin_s15_724 : LagrangeMinCert := ⟨(99000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 252085238404⟩
def lmin_s15_725 : LagrangeMinCert := ⟨(100000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 254623655002⟩
def lmin_s15_726 : LagrangeMinCert := ⟨(110000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 280158087159⟩
def lmin_s15_727 : LagrangeMinCert := ⟨(120000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 305707203626⟩
def lmin_s15_728 : LagrangeMinCert := ⟨(130000000000 : ℚ), (41 : ℚ) / 1000, (411 : ℚ) / 10000, 4, (1 : ℚ) / 331243793960⟩
def lmin_s15_729 : LagrangeMinCert := ⟨(140000000000 : ℚ), (203 : ℚ) / 5000, (407 : ℚ) / 10000, 4, (1 : ℚ) / 356799708315⟩
def lmin_s15_730 : LagrangeMinCert := ⟨(150000000000 : ℚ), (403 : ℚ) / 10000, (101 : ℚ) / 2500, 4, (1 : ℚ) / 382332345033⟩
def lmin_s15_731 : LagrangeMinCert := ⟨(160000000000 : ℚ), (399 : ℚ) / 10000, (1 : ℚ) / 25, 4, (1 : ℚ) / 407923658904⟩
def lmin_s15_732 : LagrangeMinCert := ⟨(170000000000 : ℚ), (99 : ℚ) / 2500, (397 : ℚ) / 10000, 4, (1 : ℚ) / 433475607170⟩
def lmin_s15_733 : LagrangeMinCert := ⟨(180000000000 : ℚ), (393 : ℚ) / 10000, (197 : ℚ) / 5000, 4, (1 : ℚ) / 459056133751⟩
def lmin_s15_734 : LagrangeMinCert := ⟨(190000000000 : ℚ), (391 : ℚ) / 10000, (49 : ℚ) / 1250, 4, (1 : ℚ) / 484550505968⟩
def lmin_s15_735 : LagrangeMinCert := ⟨(200000000000 : ℚ), (97 : ℚ) / 2500, (389 : ℚ) / 10000, 4, (1 : ℚ) / 510151939248⟩
def lmin_s15_736 : LagrangeMinCert := ⟨(210000000000 : ℚ), (193 : ℚ) / 5000, (387 : ℚ) / 10000, 4, (1 : ℚ) / 535675167952⟩
def lmin_s15_737 : LagrangeMinCert := ⟨(230000000000 : ℚ), (191 : ℚ) / 5000, (383 : ℚ) / 10000, 4, (1 : ℚ) / 586792572747⟩
def lmin_s15_738 : LagrangeMinCert := ⟨(250000000000 : ℚ), (189 : ℚ) / 5000, (379 : ℚ) / 10000, 4, (1 : ℚ) / 637921654037⟩
def lmin_s15_739 : LagrangeMinCert := ⟨(260000000000 : ℚ), (47 : ℚ) / 1250, (377 : ℚ) / 10000, 4, (1 : ℚ) / 663487048355⟩
def lmin_s15_740 : LagrangeMinCert := ⟨(280000000000 : ℚ), (93 : ℚ) / 2500, (373 : ℚ) / 10000, 4, (1 : ℚ) / 714673508787⟩
def lmin_s15_741 : LagrangeMinCert := ⟨(300000000000 : ℚ), (369 : ℚ) / 10000, (37 : ℚ) / 1000, 4, (1 : ℚ) / 765782429287⟩
def lmin_s15_742 : LagrangeMinCert := ⟨(310000000000 : ℚ), (367 : ℚ) / 10000, (23 : ℚ) / 625, 4, (1 : ℚ) / 791457982797⟩
def lmin_s15_743 : LagrangeMinCert := ⟨(330000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 842476016838⟩
def lmin_s15_744 : LagrangeMinCert := ⟨(360000000000 : ℚ), (361 : ℚ) / 10000, (181 : ℚ) / 5000, 4, (1 : ℚ) / 919195201814⟩
def lmin_s15_745 : LagrangeMinCert := ⟨(370000000000 : ℚ), (359 : ℚ) / 10000, (9 : ℚ) / 250, 4, (1 : ℚ) / 944894970024⟩
def lmin_s15_746 : LagrangeMinCert := ⟨(390000000000 : ℚ), (357 : ℚ) / 10000, (179 : ℚ) / 5000, 4, (1 : ℚ) / 995952423414⟩
def lmin_s15_747 : LagrangeMinCert := ⟨(410000000000 : ℚ), (71 : ℚ) / 2000, (89 : ℚ) / 2500, 4, (1 : ℚ) / 1047075340165⟩
def lmin_s15_748 : LagrangeMinCert := ⟨(430000000000 : ℚ), (353 : ℚ) / 10000, (177 : ℚ) / 5000, 4, (1 : ℚ) / 1098224330624⟩
def lmin_s15_749 : LagrangeMinCert := ⟨(450000000000 : ℚ), (351 : ℚ) / 10000, (22 : ℚ) / 625, 4, (1 : ℚ) / 1149378899276⟩
def lmin_s15_750 : LagrangeMinCert := ⟨(460000000000 : ℚ), (7 : ℚ) / 200, (351 : ℚ) / 10000, 4, (1 : ℚ) / 1174956922050⟩
def lmin_s15_751 : LagrangeMinCert := ⟨(470000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 1200536962903⟩
def lmin_s15_752 : LagrangeMinCert := ⟨(490000000000 : ℚ), (347 : ℚ) / 10000, (87 : ℚ) / 2500, 4, (1 : ℚ) / 1251714199938⟩
def lmin_s15_753 : LagrangeMinCert := ⟨(500000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 1277319576968⟩
def lmin_s15_754 : LagrangeMinCert := ⟨(530000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 1354273024051⟩
def lmin_s15_755 : LagrangeMinCert := ⟨(550000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 1405193021651⟩
def lmin_s15_756 : LagrangeMinCert := ⟨(570000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 1456537163760⟩
def lmin_s15_757 : LagrangeMinCert := ⟨(580000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 1481907951402⟩
def lmin_s15_758 : LagrangeMinCert := ⟨(620000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 1584239736135⟩
def lmin_s15_759 : LagrangeMinCert := ⟨(640000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 1635689024651⟩
def lmin_s15_760 : LagrangeMinCert := ⟨(650000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 1660983886190⟩
def lmin_s15_761 : LagrangeMinCert := ⟨(660000000000 : ℚ), (167 : ℚ) / 5000, (67 : ℚ) / 2000, 4, (1 : ℚ) / 1686678037327⟩
def lmin_s15_762 : LagrangeMinCert := ⟨(670000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1712509651441⟩
def lmin_s15_763 : LagrangeMinCert := ⟨(680000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1737749623154⟩
def lmin_s15_764 : LagrangeMinCert := ⟨(690000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 1763508973353⟩
def lmin_s15_765 : LagrangeMinCert := ⟨(720000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 1840447455593⟩
def lmin_s15_766 : LagrangeMinCert := ⟨(740000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1891503985171⟩
def lmin_s15_767 : LagrangeMinCert := ⟨(750000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1916805804763⟩
def lmin_s15_768 : LagrangeMinCert := ⟨(760000000000 : ℚ), (41 : ℚ) / 1250, (329 : ℚ) / 10000, 4, (1 : ℚ) / 1942597561560⟩
def lmin_s15_769 : LagrangeMinCert := ⟨(780000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 1993719043837⟩
def lmin_s15_770 : LagrangeMinCert := ⟨(790000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 2019115288503⟩
def lmin_s15_771 : LagrangeMinCert := ⟨(800000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 2044862227092⟩
def lmin_s15_772 : LagrangeMinCert := ⟨(810000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 2070278032334⟩
def lmin_s15_773 : LagrangeMinCert := ⟨(820000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 2096023804361⟩
def lmin_s15_774 : LagrangeMinCert := ⟨(830000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 2121441675154⟩
def lmin_s15_775 : LagrangeMinCert := ⟨(840000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 2147203320201⟩
def lmin_s15_776 : LagrangeMinCert := ⟨(860000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 2198403117164⟩
def lmin_s15_777 : LagrangeMinCert := ⟨(870000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 2223775555483⟩
def lmin_s15_778 : LagrangeMinCert := ⟨(910000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 2326152444259⟩
def lmin_s15_779 : LagrangeMinCert := ⟨(920000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2352188310746⟩
def lmin_s15_780 : LagrangeMinCert := ⟨(930000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2377379890097⟩
def lmin_s15_781 : LagrangeMinCert := ⟨(950000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 2428650691600⟩
def lmin_s15_782 : LagrangeMinCert := ⟨(960000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 2454017020149⟩
def lmin_s15_783 : LagrangeMinCert := ⟨(970000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2479980957088⟩
def lmin_s15_784 : LagrangeMinCert := ⟨(980000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2505240151730⟩
def lmin_s15_785 : LagrangeMinCert := ⟨(1000000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 2556529776710⟩
def lmin_s15_786 : LagrangeMinCert := ⟨(1100000000000 : ℚ), (313 : ℚ) / 10000, (157 : ℚ) / 5000, 4, (1 : ℚ) / 2812611921649⟩
def lmin_s15_787 : LagrangeMinCert := ⟨(1200000000000 : ℚ), (31 : ℚ) / 1000, (311 : ℚ) / 10000, 4, (1 : ℚ) / 3068046887602⟩
def lmin_s15_788 : LagrangeMinCert := ⟨(1300000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 3323797260735⟩
def lmin_s15_789 : LagrangeMinCert := ⟨(1400000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 3579702365804⟩
def lmin_s15_790 : LagrangeMinCert := ⟨(1500000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 3836049565714⟩
def lmin_s15_791 : LagrangeMinCert := ⟨(1600000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 4091233693415⟩
def lmin_s15_792 : LagrangeMinCert := ⟨(1800000000000 : ℚ), (59 : ℚ) / 2000, (37 : ℚ) / 1250, 4, (1 : ℚ) / 4602640912277⟩
def lmin_s15_793 : LagrangeMinCert := ⟨(1900000000000 : ℚ), (293 : ℚ) / 10000, (147 : ℚ) / 5000, 4, (1 : ℚ) / 4858388788192⟩
def lmin_s15_794 : LagrangeMinCert := ⟨(2000000000000 : ℚ), (291 : ℚ) / 10000, (73 : ℚ) / 2500, 4, (1 : ℚ) / 5114116071507⟩
def lmin_s15_795 : LagrangeMinCert := ⟨(2100000000000 : ℚ), (289 : ℚ) / 10000, (29 : ℚ) / 1000, 4, (1 : ℚ) / 5369975834848⟩
def lmin_s15_796 : LagrangeMinCert := ⟨(2200000000000 : ℚ), (287 : ℚ) / 10000, (18 : ℚ) / 625, 4, (1 : ℚ) / 5626264009915⟩
def lmin_s15_797 : LagrangeMinCert := ⟨(2300000000000 : ℚ), (143 : ℚ) / 5000, (287 : ℚ) / 10000, 4, (1 : ℚ) / 5881274944237⟩
def lmin_s15_798 : LagrangeMinCert := ⟨(2400000000000 : ℚ), (71 : ℚ) / 2500, (57 : ℚ) / 2000, 4, (1 : ℚ) / 6137451840847⟩
def lmin_s15_799 : LagrangeMinCert := ⟨(2500000000000 : ℚ), (283 : ℚ) / 10000, (71 : ℚ) / 2500, 4, (1 : ℚ) / 6392663894915⟩
def lmin_s15_800 : LagrangeMinCert := ⟨(2600000000000 : ℚ), (281 : ℚ) / 10000, (141 : ℚ) / 5000, 4, (1 : ℚ) / 6649307233445⟩
def lmin_s15_801 : LagrangeMinCert := ⟨(2700000000000 : ℚ), (7 : ℚ) / 250, (281 : ℚ) / 10000, 4, (1 : ℚ) / 6904221210827⟩
def lmin_s15_802 : LagrangeMinCert := ⟨(3000000000000 : ℚ), (69 : ℚ) / 2500, (277 : ℚ) / 10000, 4, (1 : ℚ) / 7672072554917⟩
def lmin_s15_803 : LagrangeMinCert := ⟨(3100000000000 : ℚ), (11 : ℚ) / 400, (69 : ℚ) / 2500, 4, (1 : ℚ) / 7927283855254⟩
def lmin_s15_804 : LagrangeMinCert := ⟨(3200000000000 : ℚ), (137 : ℚ) / 5000, (11 : ℚ) / 400, 4, (1 : ℚ) / 8182669094254⟩
def lmin_s15_805 : LagrangeMinCert := ⟨(3300000000000 : ℚ), (273 : ℚ) / 10000, (137 : ℚ) / 5000, 4, (1 : ℚ) / 8438165548431⟩
def lmin_s15_806 : LagrangeMinCert := ⟨(3400000000000 : ℚ), (17 : ℚ) / 625, (273 : ℚ) / 10000, 4, (1 : ℚ) / 8693735694266⟩
def lmin_s15_807 : LagrangeMinCert := ⟨(3500000000000 : ℚ), (271 : ℚ) / 10000, (17 : ℚ) / 625, 4, (1 : ℚ) / 8949366774640⟩
def lmin_s15_808 : LagrangeMinCert := ⟨(3600000000000 : ℚ), (27 : ℚ) / 1000, (271 : ℚ) / 10000, 4, (1 : ℚ) / 9205070269275⟩
def lmin_s15_809 : LagrangeMinCert := ⟨(3700000000000 : ℚ), (269 : ℚ) / 10000, (27 : ℚ) / 1000, 4, (1 : ℚ) / 9460881287500⟩
def lmin_s15_810 : LagrangeMinCert := ⟨(3800000000000 : ℚ), (67 : ℚ) / 2500, (269 : ℚ) / 10000, 4, (1 : ℚ) / 9716857900748⟩
def lmin_s15_811 : LagrangeMinCert := ⟨(3900000000000 : ℚ), (267 : ℚ) / 10000, (67 : ℚ) / 2500, 4, (1 : ℚ) / 9973080431071⟩
def lmin_s15_812 : LagrangeMinCert := ⟨(4000000000000 : ℚ), (133 : ℚ) / 5000, (267 : ℚ) / 10000, 4, (1 : ℚ) / 10229650710814⟩
def lmin_s15_813 : LagrangeMinCert := ⟨(4300000000000 : ℚ), (33 : ℚ) / 1250, (53 : ℚ) / 2000, 4, (1 : ℚ) / 10994175196669⟩
def lmin_s15_814 : LagrangeMinCert := ⟨(4400000000000 : ℚ), (263 : ℚ) / 10000, (33 : ℚ) / 1250, 4, (1 : ℚ) / 11250901428386⟩
def lmin_s15_815 : LagrangeMinCert := ⟨(4600000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 11760133537055⟩
def lmin_s15_816 : LagrangeMinCert := ⟨(4700000000000 : ℚ), (261 : ℚ) / 10000, (131 : ℚ) / 5000, 4, (1 : ℚ) / 12016566120176⟩
def lmin_s15_817 : LagrangeMinCert := ⟨(5200000000000 : ℚ), (129 : ℚ) / 5000, (259 : ℚ) / 10000, 4, (1 : ℚ) / 13292983294565⟩
def lmin_s15_818 : LagrangeMinCert := ⟨(5300000000000 : ℚ), (257 : ℚ) / 10000, (129 : ℚ) / 5000, 4, (1 : ℚ) / 13550063897452⟩
def lmin_s15_819 : LagrangeMinCert := ⟨(5800000000000 : ℚ), (127 : ℚ) / 5000, (51 : ℚ) / 2000, 4, (1 : ℚ) / 14828234165537⟩
def lmin_s15_820 : LagrangeMinCert := ⟨(5900000000000 : ℚ), (127 : ℚ) / 5000, (51 : ℚ) / 2000, 4, (1 : ℚ) / 15080865216603⟩
def lmin_s15_821 : LagrangeMinCert := ⟨(6600000000000 : ℚ), (1 : ℚ) / 40, (251 : ℚ) / 10000, 4, (1 : ℚ) / 16870788788889⟩
def lmin_s15_822 : LagrangeMinCert := ⟨(6800000000000 : ℚ), (249 : ℚ) / 10000, (1 : ℚ) / 40, 4, (1 : ℚ) / 17382180478135⟩
def lmin_s15_823 : LagrangeMinCert := ⟨(7200000000000 : ℚ), (247 : ℚ) / 10000, (31 : ℚ) / 1250, 4, (1 : ℚ) / 18406539918424⟩
def lmin_s15_824 : LagrangeMinCert := ⟨(7300000000000 : ℚ), (247 : ℚ) / 10000, (31 : ℚ) / 1250, 4, (1 : ℚ) / 18657057825919⟩
def lmin_s15_825 : LagrangeMinCert := ⟨(8200000000000 : ℚ), (243 : ℚ) / 10000, (61 : ℚ) / 2500, 4, (1 : ℚ) / 20960153962731⟩
def lmin_s15_826 : LagrangeMinCert := ⟨(8400000000000 : ℚ), (243 : ℚ) / 10000, (61 : ℚ) / 2500, 4, (1 : ℚ) / 21463607901343⟩
def lmin_s15_827 : LagrangeMinCert := ⟨(15000000000000 : ℚ), (113 : ℚ) / 5000, (227 : ℚ) / 10000, 4, (1 : ℚ) / 38296915547658⟩
def lmin_s15_828 : LagrangeMinCert := ⟨(16000000000000 : ℚ), (14 : ℚ) / 625, (9 : ℚ) / 400, 4, (1 : ℚ) / 40846487404757⟩
def lmin_s15_829 : LagrangeMinCert := ⟨(17000000000000 : ℚ), (111 : ℚ) / 5000, (223 : ℚ) / 10000, 4, (1 : ℚ) / 43400425330247⟩
def lmin_s15_830 : LagrangeMinCert := ⟨(18000000000000 : ℚ), (221 : ℚ) / 10000, (111 : ℚ) / 5000, 4, (1 : ℚ) / 45942148118974⟩
def lmin_s15_831 : LagrangeMinCert := ⟨(19000000000000 : ℚ), (219 : ℚ) / 10000, (11 : ℚ) / 500, 4, (1 : ℚ) / 48494471047553⟩
def lmin_s15_832 : LagrangeMinCert := ⟨(20000000000000 : ℚ), (109 : ℚ) / 5000, (219 : ℚ) / 10000, 4, (1 : ℚ) / 51036476844181⟩
def lmin_s15_833 : LagrangeMinCert := ⟨(22000000000000 : ℚ), (43 : ℚ) / 2000, (27 : ℚ) / 1250, 4, (1 : ℚ) / 56135933405814⟩
def lmin_s15_834 : LagrangeMinCert := ⟨(24000000000000 : ℚ), (213 : ℚ) / 10000, (107 : ℚ) / 5000, 4, (1 : ℚ) / 61221772196844⟩
def lmin_s15_835 : LagrangeMinCert := ⟨(28000000000000 : ℚ), (209 : ℚ) / 10000, (21 : ℚ) / 1000, 4, (1 : ℚ) / 71401653499104⟩
def lmin_s15_836 : LagrangeMinCert := ⟨(32000000000000 : ℚ), (41 : ℚ) / 2000, (103 : ℚ) / 5000, 4, (1 : ℚ) / 81593247237090⟩
def lmin_s15_837 : LagrangeMinCert := ⟨(37000000000000 : ℚ), (201 : ℚ) / 10000, (101 : ℚ) / 5000, 4, (1 : ℚ) / 94338057669668⟩
def lmin_s15_838 : LagrangeMinCert := ⟨(40000000000000 : ℚ), (199 : ℚ) / 10000, (1 : ℚ) / 50, 4, (1 : ℚ) / 101973010389479⟩
def lmin_s15_839 : LagrangeMinCert := ⟨(43000000000000 : ℚ), (99 : ℚ) / 5000, (199 : ℚ) / 10000, 4, (1 : ℚ) / 109539544627614⟩
def lmin_s15_840 : LagrangeMinCert := ⟨(47000000000000 : ℚ), (39 : ℚ) / 2000, (49 : ℚ) / 2500, 4, (1 : ℚ) / 119770355955060⟩
def lmin_s15_841 : LagrangeMinCert := ⟨(52000000000000 : ℚ), (193 : ℚ) / 10000, (97 : ℚ) / 5000, 4, (1 : ℚ) / 132414084905805⟩
def lmin_s15_842 : LagrangeMinCert := ⟨(55000000000000 : ℚ), (12 : ℚ) / 625, (193 : ℚ) / 10000, 4, (1 : ℚ) / 140014913313822⟩
def lmin_s15_843 : LagrangeMinCert := ⟨(60000000000000 : ℚ), (19 : ℚ) / 1000, (191 : ℚ) / 10000, 4, (1 : ℚ) / 152705918553530⟩
def lmin_s15_844 : LagrangeMinCert := ⟨(70000000000000 : ℚ), (93 : ℚ) / 5000, (187 : ℚ) / 10000, 4, (1 : ℚ) / 178088479608009⟩
def lmin_s15_845 : LagrangeMinCert := ⟨(74000000000000 : ℚ), (37 : ℚ) / 2000, (93 : ℚ) / 5000, 4, (1 : ℚ) / 188217576856361⟩
def lmin_s15_846 : LagrangeMinCert := ⟨(80000000000000 : ℚ), (183 : ℚ) / 10000, (23 : ℚ) / 1250, 4, (1 : ℚ) / 203436410205737⟩
def lmin_s15_847 : LagrangeMinCert := ⟨(88000000000000 : ℚ), (181 : ℚ) / 10000, (91 : ℚ) / 5000, 4, (1 : ℚ) / 223702562838495⟩
def lmin_s15_848 : LagrangeMinCert := ⟨(91000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 231319146654804⟩
def lmin_s15_849 : LagrangeMinCert := ⟨(95000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 241456643321885⟩
def lmin_s15_850 : LagrangeMinCert := ⟨(98000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 249122399472538⟩
def lmin_s15_851 : LagrangeMinCert := ⟨(100000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 254104310614986⟩
def lmin_s15_852 : LagrangeMinCert := ⟨(110000000000000 : ℚ), (11 : ℚ) / 625, (177 : ℚ) / 10000, 4, (1 : ℚ) / 279417100457620⟩
def lmin_s15_853 : LagrangeMinCert := ⟨(120000000000000 : ℚ), (87 : ℚ) / 5000, (7 : ℚ) / 400, 4, (1 : ℚ) / 304729245639926⟩
def lmin_s15_854 : LagrangeMinCert := ⟨(140000000000000 : ℚ), (17 : ℚ) / 1000, (171 : ℚ) / 10000, 4, (1 : ℚ) / 355549810231286⟩
def lmin_s15_855 : LagrangeMinCert := ⟨(150000000000000 : ℚ), (169 : ℚ) / 10000, (17 : ℚ) / 1000, 4, (1 : ℚ) / 380634491663070⟩
def lmin_s15_856 : LagrangeMinCert := ⟨(170000000000000 : ℚ), (83 : ℚ) / 5000, (167 : ℚ) / 10000, 4, (1 : ℚ) / 431355945248078⟩
def lmin_s15_857 : LagrangeMinCert := ⟨(280000000000000 : ℚ), (39 : ℚ) / 2500, (157 : ℚ) / 10000, 4, (1 : ℚ) / 708916638592870⟩
def lmin_s15_858 : LagrangeMinCert := ⟨(450000000000000 : ℚ), (147 : ℚ) / 10000, (37 : ℚ) / 2500, 4, (1 : ℚ) / 1136791157710346⟩
def lmin_s15_859 : LagrangeMinCert := ⟨(690000000000000 : ℚ), (139 : ℚ) / 10000, (7 : ℚ) / 500, 4, (1 : ℚ) / 1740473631669450⟩
def lmin_s15_860 : LagrangeMinCert := ⟨(790000000000000 : ℚ), (137 : ℚ) / 10000, (69 : ℚ) / 5000, 4, (1 : ℚ) / 1989793921590610⟩
def lmout_s15_0 : LagrangeMoutCert := ⟨(0 : ℚ), (93 : ℚ) / 128, (47 : ℚ) / 64, 1, (921154535796745740059818879522231549952 : ℚ) / 349504844597601589662501408068427385346352581⟩
def lmout_s15_1 : LagrangeMoutCert := ⟨(2 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 2, (1 : ℚ) / 399474⟩
def lmout_s15_2 : LagrangeMoutCert := ⟨(5 : ℚ) / 2, (21 : ℚ) / 32, (85 : ℚ) / 128, 2, (1 : ℚ) / 403743⟩
def lmout_s15_3 : LagrangeMoutCert := ⟨(3 : ℚ), (83 : ℚ) / 128, (21 : ℚ) / 32, 2, (1 : ℚ) / 407720⟩
def lmout_s15_4 : LagrangeMoutCert := ⟨(13 : ℚ) / 4, (83 : ℚ) / 128, (21 : ℚ) / 32, 2, (1 : ℚ) / 409657⟩
def lmout_s15_5 : LagrangeMoutCert := ⟨(4 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 2, (1 : ℚ) / 415054⟩
def lmout_s15_6 : LagrangeMoutCert := ⟨(5 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 2, (1 : ℚ) / 421690⟩
def lmout_s15_7 : LagrangeMoutCert := ⟨(47 : ℚ) / 4, (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 456068⟩
def lmout_s15_8 : LagrangeMoutCert := ⟨(51 : ℚ) / 4, (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 460203⟩
def lmout_s15_9 : LagrangeMoutCert := ⟨(14 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 465270⟩
def lmout_s15_10 : LagrangeMoutCert := ⟨(59 : ℚ) / 4, (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 468127⟩
def lmout_s15_11 : LagrangeMoutCert := ⟨(61 : ℚ) / 4, (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 469982⟩
def lmout_s15_12 : LagrangeMoutCert := ⟨(35 : ℚ) / 2, (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 478149⟩
def lmout_s15_13 : LagrangeMoutCert := ⟨(77 : ℚ) / 4, (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 484150⟩
def lmout_s15_14 : LagrangeMoutCert := ⟨(24 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 2, (1 : ℚ) / 499062⟩
def lmout_s15_15 : LagrangeMoutCert := ⟨(30 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 515799⟩
def lmout_s15_16 : LagrangeMoutCert := ⟨(32 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 521162⟩
def lmout_s15_17 : LagrangeMoutCert := ⟨(37 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 533390⟩
def lmout_s15_18 : LagrangeMoutCert := ⟨(38 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 535766⟩
def lmout_s15_19 : LagrangeMoutCert := ⟨(44 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 549251⟩
def lmout_s15_20 : LagrangeMoutCert := ⟨(64 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 587866⟩
def lmout_s15_21 : LagrangeMoutCert := ⟨(71 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 600059⟩
def lmout_s15_22 : LagrangeMoutCert := ⟨(102 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 646465⟩
def lmout_s15_23 : LagrangeMoutCert := ⟨(106 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 651765⟩
def lmout_s15_24 : LagrangeMoutCert := ⟨(131 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 683399⟩
def lmout_s15_25 : LagrangeMoutCert := ⟨(134 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 687103⟩
def lmout_s15_26 : LagrangeMoutCert := ⟨(137 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 690733⟩
def lmout_s15_27 : LagrangeMoutCert := ⟨(147 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 701782⟩
def lmout_s15_28 : LagrangeMoutCert := ⟨(155 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 710749⟩
def lmout_s15_29 : LagrangeMoutCert := ⟨(159 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 715514⟩
def lmout_s15_30 : LagrangeMoutCert := ⟨(160 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 716513⟩
def lmout_s15_31 : LagrangeMoutCert := ⟨(162 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 718514⟩
def lmout_s15_32 : LagrangeMoutCert := ⟨(163 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 719517⟩
def lmout_s15_33 : LagrangeMoutCert := ⟨(167 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 723543⟩
def lmout_s15_34 : LagrangeMoutCert := ⟨(169 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 725564⟩
def lmout_s15_35 : LagrangeMoutCert := ⟨(170 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 726577⟩
def lmout_s15_36 : LagrangeMoutCert := ⟨(173 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 729623⟩
def lmout_s15_37 : LagrangeMoutCert := ⟨(179 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 735755⟩
def lmout_s15_38 : LagrangeMoutCert := ⟨(181 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 737810⟩
def lmout_s15_39 : LagrangeMoutCert := ⟨(187 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 744010⟩
def lmout_s15_40 : LagrangeMoutCert := ⟨(200 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 756286⟩
def lmout_s15_41 : LagrangeMoutCert := ⟨(210 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 765593⟩
def lmout_s15_42 : LagrangeMoutCert := ⟨(220 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 775014⟩
def lmout_s15_43 : LagrangeMoutCert := ⟨(230 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 783857⟩
def lmout_s15_44 : LagrangeMoutCert := ⟨(240 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 792288⟩
def lmout_s15_45 : LagrangeMoutCert := ⟨(250 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 800811⟩
def lmout_s15_46 : LagrangeMoutCert := ⟨(270 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 817620⟩
def lmout_s15_47 : LagrangeMoutCert := ⟨(280 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 825290⟩
def lmout_s15_48 : LagrangeMoutCert := ⟨(290 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 833032⟩
def lmout_s15_49 : LagrangeMoutCert := ⟨(310 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 849216⟩
def lmout_s15_50 : LagrangeMoutCert := ⟨(320 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 856147⟩
def lmout_s15_51 : LagrangeMoutCert := ⟨(330 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 863134⟩
def lmout_s15_52 : LagrangeMoutCert := ⟨(370 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 892020⟩
def lmout_s15_53 : LagrangeMoutCert := ⟨(390 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 904698⟩
def lmout_s15_54 : LagrangeMoutCert := ⟨(400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 911105⟩
def lmout_s15_55 : LagrangeMoutCert := ⟨(420 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 924055⟩
def lmout_s15_56 : LagrangeMoutCert := ⟨(450 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 943368⟩
def lmout_s15_57 : LagrangeMoutCert := ⟨(520 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 985460⟩
def lmout_s15_58 : LagrangeMoutCert := ⟨(530 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 990672⟩
def lmout_s15_59 : LagrangeMoutCert := ⟨(540 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 995913⟩
def lmout_s15_60 : LagrangeMoutCert := ⟨(550 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1001181⟩
def lmout_s15_61 : LagrangeMoutCert := ⟨(560 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1006476⟩
def lmout_s15_62 : LagrangeMoutCert := ⟨(570 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1011800⟩
def lmout_s15_63 : LagrangeMoutCert := ⟨(590 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 1022533⟩
def lmout_s15_64 : LagrangeMoutCert := ⟨(620 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1039924⟩
def lmout_s15_65 : LagrangeMoutCert := ⟨(650 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1054191⟩
def lmout_s15_66 : LagrangeMoutCert := ⟨(660 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1058989⟩
def lmout_s15_67 : LagrangeMoutCert := ⟨(700 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1078404⟩
def lmout_s15_68 : LagrangeMoutCert := ⟨(720 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1088245⟩
def lmout_s15_69 : LagrangeMoutCert := ⟨(730 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 1093198⟩
def lmout_s15_70 : LagrangeMoutCert := ⟨(740 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1099573⟩
def lmout_s15_71 : LagrangeMoutCert := ⟨(750 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1103868⟩
def lmout_s15_72 : LagrangeMoutCert := ⟨(780 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1116853⟩
def lmout_s15_73 : LagrangeMoutCert := ⟨(810 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1129990⟩
def lmout_s15_74 : LagrangeMoutCert := ⟨(840 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1143283⟩
def lmout_s15_75 : LagrangeMoutCert := ⟨(850 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1147748⟩
def lmout_s15_76 : LagrangeMoutCert := ⟨(870 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1156731⟩
def lmout_s15_77 : LagrangeMoutCert := ⟨(880 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 1161249⟩
def lmout_s15_78 : LagrangeMoutCert := ⟨(890 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1167266⟩
def lmout_s15_79 : LagrangeMoutCert := ⟨(900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1171166⟩
def lmout_s15_80 : LagrangeMoutCert := ⟨(970 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1198830⟩
def lmout_s15_81 : LagrangeMoutCert := ⟨(1000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 1210885⟩
def lmout_s15_82 : LagrangeMoutCert := ⟨(1100 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 1251890⟩
def lmout_s15_83 : LagrangeMoutCert := ⟨(1200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 1288005⟩
def lmout_s15_84 : LagrangeMoutCert := ⟨(1300 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1326710⟩
def lmout_s15_85 : LagrangeMoutCert := ⟨(1400 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1359166⟩
def lmout_s15_86 : LagrangeMoutCert := ⟨(1500 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1392416⟩
def lmout_s15_87 : LagrangeMoutCert := ⟨(1600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1426896⟩
def lmout_s15_88 : LagrangeMoutCert := ⟨(1700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1456400⟩
def lmout_s15_89 : LagrangeMoutCert := ⟨(1800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1486513⟩
def lmout_s15_90 : LagrangeMoutCert := ⟨(1900 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1519870⟩
def lmout_s15_91 : LagrangeMoutCert := ⟨(2000 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1546339⟩
def lmout_s15_92 : LagrangeMoutCert := ⟨(2100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1573269⟩
def lmout_s15_93 : LagrangeMoutCert := ⟨(2200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1600667⟩
def lmout_s15_94 : LagrangeMoutCert := ⟨(2300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1632249⟩
def lmout_s15_95 : LagrangeMoutCert := ⟨(2400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1656102⟩
def lmout_s15_96 : LagrangeMoutCert := ⟨(2500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1680304⟩
def lmout_s15_97 : LagrangeMoutCert := ⟨(2600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1704859⟩
def lmout_s15_98 : LagrangeMoutCert := ⟨(2700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1729773⟩
def lmout_s15_99 : LagrangeMoutCert := ⟨(2800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1759847⟩
def lmout_s15_100 : LagrangeMoutCert := ⟨(2900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1781345⟩
def lmout_s15_101 : LagrangeMoutCert := ⟨(3000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1803104⟩
def lmout_s15_102 : LagrangeMoutCert := ⟨(3100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1825130⟩
def lmout_s15_103 : LagrangeMoutCert := ⟨(3200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1847424⟩
def lmout_s15_104 : LagrangeMoutCert := ⟨(3300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1869991⟩
def lmout_s15_105 : LagrangeMoutCert := ⟨(3400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1892833⟩
def lmout_s15_106 : LagrangeMoutCert := ⟨(3500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1919089⟩
def lmout_s15_107 : LagrangeMoutCert := ⟨(3600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1938603⟩
def lmout_s15_108 : LagrangeMoutCert := ⟨(3700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1958316⟩
def lmout_s15_109 : LagrangeMoutCert := ⟨(3800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1978229⟩
def lmout_s15_110 : LagrangeMoutCert := ⟨(3900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1998344⟩
def lmout_s15_111 : LagrangeMoutCert := ⟨(4000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2018664⟩
def lmout_s15_112 : LagrangeMoutCert := ⟨(4200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 2059926⟩
def lmout_s15_113 : LagrangeMoutCert := ⟨(4300 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2085027⟩
def lmout_s15_114 : LagrangeMoutCert := ⟨(4400 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2102599⟩
def lmout_s15_115 : LagrangeMoutCert := ⟨(4500 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2120320⟩
def lmout_s15_116 : LagrangeMoutCert := ⟨(4700 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2156210⟩
def lmout_s15_117 : LagrangeMoutCert := ⟨(4800 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2174382⟩
def lmout_s15_118 : LagrangeMoutCert := ⟨(5000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2211187⟩
def lmout_s15_119 : LagrangeMoutCert := ⟨(5100 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2229822⟩
def lmout_s15_120 : LagrangeMoutCert := ⟨(5200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 2248614⟩
def lmout_s15_121 : LagrangeMoutCert := ⟨(5300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2273153⟩
def lmout_s15_122 : LagrangeMoutCert := ⟨(5400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2288959⟩
def lmout_s15_123 : LagrangeMoutCert := ⟨(5500 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2304875⟩
def lmout_s15_124 : LagrangeMoutCert := ⟨(5600 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2320901⟩
def lmout_s15_125 : LagrangeMoutCert := ⟨(5800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2353288⟩
def lmout_s15_126 : LagrangeMoutCert := ⟨(5900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2369651⟩
def lmout_s15_127 : LagrangeMoutCert := ⟨(6000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2386128⟩
def lmout_s15_128 : LagrangeMoutCert := ⟨(6100 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2402719⟩
def lmout_s15_129 : LagrangeMoutCert := ⟨(6200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2419425⟩
def lmout_s15_130 : LagrangeMoutCert := ⟨(6300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2436247⟩
def lmout_s15_131 : LagrangeMoutCert := ⟨(6400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 2453186⟩
def lmout_s15_132 : LagrangeMoutCert := ⟨(6500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2479480⟩
def lmout_s15_133 : LagrangeMoutCert := ⟨(6600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2493635⟩
def lmout_s15_134 : LagrangeMoutCert := ⟨(6700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2507871⟩
def lmout_s15_135 : LagrangeMoutCert := ⟨(6800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2522188⟩
def lmout_s15_136 : LagrangeMoutCert := ⟨(6900 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2536587⟩
def lmout_s15_137 : LagrangeMoutCert := ⟨(7000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2551067⟩
def lmout_s15_138 : LagrangeMoutCert := ⟨(7100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2565631⟩
def lmout_s15_139 : LagrangeMoutCert := ⟨(7200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2580277⟩
def lmout_s15_140 : LagrangeMoutCert := ⟨(7300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2595008⟩
def lmout_s15_141 : LagrangeMoutCert := ⟨(7400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2609822⟩
def lmout_s15_142 : LagrangeMoutCert := ⟨(7600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2639704⟩
def lmout_s15_143 : LagrangeMoutCert := ⟨(7700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2654773⟩
def lmout_s15_144 : LagrangeMoutCert := ⟨(7800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2669928⟩
def lmout_s15_145 : LagrangeMoutCert := ⟨(7900 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2685170⟩
def lmout_s15_146 : LagrangeMoutCert := ⟨(8000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2700499⟩
def lmout_s15_147 : LagrangeMoutCert := ⟨(8100 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2727259⟩
def lmout_s15_148 : LagrangeMoutCert := ⟨(8200 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2739977⟩
def lmout_s15_149 : LagrangeMoutCert := ⟨(8300 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2752754⟩
def lmout_s15_150 : LagrangeMoutCert := ⟨(8400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2765590⟩
def lmout_s15_151 : LagrangeMoutCert := ⟨(8700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2804460⟩
def lmout_s15_152 : LagrangeMoutCert := ⟨(8800 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2817537⟩
def lmout_s15_153 : LagrangeMoutCert := ⟨(8900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2830676⟩
def lmout_s15_154 : LagrangeMoutCert := ⟨(9100 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2857137⟩
def lmout_s15_155 : LagrangeMoutCert := ⟨(9300 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2883845⟩
def lmout_s15_156 : LagrangeMoutCert := ⟨(9400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2897292⟩
def lmout_s15_157 : LagrangeMoutCert := ⟨(9500 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2910802⟩
def lmout_s15_158 : LagrangeMoutCert := ⟨(9600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2924375⟩
def lmout_s15_159 : LagrangeMoutCert := ⟨(9700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2938012⟩
def lmout_s15_160 : LagrangeMoutCert := ⟨(9900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2965475⟩
def lmout_s15_161 : LagrangeMoutCert := ⟨(10000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2979303⟩
def lmout_s15_162 : LagrangeMoutCert := ⟨(11000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3112417⟩
def lmout_s15_163 : LagrangeMoutCert := ⟨(12000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 3232356⟩
def lmout_s15_164 : LagrangeMoutCert := ⟨(13000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 3368679⟩
def lmout_s15_165 : LagrangeMoutCert := ⟨(14000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 3473197⟩
def lmout_s15_166 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 3580956⟩
def lmout_s15_167 : LagrangeMoutCert := ⟨(16000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 3692055⟩
def lmout_s15_168 : LagrangeMoutCert := ⟨(17000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3809347⟩
def lmout_s15_169 : LagrangeMoutCert := ⟨(18000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3903981⟩
def lmout_s15_170 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 4000964⟩
def lmout_s15_171 : LagrangeMoutCert := ⟨(20000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 4100354⟩
def lmout_s15_172 : LagrangeMoutCert := ⟨(21000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 4220366⟩
def lmout_s15_173 : LagrangeMoutCert := ⟨(22000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 4303816⟩
def lmout_s15_174 : LagrangeMoutCert := ⟨(23000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 4388915⟩
def lmout_s15_175 : LagrangeMoutCert := ⟨(24000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 4475696⟩
def lmout_s15_176 : LagrangeMoutCert := ⟨(25000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 4564191⟩
def lmout_s15_177 : LagrangeMoutCert := ⟨(26000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 4654434⟩
def lmout_s15_178 : LagrangeMoutCert := ⟨(27000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4768010⟩
def lmout_s15_179 : LagrangeMoutCert := ⟨(28000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4842568⟩
def lmout_s15_180 : LagrangeMoutCert := ⟨(29000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4918292⟩
def lmout_s15_181 : LagrangeMoutCert := ⟨(30000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4995198⟩
def lmout_s15_182 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 5073307⟩
def lmout_s15_183 : LagrangeMoutCert := ⟨(32000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 5152635⟩
def lmout_s15_184 : LagrangeMoutCert := ⟨(33000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 5233203⟩
def lmout_s15_185 : LagrangeMoutCert := ⟨(34000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5357218⟩
def lmout_s15_186 : LagrangeMoutCert := ⟨(35000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5423010⟩
def lmout_s15_187 : LagrangeMoutCert := ⟨(36000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5489609⟩
def lmout_s15_188 : LagrangeMoutCert := ⟨(37000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5557026⟩
def lmout_s15_189 : LagrangeMoutCert := ⟨(38000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5625271⟩
def lmout_s15_190 : LagrangeMoutCert := ⟨(39000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5694352⟩
def lmout_s15_191 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5764282⟩
def lmout_s15_192 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5835069⟩
def lmout_s15_193 : LagrangeMoutCert := ⟨(43000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 5979260⟩
def lmout_s15_194 : LagrangeMoutCert := ⟨(44000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 6052684⟩
def lmout_s15_195 : LagrangeMoutCert := ⟨(45000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6167169⟩
def lmout_s15_196 : LagrangeMoutCert := ⟨(46000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6226210⟩
def lmout_s15_197 : LagrangeMoutCert := ⟨(47000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6285815⟩
def lmout_s15_198 : LagrangeMoutCert := ⟨(48000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6345991⟩
def lmout_s15_199 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6406742⟩
def lmout_s15_200 : LagrangeMoutCert := ⟨(50000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6468075⟩
def lmout_s15_201 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6529994⟩
def lmout_s15_202 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6592505⟩
def lmout_s15_203 : LagrangeMoutCert := ⟨(53000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6655614⟩
def lmout_s15_204 : LagrangeMoutCert := ⟨(54000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6719327⟩
def lmout_s15_205 : LagrangeMoutCert := ⟨(55000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6783649⟩
def lmout_s15_206 : LagrangeMoutCert := ⟨(56000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6848586⟩
def lmout_s15_207 : LagrangeMoutCert := ⟨(57000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 6914144⟩
def lmout_s15_208 : LagrangeMoutCert := ⟨(58000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7045582⟩
def lmout_s15_209 : LagrangeMoutCert := ⟨(59000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7097741⟩
def lmout_s15_210 : LagrangeMoutCert := ⟨(60000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7150286⟩
def lmout_s15_211 : LagrangeMoutCert := ⟨(61000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7203220⟩
def lmout_s15_212 : LagrangeMoutCert := ⟨(62000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7256545⟩
def lmout_s15_213 : LagrangeMoutCert := ⟨(63000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7310265⟩
def lmout_s15_214 : LagrangeMoutCert := ⟨(64000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7364383⟩
def lmout_s15_215 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7473821⟩
def lmout_s15_216 : LagrangeMoutCert := ⟨(67000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7529148⟩
def lmout_s15_217 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7584884⟩
def lmout_s15_218 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7641032⟩
def lmout_s15_219 : LagrangeMoutCert := ⟨(70000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7697596⟩
def lmout_s15_220 : LagrangeMoutCert := ⟨(73000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7869809⟩
def lmout_s15_221 : LagrangeMoutCert := ⟨(75000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 7986750⟩
def lmout_s15_222 : LagrangeMoutCert := ⟨(76000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 8045870⟩
def lmout_s15_223 : LagrangeMoutCert := ⟨(77000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8183104⟩
def lmout_s15_224 : LagrangeMoutCert := ⟨(78000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8229548⟩
def lmout_s15_225 : LagrangeMoutCert := ⟨(79000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8276255⟩
def lmout_s15_226 : LagrangeMoutCert := ⟨(81000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8370466⟩
def lmout_s15_227 : LagrangeMoutCert := ⟨(82000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8417973⟩
def lmout_s15_228 : LagrangeMoutCert := ⟨(83000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8465749⟩
def lmout_s15_229 : LagrangeMoutCert := ⟨(84000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8513796⟩
def lmout_s15_230 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8562115⟩
def lmout_s15_231 : LagrangeMoutCert := ⟨(86000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8610708⟩
def lmout_s15_232 : LagrangeMoutCert := ⟨(87000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8659577⟩
def lmout_s15_233 : LagrangeMoutCert := ⟨(88000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8708723⟩
def lmout_s15_234 : LagrangeMoutCert := ⟨(89000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8758147⟩
def lmout_s15_235 : LagrangeMoutCert := ⟨(91000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8857839⟩
def lmout_s15_236 : LagrangeMoutCert := ⟨(92000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8908109⟩
def lmout_s15_237 : LagrangeMoutCert := ⟨(93000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 8958664⟩
def lmout_s15_238 : LagrangeMoutCert := ⟨(94000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9009506⟩
def lmout_s15_239 : LagrangeMoutCert := ⟨(95000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9060635⟩
def lmout_s15_240 : LagrangeMoutCert := ⟨(96000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9112055⟩
def lmout_s15_241 : LagrangeMoutCert := ⟨(97000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9163766⟩
def lmout_s15_242 : LagrangeMoutCert := ⟨(98000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9215770⟩
def lmout_s15_243 : LagrangeMoutCert := ⟨(99000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9268069⟩
def lmout_s15_244 : LagrangeMoutCert := ⟨(100000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 9320664⟩
def lmout_s15_245 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 11249309⟩
def lmout_s15_246 : LagrangeMoutCert := ⟨(120000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 11839299⟩
def lmout_s15_247 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 12359651⟩
def lmout_s15_248 : LagrangeMoutCert := ⟨(140000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 12921481⟩
def lmout_s15_249 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 13413335⟩
def lmout_s15_250 : LagrangeMoutCert := ⟨(160000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 13965946⟩
def lmout_s15_251 : LagrangeMoutCert := ⟨(170000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 14425308⟩
def lmout_s15_252 : LagrangeMoutCert := ⟨(180000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 14899759⟩
def lmout_s15_253 : LagrangeMoutCert := ⟨(190000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 15416261⟩
def lmout_s15_254 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 15853336⟩
def lmout_s15_255 : LagrangeMoutCert := ⟨(210000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 16302787⟩
def lmout_s15_256 : LagrangeMoutCert := ⟨(220000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 16810836⟩
def lmout_s15_257 : LagrangeMoutCert := ⟨(230000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 17220617⟩
def lmout_s15_258 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 17640373⟩
def lmout_s15_259 : LagrangeMoutCert := ⟨(250000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 18070886⟩
def lmout_s15_260 : LagrangeMoutCert := ⟨(260000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 18552553⟩
def lmout_s15_261 : LagrangeMoutCert := ⟨(270000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 18940318⟩
def lmout_s15_262 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 19336177⟩
def lmout_s15_263 : LagrangeMoutCert := ⟨(290000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 19740298⟩
def lmout_s15_264 : LagrangeMoutCert := ⟨(300000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 20237066⟩
def lmout_s15_265 : LagrangeMoutCert := ⟨(310000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 20598712⟩
def lmout_s15_266 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 20966814⟩
def lmout_s15_267 : LagrangeMoutCert := ⟨(330000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 21341485⟩
def lmout_s15_268 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 21723490⟩
def lmout_s15_269 : LagrangeMoutCert := ⟨(350000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 22111759⟩
def lmout_s15_270 : LagrangeMoutCert := ⟨(360000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 22570338⟩
def lmout_s15_271 : LagrangeMoutCert := ⟨(370000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 22914161⟩
def lmout_s15_272 : LagrangeMoutCert := ⟨(380000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 23263214⟩
def lmout_s15_273 : LagrangeMoutCert := ⟨(390000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 23617578⟩
def lmout_s15_274 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 23978061⟩
def lmout_s15_275 : LagrangeMoutCert := ⟨(410000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 24343389⟩
def lmout_s15_276 : LagrangeMoutCert := ⟨(420000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 24823318⟩
def lmout_s15_277 : LagrangeMoutCert := ⟨(430000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 25144651⟩
def lmout_s15_278 : LagrangeMoutCert := ⟨(440000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 25470139⟩
def lmout_s15_279 : LagrangeMoutCert := ⟨(450000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 25799834⟩
def lmout_s15_280 : LagrangeMoutCert := ⟨(460000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 26133790⟩
def lmout_s15_281 : LagrangeMoutCert := ⟨(470000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 26472869⟩
def lmout_s15_282 : LagrangeMoutCert := ⟨(480000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 26815609⟩
def lmout_s15_283 : LagrangeMoutCert := ⟨(490000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 27162787⟩
def lmout_s15_284 : LagrangeMoutCert := ⟨(500000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 27636543⟩
def lmout_s15_285 : LagrangeMoutCert := ⟨(510000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 27939538⟩
def lmout_s15_286 : LagrangeMoutCert := ⟨(520000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 28245850⟩
def lmout_s15_287 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 28555516⟩
def lmout_s15_288 : LagrangeMoutCert := ⟨(540000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 28868573⟩
def lmout_s15_289 : LagrangeMoutCert := ⟨(550000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 29185056⟩
def lmout_s15_290 : LagrangeMoutCert := ⟨(560000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 29505945⟩
def lmout_s15_291 : LagrangeMoutCert := ⟨(570000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 29829487⟩
def lmout_s15_292 : LagrangeMoutCert := ⟨(580000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 30156577⟩
def lmout_s15_293 : LagrangeMoutCert := ⟨(590000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 30487253⟩
def lmout_s15_294 : LagrangeMoutCert := ⟨(600000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 30944931⟩
def lmout_s15_295 : LagrangeMoutCert := ⟨(610000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 31231273⟩
def lmout_s15_296 : LagrangeMoutCert := ⟨(620000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 31520261⟩
def lmout_s15_297 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 32106272⟩
def lmout_s15_298 : LagrangeMoutCert := ⟨(660000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 32704183⟩
def lmout_s15_299 : LagrangeMoutCert := ⟨(670000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 33006855⟩
def lmout_s15_300 : LagrangeMoutCert := ⟨(680000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 33312328⟩
def lmout_s15_301 : LagrangeMoutCert := ⟨(690000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 33620628⟩
def lmout_s15_302 : LagrangeMoutCert := ⟨(700000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 33931781⟩
def lmout_s15_303 : LagrangeMoutCert := ⟨(710000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 34430258⟩
def lmout_s15_304 : LagrangeMoutCert := ⟨(720000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 34698173⟩
def lmout_s15_305 : LagrangeMoutCert := ⟨(730000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 34968170⟩
def lmout_s15_306 : LagrangeMoutCert := ⟨(740000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 35240266⟩
def lmout_s15_307 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 35514475⟩
def lmout_s15_308 : LagrangeMoutCert := ⟨(760000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 35790816⟩
def lmout_s15_309 : LagrangeMoutCert := ⟨(770000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 36069303⟩
def lmout_s15_310 : LagrangeMoutCert := ⟨(780000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 36351061⟩
def lmout_s15_311 : LagrangeMoutCert := ⟨(790000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 36633970⟩
def lmout_s15_312 : LagrangeMoutCert := ⟨(800000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 36919081⟩
def lmout_s15_313 : LagrangeMoutCert := ⟨(830000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 37787794⟩
def lmout_s15_314 : LagrangeMoutCert := ⟨(840000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 38081883⟩
def lmout_s15_315 : LagrangeMoutCert := ⟨(850000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 38608698⟩
def lmout_s15_316 : LagrangeMoutCert := ⟨(860000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 38860370⟩
def lmout_s15_317 : LagrangeMoutCert := ⟨(870000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 39113681⟩
def lmout_s15_318 : LagrangeMoutCert := ⟨(880000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 39368641⟩
def lmout_s15_319 : LagrangeMoutCert := ⟨(890000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 39625260⟩
def lmout_s15_320 : LagrangeMoutCert := ⟨(900000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 39883550⟩
def lmout_s15_321 : LagrangeMoutCert := ⟨(910000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 40143521⟩
def lmout_s15_322 : LagrangeMoutCert := ⟨(920000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 40405184⟩
def lmout_s15_323 : LagrangeMoutCert := ⟨(930000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 40669785⟩
def lmout_s15_324 : LagrangeMoutCert := ⟨(940000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 40934938⟩
def lmout_s15_325 : LagrangeMoutCert := ⟨(950000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 41201819⟩
def lmout_s15_326 : LagrangeMoutCert := ⟨(960000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 41470440⟩
def lmout_s15_327 : LagrangeMoutCert := ⟨(970000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 41740812⟩
def lmout_s15_328 : LagrangeMoutCert := ⟨(980000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 42012946⟩
def lmout_s15_329 : LagrangeMoutCert := ⟨(990000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 42286854⟩
def lmout_s15_330 : LagrangeMoutCert := ⟨(1000000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 42562548⟩
def lmout_s15_331 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 45339377⟩
def lmout_s15_332 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 47868275⟩
def lmout_s15_333 : LagrangeMoutCert := ⟨(1300000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 2, (1 : ℚ) / 50596958⟩
def lmout_s15_334 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 52932035⟩
def lmout_s15_335 : LagrangeMoutCert := ⟨(1500000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 55373408⟩
def lmout_s15_336 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 57919019⟩
def lmout_s15_337 : LagrangeMoutCert := ⟨(1700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 60122522⟩
def lmout_s15_338 : LagrangeMoutCert := ⟨(1800000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 62408056⟩
def lmout_s15_339 : LagrangeMoutCert := ⟨(1900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 2, (1 : ℚ) / 65012052⟩
def lmout_s15_340 : LagrangeMoutCert := ⟨(2000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 67042319⟩
def lmout_s15_341 : LagrangeMoutCert := ⟨(2100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 69134201⟩
def lmout_s15_342 : LagrangeMoutCert := ⟨(2200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 71291344⟩
def lmout_s15_343 : LagrangeMoutCert := ⟨(2300000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 2, (1 : ℚ) / 73929009⟩
def lmout_s15_344 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 75815844⟩
def lmout_s15_345 : LagrangeMoutCert := ⟨(2500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 77748902⟩
def lmout_s15_346 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 79731240⟩
def lmout_s15_347 : LagrangeMoutCert := ⟨(2700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 81764113⟩
def lmout_s15_348 : LagrangeMoutCert := ⟨(2800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 2, (1 : ℚ) / 84494955⟩
def lmout_s15_349 : LagrangeMoutCert := ⟨(2900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 2, (1 : ℚ) / 86246562⟩
def lmout_s15_350 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 88037344⟩
def lmout_s15_351 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 89862766⟩
def lmout_s15_352 : LagrangeMoutCert := ⟨(3200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 91726033⟩
def lmout_s15_353 : LagrangeMoutCert := ⟨(3300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 93627927⟩
def lmout_s15_354 : LagrangeMoutCert := ⟨(3400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 95569250⟩
def lmout_s15_355 : LagrangeMoutCert := ⟨(3500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 98238324⟩
def lmout_s15_356 : LagrangeMoutCert := ⟨(3600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 99885961⟩
def lmout_s15_357 : LagrangeMoutCert := ⟨(3700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 101564553⟩
def lmout_s15_358 : LagrangeMoutCert := ⟨(3800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 103268346⟩
def lmout_s15_359 : LagrangeMoutCert := ⟨(3900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 105000718⟩
def lmout_s15_360 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 106762146⟩
def lmout_s15_361 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 108553119⟩
def lmout_s15_362 : LagrangeMoutCert := ⟨(4200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 110374130⟩
def lmout_s15_363 : LagrangeMoutCert := ⟨(4300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 113299876⟩
def lmout_s15_364 : LagrangeMoutCert := ⟨(4400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 114828861⟩
def lmout_s15_365 : LagrangeMoutCert := ⟨(4500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 116381954⟩
def lmout_s15_366 : LagrangeMoutCert := ⟨(4600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 117952857⟩
def lmout_s15_367 : LagrangeMoutCert := ⟨(4700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 119544960⟩
def lmout_s15_368 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 121158551⟩
def lmout_s15_369 : LagrangeMoutCert := ⟨(4900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 122793919⟩
def lmout_s15_370 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 124451357⟩
def lmout_s15_371 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 126131163⟩
def lmout_s15_372 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 127833638⟩
def lmout_s15_373 : LagrangeMoutCert := ⟨(5300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 129559089⟩
def lmout_s15_374 : LagrangeMoutCert := ⟨(5400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 132612336⟩
def lmout_s15_375 : LagrangeMoutCert := ⟨(5500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 134043831⟩
def lmout_s15_376 : LagrangeMoutCert := ⟨(5600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 135494775⟩
def lmout_s15_377 : LagrangeMoutCert := ⟨(5700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 136957693⟩
def lmout_s15_378 : LagrangeMoutCert := ⟨(5800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 138436404⟩
def lmout_s15_379 : LagrangeMoutCert := ⟨(5900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 139931078⟩
def lmout_s15_380 : LagrangeMoutCert := ⟨(6000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 141441887⟩
def lmout_s15_381 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 142969007⟩
def lmout_s15_382 : LagrangeMoutCert := ⟨(6200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 144512612⟩
def lmout_s15_383 : LagrangeMoutCert := ⟨(6300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 146072880⟩
def lmout_s15_384 : LagrangeMoutCert := ⟨(6400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 147649991⟩
def lmout_s15_385 : LagrangeMoutCert := ⟨(6500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 149244127⟩
def lmout_s15_386 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 150855471⟩
def lmout_s15_387 : LagrangeMoutCert := ⟨(6700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 152484209⟩
def lmout_s15_388 : LagrangeMoutCert := ⟨(6800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 155802860⟩
def lmout_s15_389 : LagrangeMoutCert := ⟨(6900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 157139722⟩
def lmout_s15_390 : LagrangeMoutCert := ⟨(7000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 158488037⟩
def lmout_s15_391 : LagrangeMoutCert := ⟨(7100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 159852849⟩
def lmout_s15_392 : LagrangeMoutCert := ⟨(7200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 161224749⟩
def lmout_s15_393 : LagrangeMoutCert := ⟨(7300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 162608421⟩
def lmout_s15_394 : LagrangeMoutCert := ⟨(7400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 164003968⟩
def lmout_s15_395 : LagrangeMoutCert := ⟨(7500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 165411489⟩
def lmout_s15_396 : LagrangeMoutCert := ⟨(7600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 166831088⟩
def lmout_s15_397 : LagrangeMoutCert := ⟨(7700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 168262869⟩
def lmout_s15_398 : LagrangeMoutCert := ⟨(7900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 171163394⟩
def lmout_s15_399 : LagrangeMoutCert := ⟨(8000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 172632350⟩
def lmout_s15_400 : LagrangeMoutCert := ⟨(8200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 175608184⟩
def lmout_s15_401 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 177115279⟩
def lmout_s15_402 : LagrangeMoutCert := ⟨(8400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 178635306⟩
def lmout_s15_403 : LagrangeMoutCert := ⟨(8500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 180168375⟩
def lmout_s15_404 : LagrangeMoutCert := ⟨(8600000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 183929687⟩
def lmout_s15_405 : LagrangeMoutCert := ⟨(8700000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 185175792⟩
def lmout_s15_406 : LagrangeMoutCert := ⟨(8800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 186430326⟩
def lmout_s15_407 : LagrangeMoutCert := ⟨(8900000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 187698899⟩
def lmout_s15_408 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 188970805⟩
def lmout_s15_409 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 191540527⟩
def lmout_s15_410 : LagrangeMoutCert := ⟨(9300000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 192838462⟩
def lmout_s15_411 : LagrangeMoutCert := ⟨(9400000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 194145190⟩
def lmout_s15_412 : LagrangeMoutCert := ⟨(9500000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 195460772⟩
def lmout_s15_413 : LagrangeMoutCert := ⟨(9600000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 196785267⟩
def lmout_s15_414 : LagrangeMoutCert := ⟨(9700000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 198118736⟩
def lmout_s15_415 : LagrangeMoutCert := ⟨(9800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 199461240⟩
def lmout_s15_416 : LagrangeMoutCert := ⟨(10000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 202173596⟩
def lmout_s15_417 : LagrangeMoutCert := ⟨(11000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 2, (1 : ℚ) / 219096467⟩
def lmout_s15_418 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 231023297⟩
def lmout_s15_419 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 243593062⟩
def lmout_s15_420 : LagrangeMoutCert := ⟨(14000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 256846613⟩
def lmout_s15_421 : LagrangeMoutCert := ⟨(15000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 271901850⟩
def lmout_s15_422 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 283349596⟩
def lmout_s15_423 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 295279244⟩
def lmout_s15_424 : LagrangeMoutCert := ⟨(18000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 307711062⟩
def lmout_s15_425 : LagrangeMoutCert := ⟨(19000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 323560615⟩
def lmout_s15_426 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 334027134⟩
def lmout_s15_427 : LagrangeMoutCert := ⟨(21000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 344832176⟩
def lmout_s15_428 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 355986680⟩
def lmout_s15_429 : LagrangeMoutCert := ⟨(23000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 367501939⟩
def lmout_s15_430 : LagrangeMoutCert := ⟨(24000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 2, (1 : ℚ) / 385620360⟩
def lmout_s15_431 : LagrangeMoutCert := ⟨(25000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 395139101⟩
def lmout_s15_432 : LagrangeMoutCert := ⟨(26000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 404882275⟩
def lmout_s15_433 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 414865659⟩
def lmout_s15_434 : LagrangeMoutCert := ⟨(28000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 425095170⟩
def lmout_s15_435 : LagrangeMoutCert := ⟨(29000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 435576872⟩
def lmout_s15_436 : LagrangeMoutCert := ⟨(30000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 446316975⟩
def lmout_s15_437 : LagrangeMoutCert := ⟨(31000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 457321844⟩
def lmout_s15_438 : LagrangeMoutCert := ⟨(32000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 2, (1 : ℚ) / 476006467⟩
def lmout_s15_439 : LagrangeMoutCert := ⟨(33000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 484888916⟩
def lmout_s15_440 : LagrangeMoutCert := ⟨(34000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 493923631⟩
def lmout_s15_441 : LagrangeMoutCert := ⟨(35000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 503126664⟩
def lmout_s15_442 : LagrangeMoutCert := ⟨(36000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 512501147⟩
def lmout_s15_443 : LagrangeMoutCert := ⟨(37000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 522050272⟩
def lmout_s15_444 : LagrangeMoutCert := ⟨(38000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 531777290⟩
def lmout_s15_445 : LagrangeMoutCert := ⟨(39000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 541685512⟩
def lmout_s15_446 : LagrangeMoutCert := ⟨(40000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 551778310⟩
def lmout_s15_447 : LagrangeMoutCert := ⟨(41000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 562059119⟩
def lmout_s15_448 : LagrangeMoutCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 572531438⟩
def lmout_s15_449 : LagrangeMoutCert := ⟨(43000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 2, (1 : ℚ) / 592242683⟩
def lmout_s15_450 : LagrangeMoutCert := ⟨(44000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 600519049⟩
def lmout_s15_451 : LagrangeMoutCert := ⟨(45000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 608893818⟩
def lmout_s15_452 : LagrangeMoutCert := ⟨(46000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 617385365⟩
def lmout_s15_453 : LagrangeMoutCert := ⟨(47000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 625995317⟩
def lmout_s15_454 : LagrangeMoutCert := ⟨(48000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 634725325⟩
def lmout_s15_455 : LagrangeMoutCert := ⟨(49000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 643577060⟩
def lmout_s15_456 : LagrangeMoutCert := ⟨(50000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 652552219⟩
def lmout_s15_457 : LagrangeMoutCert := ⟨(51000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 661652521⟩
def lmout_s15_458 : LagrangeMoutCert := ⟨(52000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 670879709⟩
def lmout_s15_459 : LagrangeMoutCert := ⟨(53000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 680235552⟩
def lmout_s15_460 : LagrangeMoutCert := ⟨(54000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 689721841⟩
def lmout_s15_461 : LagrangeMoutCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 699340392⟩
def lmout_s15_462 : LagrangeMoutCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 709093049⟩
def lmout_s15_463 : LagrangeMoutCert := ⟨(57000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 733508278⟩
def lmout_s15_464 : LagrangeMoutCert := ⟨(58000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 741083463⟩
def lmout_s15_465 : LagrangeMoutCert := ⟨(59000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 748759846⟩
def lmout_s15_466 : LagrangeMoutCert := ⟨(60000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 756494224⟩
def lmout_s15_467 : LagrangeMoutCert := ⟨(61000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 764308486⟩
def lmout_s15_468 : LagrangeMoutCert := ⟨(63000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 780179963⟩
def lmout_s15_469 : LagrangeMoutCert := ⟨(64000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 788238854⟩
def lmout_s15_470 : LagrangeMoutCert := ⟨(65000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 796380976⟩
def lmout_s15_471 : LagrangeMoutCert := ⟨(66000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 804607189⟩
def lmout_s15_472 : LagrangeMoutCert := ⟨(67000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 812918361⟩
def lmout_s15_473 : LagrangeMoutCert := ⟨(68000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 821315368⟩
def lmout_s15_474 : LagrangeMoutCert := ⟨(69000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 829799095⟩
def lmout_s15_475 : LagrangeMoutCert := ⟨(70000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 838370439⟩
def lmout_s15_476 : LagrangeMoutCert := ⟨(71000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 847030302⟩
def lmout_s15_477 : LagrangeMoutCert := ⟨(72000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 855779598⟩
def lmout_s15_478 : LagrangeMoutCert := ⟨(73000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 864619250⟩
def lmout_s15_479 : LagrangeMoutCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 891689709⟩
def lmout_s15_480 : LagrangeMoutCert := ⟨(77000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 922190928⟩
def lmout_s15_481 : LagrangeMoutCert := ⟨(78000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 929165115⟩
def lmout_s15_482 : LagrangeMoutCert := ⟨(79000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 936191968⟩
def lmout_s15_483 : LagrangeMoutCert := ⟨(80000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 943300186⟩
def lmout_s15_484 : LagrangeMoutCert := ⟨(82000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 957624780⟩
def lmout_s15_485 : LagrangeMoutCert := ⟨(83000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 964868434⟩
def lmout_s15_486 : LagrangeMoutCert := ⟨(84000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 972166874⟩
def lmout_s15_487 : LagrangeMoutCert := ⟨(85000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 979520513⟩
def lmout_s15_488 : LagrangeMoutCert := ⟨(87000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 994395059⟩
def lmout_s15_489 : LagrangeMoutCert := ⟨(88000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1001916811⟩
def lmout_s15_490 : LagrangeMoutCert := ⟨(89000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1009495450⟩
def lmout_s15_491 : LagrangeMoutCert := ⟨(90000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1017131405⟩
def lmout_s15_492 : LagrangeMoutCert := ⟨(91000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1024825110⟩
def lmout_s15_493 : LagrangeMoutCert := ⟨(92000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1032577001⟩
def lmout_s15_494 : LagrangeMoutCert := ⟨(93000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1040387518⟩
def lmout_s15_495 : LagrangeMoutCert := ⟨(94000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1048257104⟩
def lmout_s15_496 : LagrangeMoutCert := ⟨(96000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1064175271⟩
def lmout_s15_497 : LagrangeMoutCert := ⟨(97000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1072224755⟩
def lmout_s15_498 : LagrangeMoutCert := ⟨(98000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1080335113⟩
def lmout_s15_499 : LagrangeMoutCert := ⟨(99000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1088506806⟩
def lmout_s15_500 : LagrangeMoutCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 1096740296⟩
def lmout_s15_501 : LagrangeMoutCert := ⟨(110000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 1604272429⟩
def lmout_s15_502 : LagrangeMoutCert := ⟨(120000000 : ℚ), (961 : ℚ) / 10000, (481 : ℚ) / 5000, 4, (1 : ℚ) / 1719667996⟩
def lmout_s15_503 : LagrangeMoutCert := ⟨(130000000 : ℚ), (119 : ℚ) / 1250, (953 : ℚ) / 10000, 4, (1 : ℚ) / 1833421198⟩
def lmout_s15_504 : LagrangeMoutCert := ⟨(140000000 : ℚ), (943 : ℚ) / 10000, (59 : ℚ) / 625, 4, (1 : ℚ) / 1945706748⟩
def lmout_s15_505 : LagrangeMoutCert := ⟨(150000000 : ℚ), (187 : ℚ) / 2000, (117 : ℚ) / 1250, 4, (1 : ℚ) / 2056631386⟩
def lmout_s15_506 : LagrangeMoutCert := ⟨(160000000 : ℚ), (58 : ℚ) / 625, (929 : ℚ) / 10000, 4, (1 : ℚ) / 2166301583⟩
def lmout_s15_507 : LagrangeMoutCert := ⟨(170000000 : ℚ), (921 : ℚ) / 10000, (461 : ℚ) / 5000, 4, (1 : ℚ) / 2274845889⟩
def lmout_s15_508 : LagrangeMoutCert := ⟨(180000000 : ℚ), (457 : ℚ) / 5000, (183 : ℚ) / 2000, 4, (1 : ℚ) / 2382369942⟩
def lmout_s15_509 : LagrangeMoutCert := ⟨(190000000 : ℚ), (227 : ℚ) / 2500, (909 : ℚ) / 10000, 4, (1 : ℚ) / 2488870833⟩
def lmout_s15_510 : LagrangeMoutCert := ⟨(200000000 : ℚ), (903 : ℚ) / 10000, (113 : ℚ) / 1250, 4, (1 : ℚ) / 2594424777⟩
def lmout_s15_511 : LagrangeMoutCert := ⟨(210000000 : ℚ), (897 : ℚ) / 10000, (449 : ℚ) / 5000, 4, (1 : ℚ) / 2699182903⟩
def lmout_s15_512 : LagrangeMoutCert := ⟨(220000000 : ℚ), (223 : ℚ) / 2500, (893 : ℚ) / 10000, 4, (1 : ℚ) / 2803098139⟩
def lmout_s15_513 : LagrangeMoutCert := ⟨(230000000 : ℚ), (887 : ℚ) / 10000, (111 : ℚ) / 1250, 4, (1 : ℚ) / 2906276794⟩
def lmout_s15_514 : LagrangeMoutCert := ⟨(240000000 : ℚ), (883 : ℚ) / 10000, (221 : ℚ) / 2500, 4, (1 : ℚ) / 3008692822⟩
def lmout_s15_515 : LagrangeMoutCert := ⟨(250000000 : ℚ), (439 : ℚ) / 5000, (879 : ℚ) / 10000, 4, (1 : ℚ) / 3110486076⟩
def lmout_s15_516 : LagrangeMoutCert := ⟨(260000000 : ℚ), (437 : ℚ) / 5000, (7 : ℚ) / 80, 4, (1 : ℚ) / 3211587631⟩
def lmout_s15_517 : LagrangeMoutCert := ⟨(270000000 : ℚ), (87 : ℚ) / 1000, (871 : ℚ) / 10000, 4, (1 : ℚ) / 3312090709⟩
def lmout_s15_518 : LagrangeMoutCert := ⟨(280000000 : ℚ), (433 : ℚ) / 5000, (867 : ℚ) / 10000, 4, (1 : ℚ) / 3412018514⟩
def lmout_s15_519 : LagrangeMoutCert := ⟨(290000000 : ℚ), (431 : ℚ) / 5000, (863 : ℚ) / 10000, 4, (1 : ℚ) / 3511410786⟩
def lmout_s15_520 : LagrangeMoutCert := ⟨(300000000 : ℚ), (859 : ℚ) / 10000, (43 : ℚ) / 500, 4, (1 : ℚ) / 3610190117⟩
def lmout_s15_521 : LagrangeMoutCert := ⟨(310000000 : ℚ), (171 : ℚ) / 2000, (107 : ℚ) / 1250, 4, (1 : ℚ) / 3708543861⟩
def lmout_s15_522 : LagrangeMoutCert := ⟨(320000000 : ℚ), (213 : ℚ) / 2500, (853 : ℚ) / 10000, 4, (1 : ℚ) / 3806330030⟩
def lmout_s15_523 : LagrangeMoutCert := ⟨(330000000 : ℚ), (849 : ℚ) / 10000, (17 : ℚ) / 200, 4, (1 : ℚ) / 3903671836⟩
def lmout_s15_524 : LagrangeMoutCert := ⟨(340000000 : ℚ), (423 : ℚ) / 5000, (847 : ℚ) / 10000, 4, (1 : ℚ) / 4000567953⟩
def lmout_s15_525 : LagrangeMoutCert := ⟨(350000000 : ℚ), (843 : ℚ) / 10000, (211 : ℚ) / 2500, 4, (1 : ℚ) / 4097025038⟩
def lmout_s15_526 : LagrangeMoutCert := ⟨(360000000 : ℚ), (21 : ℚ) / 250, (841 : ℚ) / 10000, 4, (1 : ℚ) / 4193057454⟩
def lmout_s15_527 : LagrangeMoutCert := ⟨(370000000 : ℚ), (837 : ℚ) / 10000, (419 : ℚ) / 5000, 4, (1 : ℚ) / 4288686968⟩
def lmout_s15_528 : LagrangeMoutCert := ⟨(380000000 : ℚ), (417 : ℚ) / 5000, (167 : ℚ) / 2000, 4, (1 : ℚ) / 4383942447⟩
def lmout_s15_529 : LagrangeMoutCert := ⟨(390000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 4478859547⟩
def lmout_s15_530 : LagrangeMoutCert := ⟨(400000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 4573262409⟩
def lmout_s15_531 : LagrangeMoutCert := ⟨(410000000 : ℚ), (413 : ℚ) / 5000, (827 : ℚ) / 10000, 4, (1 : ℚ) / 4667455419⟩
def lmout_s15_532 : LagrangeMoutCert := ⟨(420000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 4761178947⟩
def lmout_s15_533 : LagrangeMoutCert := ⟨(430000000 : ℚ), (821 : ℚ) / 10000, (411 : ℚ) / 5000, 4, (1 : ℚ) / 4854736097⟩
def lmout_s15_534 : LagrangeMoutCert := ⟨(440000000 : ℚ), (819 : ℚ) / 10000, (41 : ℚ) / 500, 4, (1 : ℚ) / 4947786853⟩
def lmout_s15_535 : LagrangeMoutCert := ⟨(450000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 5040563342⟩
def lmout_s15_536 : LagrangeMoutCert := ⟨(460000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 5133058650⟩
def lmout_s15_537 : LagrangeMoutCert := ⟨(470000000 : ℚ), (203 : ℚ) / 2500, (813 : ℚ) / 10000, 4, (1 : ℚ) / 5225398572⟩
def lmout_s15_538 : LagrangeMoutCert := ⟨(480000000 : ℚ), (81 : ℚ) / 1000, (811 : ℚ) / 10000, 4, (1 : ℚ) / 5317279107⟩
def lmout_s15_539 : LagrangeMoutCert := ⟨(490000000 : ℚ), (101 : ℚ) / 1250, (809 : ℚ) / 10000, 4, (1 : ℚ) / 5408893128⟩
def lmout_s15_540 : LagrangeMoutCert := ⟨(500000000 : ℚ), (403 : ℚ) / 5000, (807 : ℚ) / 10000, 4, (1 : ℚ) / 5500244769⟩
def lmout_s15_541 : LagrangeMoutCert := ⟨(510000000 : ℚ), (201 : ℚ) / 2500, (161 : ℚ) / 2000, 4, (1 : ℚ) / 5591340612⟩
def lmout_s15_542 : LagrangeMoutCert := ⟨(520000000 : ℚ), (401 : ℚ) / 5000, (803 : ℚ) / 10000, 4, (1 : ℚ) / 5682189622⟩
def lmout_s15_543 : LagrangeMoutCert := ⟨(530000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 5772628540⟩
def lmout_s15_544 : LagrangeMoutCert := ⟨(540000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 5862939481⟩
def lmout_s15_545 : LagrangeMoutCert := ⟨(550000000 : ℚ), (797 : ℚ) / 10000, (399 : ℚ) / 5000, 4, (1 : ℚ) / 5953022160⟩
def lmout_s15_546 : LagrangeMoutCert := ⟨(560000000 : ℚ), (159 : ℚ) / 2000, (199 : ℚ) / 2500, 4, (1 : ℚ) / 6042894058⟩
def lmout_s15_547 : LagrangeMoutCert := ⟨(570000000 : ℚ), (793 : ℚ) / 10000, (397 : ℚ) / 5000, 4, (1 : ℚ) / 6132574724⟩
def lmout_s15_548 : LagrangeMoutCert := ⟨(580000000 : ℚ), (99 : ℚ) / 1250, (793 : ℚ) / 10000, 4, (1 : ℚ) / 6221813435⟩
def lmout_s15_549 : LagrangeMoutCert := ⟨(590000000 : ℚ), (79 : ℚ) / 1000, (791 : ℚ) / 10000, 4, (1 : ℚ) / 6310993833⟩
def lmout_s15_550 : LagrangeMoutCert := ⟨(600000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 6400029858⟩
def lmout_s15_551 : LagrangeMoutCert := ⟨(610000000 : ℚ), (787 : ℚ) / 10000, (197 : ℚ) / 2500, 4, (1 : ℚ) / 6488609468⟩
def lmout_s15_552 : LagrangeMoutCert := ⟨(620000000 : ℚ), (157 : ℚ) / 2000, (393 : ℚ) / 5000, 4, (1 : ℚ) / 6577192334⟩
def lmout_s15_553 : LagrangeMoutCert := ⟨(630000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 6665413291⟩
def lmout_s15_554 : LagrangeMoutCert := ⟨(640000000 : ℚ), (391 : ℚ) / 5000, (783 : ℚ) / 10000, 4, (1 : ℚ) / 6753575480⟩
def lmout_s15_555 : LagrangeMoutCert := ⟨(650000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 6841415471⟩
def lmout_s15_556 : LagrangeMoutCert := ⟨(660000000 : ℚ), (779 : ℚ) / 10000, (39 : ℚ) / 500, 4, (1 : ℚ) / 6929199695⟩
def lmout_s15_557 : LagrangeMoutCert := ⟨(670000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 7016644013⟩
def lmout_s15_558 : LagrangeMoutCert := ⟨(680000000 : ℚ), (97 : ℚ) / 1250, (777 : ℚ) / 10000, 4, (1 : ℚ) / 7104102733⟩
def lmout_s15_559 : LagrangeMoutCert := ⟨(690000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 7191144029⟩
def lmout_s15_560 : LagrangeMoutCert := ⟨(700000000 : ℚ), (387 : ℚ) / 5000, (31 : ℚ) / 400, 4, (1 : ℚ) / 7278102725⟩
def lmout_s15_561 : LagrangeMoutCert := ⟨(710000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 7364976999⟩
def lmout_s15_562 : LagrangeMoutCert := ⟨(720000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 7451522645⟩
def lmout_s15_563 : LagrangeMoutCert := ⟨(730000000 : ℚ), (77 : ℚ) / 1000, (771 : ℚ) / 10000, 4, (1 : ℚ) / 7537968697⟩
def lmout_s15_564 : LagrangeMoutCert := ⟨(740000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 7624362003⟩
def lmout_s15_565 : LagrangeMoutCert := ⟨(760000000 : ℚ), (383 : ℚ) / 5000, (767 : ℚ) / 10000, 4, (1 : ℚ) / 7796324096⟩
def lmout_s15_566 : LagrangeMoutCert := ⟨(770000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 7882364808⟩
def lmout_s15_567 : LagrangeMoutCert := ⟨(780000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 7967897347⟩
def lmout_s15_568 : LagrangeMoutCert := ⟨(790000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 8053312613⟩
def lmout_s15_569 : LagrangeMoutCert := ⟨(800000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 8138606856⟩
def lmout_s15_570 : LagrangeMoutCert := ⟨(810000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 8223776736⟩
def lmout_s15_571 : LagrangeMoutCert := ⟨(820000000 : ℚ), (759 : ℚ) / 10000, (19 : ℚ) / 250, 4, (1 : ℚ) / 8308819322⟩
def lmout_s15_572 : LagrangeMoutCert := ⟨(830000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 8393947549⟩
def lmout_s15_573 : LagrangeMoutCert := ⟨(850000000 : ℚ), (151 : ℚ) / 2000, (189 : ℚ) / 2500, 4, (1 : ℚ) / 8563201483⟩
def lmout_s15_574 : LagrangeMoutCert := ⟨(860000000 : ℚ), (377 : ℚ) / 5000, (151 : ℚ) / 2000, 4, (1 : ℚ) / 8647640950⟩
def lmout_s15_575 : LagrangeMoutCert := ⟨(870000000 : ℚ), (753 : ℚ) / 10000, (377 : ℚ) / 5000, 4, (1 : ℚ) / 8731954265⟩
def lmout_s15_576 : LagrangeMoutCert := ⟨(880000000 : ℚ), (47 : ℚ) / 625, (753 : ℚ) / 10000, 4, (1 : ℚ) / 8816141042⟩
def lmout_s15_577 : LagrangeMoutCert := ⟨(890000000 : ℚ), (751 : ℚ) / 10000, (47 : ℚ) / 625, 4, (1 : ℚ) / 8900201271⟩
def lmout_s15_578 : LagrangeMoutCert := ⟨(900000000 : ℚ), (3 : ℚ) / 40, (751 : ℚ) / 10000, 4, (1 : ℚ) / 8984135309⟩
def lmout_s15_579 : LagrangeMoutCert := ⟨(910000000 : ℚ), (749 : ℚ) / 10000, (3 : ℚ) / 40, 4, (1 : ℚ) / 9067943882⟩
def lmout_s15_580 : LagrangeMoutCert := ⟨(920000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 9151628078⟩
def lmout_s15_581 : LagrangeMoutCert := ⟨(930000000 : ℚ), (747 : ℚ) / 10000, (187 : ℚ) / 2500, 4, (1 : ℚ) / 9235189340⟩
def lmout_s15_582 : LagrangeMoutCert := ⟨(940000000 : ℚ), (373 : ℚ) / 5000, (747 : ℚ) / 10000, 4, (1 : ℚ) / 9318629464⟩
def lmout_s15_583 : LagrangeMoutCert := ⟨(950000000 : ℚ), (149 : ℚ) / 2000, (373 : ℚ) / 5000, 4, (1 : ℚ) / 9401950590⟩
def lmout_s15_584 : LagrangeMoutCert := ⟨(960000000 : ℚ), (93 : ℚ) / 1250, (149 : ℚ) / 2000, 4, (1 : ℚ) / 9485155203⟩
def lmout_s15_585 : LagrangeMoutCert := ⟨(970000000 : ℚ), (743 : ℚ) / 10000, (93 : ℚ) / 1250, 4, (1 : ℚ) / 9568246121⟩
def lmout_s15_586 : LagrangeMoutCert := ⟨(990000000 : ℚ), (741 : ℚ) / 10000, (371 : ℚ) / 5000, 4, (1 : ℚ) / 9734099804⟩
def lmout_s15_587 : LagrangeMoutCert := ⟨(1000000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 9816869842⟩
def lmout_s15_588 : LagrangeMoutCert := ⟨(1100000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 10638028212⟩
def lmout_s15_589 : LagrangeMoutCert := ⟨(1200000000 : ℚ), (181 : ℚ) / 2500, (29 : ℚ) / 400, 4, (1 : ℚ) / 11449285286⟩
def lmout_s15_590 : LagrangeMoutCert := ⟨(1300000000 : ℚ), (717 : ℚ) / 10000, (359 : ℚ) / 5000, 4, (1 : ℚ) / 12251537118⟩
def lmout_s15_591 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (71 : ℚ) / 1000, (711 : ℚ) / 10000, 4, (1 : ℚ) / 13045767523⟩
def lmout_s15_592 : LagrangeMoutCert := ⟨(1500000000 : ℚ), (44 : ℚ) / 625, (141 : ℚ) / 2000, 4, (1 : ℚ) / 13832434080⟩
def lmout_s15_593 : LagrangeMoutCert := ⟨(1600000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 14612698603⟩
def lmout_s15_594 : LagrangeMoutCert := ⟨(1700000000 : ℚ), (693 : ℚ) / 10000, (347 : ℚ) / 5000, 4, (1 : ℚ) / 15386035426⟩
def lmout_s15_595 : LagrangeMoutCert := ⟨(1800000000 : ℚ), (43 : ℚ) / 625, (689 : ℚ) / 10000, 4, (1 : ℚ) / 16153925638⟩
def lmout_s15_596 : LagrangeMoutCert := ⟨(1900000000 : ℚ), (171 : ℚ) / 2500, (137 : ℚ) / 2000, 4, (1 : ℚ) / 16915752101⟩
def lmout_s15_597 : LagrangeMoutCert := ⟨(2000000000 : ℚ), (679 : ℚ) / 10000, (17 : ℚ) / 250, 4, (1 : ℚ) / 17673622764⟩
def lmout_s15_598 : LagrangeMoutCert := ⟨(2100000000 : ℚ), (27 : ℚ) / 400, (169 : ℚ) / 2500, 4, (1 : ℚ) / 18425946759⟩
def lmout_s15_599 : LagrangeMoutCert := ⟨(2200000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 19174149904⟩
def lmout_s15_600 : LagrangeMoutCert := ⟨(2300000000 : ℚ), (167 : ℚ) / 2500, (669 : ℚ) / 10000, 4, (1 : ℚ) / 19917041392⟩
def lmout_s15_601 : LagrangeMoutCert := ⟨(2400000000 : ℚ), (83 : ℚ) / 1250, (133 : ℚ) / 2000, 4, (1 : ℚ) / 20657261426⟩
def lmout_s15_602 : LagrangeMoutCert := ⟨(2500000000 : ℚ), (661 : ℚ) / 10000, (331 : ℚ) / 5000, 4, (1 : ℚ) / 21392709720⟩
def lmout_s15_603 : LagrangeMoutCert := ⟨(2600000000 : ℚ), (329 : ℚ) / 5000, (659 : ℚ) / 10000, 4, (1 : ℚ) / 22124851578⟩
def lmout_s15_604 : LagrangeMoutCert := ⟨(2700000000 : ℚ), (131 : ℚ) / 2000, (41 : ℚ) / 625, 4, (1 : ℚ) / 22853646202⟩
def lmout_s15_605 : LagrangeMoutCert := ⟨(2800000000 : ℚ), (163 : ℚ) / 2500, (653 : ℚ) / 10000, 4, (1 : ℚ) / 23579182679⟩
def lmout_s15_606 : LagrangeMoutCert := ⟨(2900000000 : ℚ), (649 : ℚ) / 10000, (13 : ℚ) / 200, 4, (1 : ℚ) / 24301674362⟩
def lmout_s15_607 : LagrangeMoutCert := ⟨(3000000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 25021452898⟩
def lmout_s15_608 : LagrangeMoutCert := ⟨(3100000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 25737359690⟩
def lmout_s15_609 : LagrangeMoutCert := ⟨(3200000000 : ℚ), (641 : ℚ) / 10000, (321 : ℚ) / 5000, 4, (1 : ℚ) / 26451402201⟩
def lmout_s15_610 : LagrangeMoutCert := ⟨(3300000000 : ℚ), (639 : ℚ) / 10000, (8 : ℚ) / 125, 4, (1 : ℚ) / 27162073061⟩
def lmout_s15_611 : LagrangeMoutCert := ⟨(3400000000 : ℚ), (159 : ℚ) / 2500, (637 : ℚ) / 10000, 4, (1 : ℚ) / 27871341424⟩
def lmout_s15_612 : LagrangeMoutCert := ⟨(3500000000 : ℚ), (317 : ℚ) / 5000, (127 : ℚ) / 2000, 4, (1 : ℚ) / 28576780973⟩
def lmout_s15_613 : LagrangeMoutCert := ⟨(3600000000 : ℚ), (79 : ℚ) / 1250, (633 : ℚ) / 10000, 4, (1 : ℚ) / 29280146239⟩
def lmout_s15_614 : LagrangeMoutCert := ⟨(3700000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 29981365583⟩
def lmout_s15_615 : LagrangeMoutCert := ⟨(3800000000 : ℚ), (157 : ℚ) / 2500, (629 : ℚ) / 10000, 4, (1 : ℚ) / 30680411262⟩
def lmout_s15_616 : LagrangeMoutCert := ⟨(3900000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 31377298297⟩
def lmout_s15_617 : LagrangeMoutCert := ⟨(4000000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 32072083248⟩
def lmout_s15_618 : LagrangeMoutCert := ⟨(4100000000 : ℚ), (311 : ℚ) / 5000, (623 : ℚ) / 10000, 4, (1 : ℚ) / 32764862922⟩
def lmout_s15_619 : LagrangeMoutCert := ⟨(4200000000 : ℚ), (31 : ℚ) / 500, (621 : ℚ) / 10000, 4, (1 : ℚ) / 33455773024⟩
def lmout_s15_620 : LagrangeMoutCert := ⟨(4300000000 : ℚ), (309 : ℚ) / 5000, (619 : ℚ) / 10000, 4, (1 : ℚ) / 34144986772⟩
def lmout_s15_621 : LagrangeMoutCert := ⟨(4400000000 : ℚ), (77 : ℚ) / 1250, (617 : ℚ) / 10000, 4, (1 : ℚ) / 34832713495⟩
def lmout_s15_622 : LagrangeMoutCert := ⟨(4500000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 35516785969⟩
def lmout_s15_623 : LagrangeMoutCert := ⟨(4600000000 : ℚ), (613 : ℚ) / 10000, (307 : ℚ) / 5000, 4, (1 : ℚ) / 36200482175⟩
def lmout_s15_624 : LagrangeMoutCert := ⟨(4700000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 36883220426⟩
def lmout_s15_625 : LagrangeMoutCert := ⟨(4800000000 : ℚ), (61 : ℚ) / 1000, (611 : ℚ) / 10000, 4, (1 : ℚ) / 37562127907⟩
def lmout_s15_626 : LagrangeMoutCert := ⟨(4900000000 : ℚ), (38 : ℚ) / 625, (609 : ℚ) / 10000, 4, (1 : ℚ) / 38241361161⟩
def lmout_s15_627 : LagrangeMoutCert := ⟨(5000000000 : ℚ), (607 : ℚ) / 10000, (38 : ℚ) / 625, 4, (1 : ℚ) / 38917486269⟩
def lmout_s15_628 : LagrangeMoutCert := ⟨(5100000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 39593633110⟩
def lmout_s15_629 : LagrangeMoutCert := ⟨(5200000000 : ℚ), (151 : ℚ) / 2500, (121 : ℚ) / 2000, 4, (1 : ℚ) / 40266700040⟩
def lmout_s15_630 : LagrangeMoutCert := ⟨(5300000000 : ℚ), (301 : ℚ) / 5000, (603 : ℚ) / 10000, 4, (1 : ℚ) / 40940347807⟩
def lmout_s15_631 : LagrangeMoutCert := ⟨(5400000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 41610205379⟩
def lmout_s15_632 : LagrangeMoutCert := ⟨(5500000000 : ℚ), (3 : ℚ) / 50, (601 : ℚ) / 10000, 4, (1 : ℚ) / 42279595301⟩
def lmout_s15_633 : LagrangeMoutCert := ⟨(5600000000 : ℚ), (299 : ℚ) / 5000, (599 : ℚ) / 10000, 4, (1 : ℚ) / 42948716972⟩
def lmout_s15_634 : LagrangeMoutCert := ⟨(5700000000 : ℚ), (597 : ℚ) / 10000, (299 : ℚ) / 5000, 4, (1 : ℚ) / 43614734968⟩
def lmout_s15_635 : LagrangeMoutCert := ⟨(5900000000 : ℚ), (297 : ℚ) / 5000, (119 : ℚ) / 2000, 4, (1 : ℚ) / 44945987907⟩
def lmout_s15_636 : LagrangeMoutCert := ⟨(6000000000 : ℚ), (593 : ℚ) / 10000, (297 : ℚ) / 5000, 4, (1 : ℚ) / 45608007000⟩
def lmout_s15_637 : LagrangeMoutCert := ⟨(6100000000 : ℚ), (37 : ℚ) / 625, (593 : ℚ) / 10000, 4, (1 : ℚ) / 46269203213⟩
def lmout_s15_638 : LagrangeMoutCert := ⟨(6200000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 46929516857⟩
def lmout_s15_639 : LagrangeMoutCert := ⟨(6300000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 47588895173⟩
def lmout_s15_640 : LagrangeMoutCert := ⟨(6400000000 : ℚ), (147 : ℚ) / 2500, (589 : ℚ) / 10000, 4, (1 : ℚ) / 48249135134⟩
def lmout_s15_641 : LagrangeMoutCert := ⟨(6500000000 : ℚ), (587 : ℚ) / 10000, (147 : ℚ) / 2500, 4, (1 : ℚ) / 48905525994⟩
def lmout_s15_642 : LagrangeMoutCert := ⟨(6600000000 : ℚ), (293 : ℚ) / 5000, (587 : ℚ) / 10000, 4, (1 : ℚ) / 49560983607⟩
def lmout_s15_643 : LagrangeMoutCert := ⟨(6700000000 : ℚ), (117 : ℚ) / 2000, (293 : ℚ) / 5000, 4, (1 : ℚ) / 50215485626⟩
def lmout_s15_644 : LagrangeMoutCert := ⟨(6800000000 : ℚ), (73 : ℚ) / 1250, (117 : ℚ) / 2000, 4, (1 : ℚ) / 50869016198⟩
def lmout_s15_645 : LagrangeMoutCert := ⟨(6900000000 : ℚ), (583 : ℚ) / 10000, (73 : ℚ) / 1250, 4, (1 : ℚ) / 51521565884⟩
def lmout_s15_646 : LagrangeMoutCert := ⟨(7000000000 : ℚ), (291 : ℚ) / 5000, (583 : ℚ) / 10000, 4, (1 : ℚ) / 52173131571⟩
def lmout_s15_647 : LagrangeMoutCert := ⟨(7100000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 52823716384⟩
def lmout_s15_648 : LagrangeMoutCert := ⟨(7200000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 53473329589⟩
def lmout_s15_649 : LagrangeMoutCert := ⟨(7300000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 54121986497⟩
def lmout_s15_650 : LagrangeMoutCert := ⟨(7400000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 54769708364⟩
def lmout_s15_651 : LagrangeMoutCert := ⟨(7500000000 : ℚ), (577 : ℚ) / 10000, (289 : ℚ) / 5000, 4, (1 : ℚ) / 55416522286⟩
def lmout_s15_652 : LagrangeMoutCert := ⟨(7600000000 : ℚ), (36 : ℚ) / 625, (577 : ℚ) / 10000, 4, (1 : ℚ) / 56062461099⟩
def lmout_s15_653 : LagrangeMoutCert := ⟨(7800000000 : ℚ), (287 : ℚ) / 5000, (23 : ℚ) / 400, 4, (1 : ℚ) / 57351872767⟩
def lmout_s15_654 : LagrangeMoutCert := ⟨(7900000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 57995439006⟩
def lmout_s15_655 : LagrangeMoutCert := ⟨(8000000000 : ℚ), (143 : ℚ) / 2500, (573 : ℚ) / 10000, 4, (1 : ℚ) / 58638316682⟩
def lmout_s15_656 : LagrangeMoutCert := ⟨(8100000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 59280565691⟩
def lmout_s15_657 : LagrangeMoutCert := ⟨(8200000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 59917618662⟩
def lmout_s15_658 : LagrangeMoutCert := ⟨(8300000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 60557246216⟩
def lmout_s15_659 : LagrangeMoutCert := ⟨(8400000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 61196293963⟩
def lmout_s15_660 : LagrangeMoutCert := ⟨(8700000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 63110763189⟩
def lmout_s15_661 : LagrangeMoutCert := ⟨(8800000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 63742967709⟩
def lmout_s15_662 : LagrangeMoutCert := ⟨(8900000000 : ℚ), (113 : ℚ) / 2000, (283 : ℚ) / 5000, 4, (1 : ℚ) / 64377956682⟩
def lmout_s15_663 : LagrangeMoutCert := ⟨(9000000000 : ℚ), (141 : ℚ) / 2500, (113 : ℚ) / 2000, 4, (1 : ℚ) / 65012733796⟩
def lmout_s15_664 : LagrangeMoutCert := ⟨(9100000000 : ℚ), (563 : ℚ) / 10000, (141 : ℚ) / 2500, 4, (1 : ℚ) / 65647402842⟩
def lmout_s15_665 : LagrangeMoutCert := ⟨(9400000000 : ℚ), (561 : ℚ) / 10000, (281 : ℚ) / 5000, 4, (1 : ℚ) / 67541334015⟩
def lmout_s15_666 : LagrangeMoutCert := ⟨(9700000000 : ℚ), (559 : ℚ) / 10000, (7 : ℚ) / 125, 4, (1 : ℚ) / 69429726227⟩
def lmout_s15_667 : LagrangeMoutCert := ⟨(9800000000 : ℚ), (279 : ℚ) / 5000, (559 : ℚ) / 10000, 4, (1 : ℚ) / 70059263825⟩
def lmout_s15_668 : LagrangeMoutCert := ⟨(9900000000 : ℚ), (557 : ℚ) / 10000, (279 : ℚ) / 5000, 4, (1 : ℚ) / 70689307468⟩
def lmout_s15_669 : LagrangeMoutCert := ⟨(10000000000 : ℚ), (557 : ℚ) / 10000, (279 : ℚ) / 5000, 4, (1 : ℚ) / 71312365757⟩
def lmout_s15_670 : LagrangeMoutCert := ⟨(11000000000 : ℚ), (11 : ℚ) / 200, (551 : ℚ) / 10000, 4, (1 : ℚ) / 77548783290⟩
def lmout_s15_671 : LagrangeMoutCert := ⟨(12000000000 : ℚ), (34 : ℚ) / 625, (109 : ℚ) / 2000, 4, (1 : ℚ) / 83725234620⟩
def lmout_s15_672 : LagrangeMoutCert := ⟨(13000000000 : ℚ), (539 : ℚ) / 10000, (27 : ℚ) / 500, 4, (1 : ℚ) / 89844759050⟩
def lmout_s15_673 : LagrangeMoutCert := ⟨(14000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 95919357429⟩
def lmout_s15_674 : LagrangeMoutCert := ⟨(15000000000 : ℚ), (529 : ℚ) / 10000, (53 : ℚ) / 1000, 4, (1 : ℚ) / 101954934671⟩
def lmout_s15_675 : LagrangeMoutCert := ⟨(16000000000 : ℚ), (21 : ℚ) / 400, (263 : ℚ) / 5000, 4, (1 : ℚ) / 107941787488⟩
def lmout_s15_676 : LagrangeMoutCert := ⟨(17000000000 : ℚ), (521 : ℚ) / 10000, (261 : ℚ) / 5000, 4, (1 : ℚ) / 113895345551⟩
def lmout_s15_677 : LagrangeMoutCert := ⟨(18000000000 : ℚ), (259 : ℚ) / 5000, (519 : ℚ) / 10000, 4, (1 : ℚ) / 119807968752⟩
def lmout_s15_678 : LagrangeMoutCert := ⟨(19000000000 : ℚ), (257 : ℚ) / 5000, (103 : ℚ) / 2000, 4, (1 : ℚ) / 125696592785⟩
def lmout_s15_679 : LagrangeMoutCert := ⟨(20000000000 : ℚ), (511 : ℚ) / 10000, (32 : ℚ) / 625, 4, (1 : ℚ) / 131548823875⟩
def lmout_s15_680 : LagrangeMoutCert := ⟨(21000000000 : ℚ), (127 : ℚ) / 2500, (509 : ℚ) / 10000, 4, (1 : ℚ) / 137374663052⟩
def lmout_s15_681 : LagrangeMoutCert := ⟨(22000000000 : ℚ), (101 : ℚ) / 2000, (253 : ℚ) / 5000, 4, (1 : ℚ) / 143174601381⟩
def lmout_s15_682 : LagrangeMoutCert := ⟨(23000000000 : ℚ), (251 : ℚ) / 5000, (503 : ℚ) / 10000, 4, (1 : ℚ) / 148951296709⟩
def lmout_s15_683 : LagrangeMoutCert := ⟨(24000000000 : ℚ), (499 : ℚ) / 10000, (1 : ℚ) / 20, 4, (1 : ℚ) / 154709448014⟩
def lmout_s15_684 : LagrangeMoutCert := ⟨(25000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 160426233883⟩
def lmout_s15_685 : LagrangeMoutCert := ⟨(26000000000 : ℚ), (99 : ℚ) / 2000, (31 : ℚ) / 625, 4, (1 : ℚ) / 166130095139⟩
def lmout_s15_686 : LagrangeMoutCert := ⟨(27000000000 : ℚ), (123 : ℚ) / 2500, (493 : ℚ) / 10000, 4, (1 : ℚ) / 171820995104⟩
def lmout_s15_687 : LagrangeMoutCert := ⟨(29000000000 : ℚ), (61 : ℚ) / 1250, (489 : ℚ) / 10000, 4, (1 : ℚ) / 183125735110⟩
def lmout_s15_688 : LagrangeMoutCert := ⟨(30000000000 : ℚ), (243 : ℚ) / 5000, (487 : ℚ) / 10000, 4, (1 : ℚ) / 188752754883⟩
def lmout_s15_689 : LagrangeMoutCert := ⟨(32000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 199957399413⟩
def lmout_s15_690 : LagrangeMoutCert := ⟨(33000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 205537674409⟩
def lmout_s15_691 : LagrangeMoutCert := ⟨(34000000000 : ℚ), (239 : ℚ) / 5000, (479 : ℚ) / 10000, 4, (1 : ℚ) / 211106133984⟩
def lmout_s15_692 : LagrangeMoutCert := ⟨(35000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 216639849565⟩
def lmout_s15_693 : LagrangeMoutCert := ⟨(36000000000 : ℚ), (19 : ℚ) / 400, (119 : ℚ) / 2500, 4, (1 : ℚ) / 222174418180⟩
def lmout_s15_694 : LagrangeMoutCert := ⟨(38000000000 : ℚ), (59 : ℚ) / 1250, (473 : ℚ) / 10000, 4, (1 : ℚ) / 233194279764⟩
def lmout_s15_695 : LagrangeMoutCert := ⟨(39000000000 : ℚ), (47 : ℚ) / 1000, (471 : ℚ) / 10000, 4, (1 : ℚ) / 238696545584⟩
def lmout_s15_696 : LagrangeMoutCert := ⟨(41000000000 : ℚ), (467 : ℚ) / 10000, (117 : ℚ) / 2500, 4, (1 : ℚ) / 249645441883⟩
def lmout_s15_697 : LagrangeMoutCert := ⟨(43000000000 : ℚ), (93 : ℚ) / 2000, (233 : ℚ) / 5000, 4, (1 : ℚ) / 260525552468⟩
def lmout_s15_698 : LagrangeMoutCert := ⟨(45000000000 : ℚ), (231 : ℚ) / 5000, (463 : ℚ) / 10000, 4, (1 : ℚ) / 271380531770⟩
def lmout_s15_699 : LagrangeMoutCert := ⟨(48000000000 : ℚ), (229 : ℚ) / 5000, (459 : ℚ) / 10000, 4, (1 : ℚ) / 287589561455⟩
def lmout_s15_700 : LagrangeMoutCert := ⟨(49000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 292960864549⟩
def lmout_s15_701 : LagrangeMoutCert := ⟨(50000000000 : ℚ), (57 : ℚ) / 1250, (457 : ℚ) / 10000, 4, (1 : ℚ) / 298325234765⟩
def lmout_s15_702 : LagrangeMoutCert := ⟨(55000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 325028163250⟩
def lmout_s15_703 : LagrangeMoutCert := ⟨(59000000000 : ℚ), (447 : ℚ) / 10000, (28 : ℚ) / 625, 4, (1 : ℚ) / 346241020277⟩
def lmout_s15_704 : LagrangeMoutCert := ⟨(60000000000 : ℚ), (223 : ℚ) / 5000, (447 : ℚ) / 10000, 4, (1 : ℚ) / 351525039163⟩
def lmout_s15_705 : LagrangeMoutCert := ⟨(61000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 356802329420⟩
def lmout_s15_706 : LagrangeMoutCert := ⟨(63000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 367339409019⟩
def lmout_s15_707 : LagrangeMoutCert := ⟨(64000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 372600775568⟩
def lmout_s15_708 : LagrangeMoutCert := ⟨(69000000000 : ℚ), (219 : ℚ) / 5000, (439 : ℚ) / 10000, 4, (1 : ℚ) / 398761898845⟩
def lmout_s15_709 : LagrangeMoutCert := ⟨(70000000000 : ℚ), (437 : ℚ) / 10000, (219 : ℚ) / 5000, 4, (1 : ℚ) / 403990461002⟩
def lmout_s15_710 : LagrangeMoutCert := ⟨(71000000000 : ℚ), (437 : ℚ) / 10000, (219 : ℚ) / 5000, 4, (1 : ℚ) / 409171059938⟩
def lmout_s15_711 : LagrangeMoutCert := ⟨(72000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 414372677152⟩
def lmout_s15_712 : LagrangeMoutCert := ⟨(73000000000 : ℚ), (87 : ℚ) / 2000, (109 : ℚ) / 2500, 4, (1 : ℚ) / 419576293918⟩
def lmout_s15_713 : LagrangeMoutCert := ⟨(74000000000 : ℚ), (217 : ℚ) / 5000, (87 : ℚ) / 2000, 4, (1 : ℚ) / 424783505015⟩
def lmout_s15_714 : LagrangeMoutCert := ⟨(76000000000 : ℚ), (433 : ℚ) / 10000, (217 : ℚ) / 5000, 4, (1 : ℚ) / 435118644627⟩
def lmout_s15_715 : LagrangeMoutCert := ⟨(81000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 460964244579⟩
def lmout_s15_716 : LagrangeMoutCert := ⟨(83000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 471219144693⟩
def lmout_s15_717 : LagrangeMoutCert := ⟨(85000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 481466637209⟩
def lmout_s15_718 : LagrangeMoutCert := ⟨(87000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 491704227824⟩
def lmout_s15_719 : LagrangeMoutCert := ⟨(88000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 496831414864⟩
def lmout_s15_720 : LagrangeMoutCert := ⟨(90000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 507035328813⟩
def lmout_s15_721 : LagrangeMoutCert := ⟨(91000000000 : ℚ), (423 : ℚ) / 10000, (53 : ℚ) / 1250, 4, (1 : ℚ) / 512164991771⟩
def lmout_s15_722 : LagrangeMoutCert := ⟨(93000000000 : ℚ), (211 : ℚ) / 5000, (423 : ℚ) / 10000, 4, (1 : ℚ) / 522337381132⟩
def lmout_s15_723 : LagrangeMoutCert := ⟨(94000000000 : ℚ), (211 : ℚ) / 5000, (423 : ℚ) / 10000, 4, (1 : ℚ) / 527402146443⟩
def lmout_s15_724 : LagrangeMoutCert := ⟨(99000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 552770671298⟩
def lmout_s15_725 : LagrangeMoutCert := ⟨(100000000000 : ℚ), (209 : ℚ) / 5000, (419 : ℚ) / 10000, 4, (1 : ℚ) / 557872435406⟩
def lmout_s15_726 : LagrangeMoutCert := ⟨(110000000000 : ℚ), (413 : ℚ) / 10000, (207 : ℚ) / 5000, 4, (1 : ℚ) / 608270190106⟩
def lmout_s15_727 : LagrangeMoutCert := ⟨(120000000000 : ℚ), (409 : ℚ) / 10000, (41 : ℚ) / 1000, 4, (1 : ℚ) / 658231442991⟩
def lmout_s15_728 : LagrangeMoutCert := ⟨(130000000000 : ℚ), (81 : ℚ) / 2000, (203 : ℚ) / 5000, 4, (1 : ℚ) / 707908039502⟩
def lmout_s15_729 : LagrangeMoutCert := ⟨(140000000000 : ℚ), (401 : ℚ) / 10000, (201 : ℚ) / 5000, 4, (1 : ℚ) / 757319828547⟩
def lmout_s15_730 : LagrangeMoutCert := ⟨(150000000000 : ℚ), (199 : ℚ) / 5000, (399 : ℚ) / 10000, 4, (1 : ℚ) / 806377700311⟩
def lmout_s15_731 : LagrangeMoutCert := ⟨(160000000000 : ℚ), (79 : ℚ) / 2000, (99 : ℚ) / 2500, 4, (1 : ℚ) / 855219552109⟩
def lmout_s15_732 : LagrangeMoutCert := ⟨(170000000000 : ℚ), (49 : ℚ) / 1250, (393 : ℚ) / 10000, 4, (1 : ℚ) / 903828432812⟩
def lmout_s15_733 : LagrangeMoutCert := ⟨(180000000000 : ℚ), (389 : ℚ) / 10000, (39 : ℚ) / 1000, 4, (1 : ℚ) / 952227854004⟩
def lmout_s15_734 : LagrangeMoutCert := ⟨(190000000000 : ℚ), (193 : ℚ) / 5000, (387 : ℚ) / 10000, 4, (1 : ℚ) / 1000479066726⟩
def lmout_s15_735 : LagrangeMoutCert := ⟨(200000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 1048399556379⟩
def lmout_s15_736 : LagrangeMoutCert := ⟨(210000000000 : ℚ), (381 : ℚ) / 10000, (191 : ℚ) / 5000, 4, (1 : ℚ) / 1096362747048⟩
def lmout_s15_737 : LagrangeMoutCert := ⟨(230000000000 : ℚ), (377 : ℚ) / 10000, (189 : ℚ) / 5000, 4, (1 : ℚ) / 1191397413916⟩
def lmout_s15_738 : LagrangeMoutCert := ⟨(250000000000 : ℚ), (373 : ℚ) / 10000, (187 : ℚ) / 5000, 4, (1 : ℚ) / 1285943589509⟩
def lmout_s15_739 : LagrangeMoutCert := ⟨(260000000000 : ℚ), (371 : ℚ) / 10000, (93 : ℚ) / 2500, 4, (1 : ℚ) / 1333066855068⟩
def lmout_s15_740 : LagrangeMoutCert := ⟨(280000000000 : ℚ), (23 : ℚ) / 625, (369 : ℚ) / 10000, 4, (1 : ℚ) / 1426609186380⟩
def lmout_s15_741 : LagrangeMoutCert := ⟨(300000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 1519777837055⟩
def lmout_s15_742 : LagrangeMoutCert := ⟨(310000000000 : ℚ), (363 : ℚ) / 10000, (91 : ℚ) / 2500, 4, (1 : ℚ) / 1566405531978⟩
def lmout_s15_743 : LagrangeMoutCert := ⟨(330000000000 : ℚ), (361 : ℚ) / 10000, (181 : ℚ) / 5000, 4, (1 : ℚ) / 1658717198446⟩
def lmout_s15_744 : LagrangeMoutCert := ⟨(360000000000 : ℚ), (357 : ℚ) / 10000, (179 : ℚ) / 5000, 4, (1 : ℚ) / 1796788358334⟩
def lmout_s15_745 : LagrangeMoutCert := ⟨(370000000000 : ℚ), (89 : ℚ) / 2500, (357 : ℚ) / 10000, 4, (1 : ℚ) / 1842625032239⟩
def lmout_s15_746 : LagrangeMoutCert := ⟨(390000000000 : ℚ), (353 : ℚ) / 10000, (177 : ℚ) / 5000, 4, (1 : ℚ) / 1934185515116⟩
def lmout_s15_747 : LagrangeMoutCert := ⟨(410000000000 : ℚ), (351 : ℚ) / 10000, (22 : ℚ) / 625, 4, (1 : ℚ) / 2025191862439⟩
def lmout_s15_748 : LagrangeMoutCert := ⟨(430000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 2115945176858⟩
def lmout_s15_749 : LagrangeMoutCert := ⟨(450000000000 : ℚ), (347 : ℚ) / 10000, (87 : ℚ) / 2500, 4, (1 : ℚ) / 2206441139770⟩
def lmout_s15_750 : LagrangeMoutCert := ⟨(460000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 2251599966045⟩
def lmout_s15_751 : LagrangeMoutCert := ⟨(470000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 2296707098111⟩
def lmout_s15_752 : LagrangeMoutCert := ⟨(490000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 2386800468286⟩
def lmout_s15_753 : LagrangeMoutCert := ⟨(500000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 2431808177030⟩
def lmout_s15_754 : LagrangeMoutCert := ⟨(530000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 2565739798290⟩
def lmout_s15_755 : LagrangeMoutCert := ⟨(550000000000 : ℚ), (169 : ℚ) / 5000, (339 : ℚ) / 10000, 4, (1 : ℚ) / 2655297823372⟩
def lmout_s15_756 : LagrangeMoutCert := ⟨(570000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 2743938434961⟩
def lmout_s15_757 : LagrangeMoutCert := ⟨(580000000000 : ℚ), (21 : ℚ) / 625, (337 : ℚ) / 10000, 4, (1 : ℚ) / 2788524194639⟩
def lmout_s15_758 : LagrangeMoutCert := ⟨(620000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 2965949239351⟩
def lmout_s15_759 : LagrangeMoutCert := ⟨(640000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 3053951497788⟩
def lmout_s15_760 : LagrangeMoutCert := ⟨(650000000000 : ℚ), (331 : ℚ) / 10000, (83 : ℚ) / 2500, 4, (1 : ℚ) / 3098414495869⟩
def lmout_s15_761 : LagrangeMoutCert := ⟨(660000000000 : ℚ), (331 : ℚ) / 10000, (83 : ℚ) / 2500, 4, (1 : ℚ) / 3141926964686⟩
def lmout_s15_762 : LagrangeMoutCert := ⟨(670000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 3186166194643⟩
def lmout_s15_763 : LagrangeMoutCert := ⟨(680000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 3229837788689⟩
def lmout_s15_764 : LagrangeMoutCert := ⟨(690000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 3273857386705⟩
def lmout_s15_765 : LagrangeMoutCert := ⟨(720000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 3405569333851⟩
def lmout_s15_766 : LagrangeMoutCert := ⟨(740000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 3492898878413⟩
def lmout_s15_767 : LagrangeMoutCert := ⟨(750000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 3536313852609⟩
def lmout_s15_768 : LagrangeMoutCert := ⟨(760000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 3580119018464⟩
def lmout_s15_769 : LagrangeMoutCert := ⟨(780000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 3667221375644⟩
def lmout_s15_770 : LagrangeMoutCert := ⟨(790000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 3711367105945⟩
def lmout_s15_771 : LagrangeMoutCert := ⟨(800000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 3754202566839⟩
def lmout_s15_772 : LagrangeMoutCert := ⟨(810000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 3798301225754⟩
def lmout_s15_773 : LagrangeMoutCert := ⟨(820000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 3841064096008⟩
def lmout_s15_774 : LagrangeMoutCert := ⟨(830000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 3884308224765⟩
def lmout_s15_775 : LagrangeMoutCert := ⟨(840000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 3927812235457⟩
def lmout_s15_776 : LagrangeMoutCert := ⟨(860000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 4014457898596⟩
def lmout_s15_777 : LagrangeMoutCert := ⟨(870000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 4057453289345⟩
def lmout_s15_778 : LagrangeMoutCert := ⟨(910000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 4230159879504⟩
def lmout_s15_779 : LagrangeMoutCert := ⟨(920000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4273955941054⟩
def lmout_s15_780 : LagrangeMoutCert := ⟨(930000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4316404134088⟩
def lmout_s15_781 : LagrangeMoutCert := ⟨(950000000000 : ℚ), (79 : ℚ) / 2500, (317 : ℚ) / 10000, 4, (1 : ℚ) / 4402613547768⟩
def lmout_s15_782 : LagrangeMoutCert := ⟨(960000000000 : ℚ), (79 : ℚ) / 2500, (317 : ℚ) / 10000, 4, (1 : ℚ) / 4445246943801⟩
def lmout_s15_783 : LagrangeMoutCert := ⟨(970000000000 : ℚ), (63 : ℚ) / 2000, (79 : ℚ) / 2500, 4, (1 : ℚ) / 4488821448254⟩
def lmout_s15_784 : LagrangeMoutCert := ⟨(980000000000 : ℚ), (63 : ℚ) / 2000, (79 : ℚ) / 2500, 4, (1 : ℚ) / 4531200376558⟩
def lmout_s15_785 : LagrangeMoutCert := ⟨(1000000000000 : ℚ), (157 : ℚ) / 5000, (63 : ℚ) / 2000, 4, (1 : ℚ) / 4617172431476⟩
def lmout_s15_786 : LagrangeMoutCert := ⟨(1100000000000 : ℚ), (31 : ℚ) / 1000, (311 : ℚ) / 10000, 4, (1 : ℚ) / 5044911663295⟩
def lmout_s15_787 : LagrangeMoutCert := ⟨(1200000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 5468948692742⟩
def lmout_s15_788 : LagrangeMoutCert := ⟨(1300000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 5891377955835⟩
def lmout_s15_789 : LagrangeMoutCert := ⟨(1400000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 6312302029692⟩
def lmout_s15_790 : LagrangeMoutCert := ⟨(1500000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 6730165614865⟩
def lmout_s15_791 : LagrangeMoutCert := ⟨(1600000000000 : ℚ), (37 : ℚ) / 1250, (297 : ℚ) / 10000, 4, (1 : ℚ) / 7148084044446⟩
def lmout_s15_792 : LagrangeMoutCert := ⟨(1800000000000 : ℚ), (73 : ℚ) / 2500, (293 : ℚ) / 10000, 4, (1 : ℚ) / 7976642757192⟩
def lmout_s15_793 : LagrangeMoutCert := ⟨(1900000000000 : ℚ), (29 : ℚ) / 1000, (291 : ℚ) / 10000, 4, (1 : ℚ) / 8389267572601⟩
def lmout_s15_794 : LagrangeMoutCert := ⟨(2000000000000 : ℚ), (18 : ℚ) / 625, (289 : ℚ) / 10000, 4, (1 : ℚ) / 8800951001105⟩
def lmout_s15_795 : LagrangeMoutCert := ⟨(2100000000000 : ℚ), (143 : ℚ) / 5000, (287 : ℚ) / 10000, 4, (1 : ℚ) / 9212109165795⟩
def lmout_s15_796 : LagrangeMoutCert := ⟨(2200000000000 : ℚ), (57 : ℚ) / 2000, (143 : ℚ) / 5000, 4, (1 : ℚ) / 9619067895555⟩
def lmout_s15_797 : LagrangeMoutCert := ⟨(2300000000000 : ℚ), (283 : ℚ) / 10000, (71 : ℚ) / 2500, 4, (1 : ℚ) / 10027901355869⟩
def lmout_s15_798 : LagrangeMoutCert := ⟨(2400000000000 : ℚ), (141 : ℚ) / 5000, (283 : ℚ) / 10000, 4, (1 : ℚ) / 10433592343986⟩
def lmout_s15_799 : LagrangeMoutCert := ⟨(2500000000000 : ℚ), (7 : ℚ) / 250, (281 : ℚ) / 10000, 4, (1 : ℚ) / 10840907466077⟩
def lmout_s15_800 : LagrangeMoutCert := ⟨(2600000000000 : ℚ), (279 : ℚ) / 10000, (7 : ℚ) / 250, 4, (1 : ℚ) / 11244481093573⟩
def lmout_s15_801 : LagrangeMoutCert := ⟨(2700000000000 : ℚ), (139 : ℚ) / 5000, (279 : ℚ) / 10000, 4, (1 : ℚ) / 11648198403744⟩
def lmout_s15_802 : LagrangeMoutCert := ⟨(3000000000000 : ℚ), (137 : ℚ) / 5000, (11 : ℚ) / 400, 4, (1 : ℚ) / 12855566512013⟩
def lmout_s15_803 : LagrangeMoutCert := ⟨(3100000000000 : ℚ), (273 : ℚ) / 10000, (137 : ℚ) / 5000, 4, (1 : ℚ) / 13256007039759⟩
def lmout_s15_804 : LagrangeMoutCert := ⟨(3200000000000 : ℚ), (17 : ℚ) / 625, (273 : ℚ) / 10000, 4, (1 : ℚ) / 13655890589530⟩
def lmout_s15_805 : LagrangeMoutCert := ⟨(3300000000000 : ℚ), (271 : ℚ) / 10000, (17 : ℚ) / 625, 4, (1 : ℚ) / 14055156799824⟩
def lmout_s15_806 : LagrangeMoutCert := ⟨(3400000000000 : ℚ), (27 : ℚ) / 1000, (271 : ℚ) / 10000, 4, (1 : ℚ) / 14453784761738⟩
def lmout_s15_807 : LagrangeMoutCert := ⟨(3500000000000 : ℚ), (269 : ℚ) / 10000, (27 : ℚ) / 1000, 4, (1 : ℚ) / 14851792000716⟩
def lmout_s15_808 : LagrangeMoutCert := ⟨(3600000000000 : ℚ), (67 : ℚ) / 2500, (269 : ℚ) / 10000, 4, (1 : ℚ) / 15249233341345⟩
def lmout_s15_809 : LagrangeMoutCert := ⟨(3700000000000 : ℚ), (267 : ℚ) / 10000, (67 : ℚ) / 2500, 4, (1 : ℚ) / 15646199683142⟩
def lmout_s15_810 : LagrangeMoutCert := ⟨(3800000000000 : ℚ), (133 : ℚ) / 5000, (267 : ℚ) / 10000, 4, (1 : ℚ) / 16042816713344⟩
def lmout_s15_811 : LagrangeMoutCert := ⟨(3900000000000 : ℚ), (53 : ℚ) / 2000, (133 : ℚ) / 5000, 4, (1 : ℚ) / 16439243580721⟩
def lmout_s15_812 : LagrangeMoutCert := ⟨(4000000000000 : ℚ), (33 : ℚ) / 1250, (53 : ℚ) / 2000, 4, (1 : ℚ) / 16835671552407⟩
def lmout_s15_813 : LagrangeMoutCert := ⟨(4300000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 18015000593099⟩
def lmout_s15_814 : LagrangeMoutCert := ⟨(4400000000000 : ℚ), (261 : ℚ) / 10000, (131 : ℚ) / 5000, 4, (1 : ℚ) / 18409617128931⟩
def lmout_s15_815 : LagrangeMoutCert := ⟨(4600000000000 : ℚ), (13 : ℚ) / 500, (261 : ℚ) / 10000, 4, (1 : ℚ) / 19191753117169⟩
def lmout_s15_816 : LagrangeMoutCert := ⟨(4700000000000 : ℚ), (259 : ℚ) / 10000, (13 : ℚ) / 500, 4, (1 : ℚ) / 19584581150510⟩
def lmout_s15_817 : LagrangeMoutCert := ⟨(5200000000000 : ℚ), (16 : ℚ) / 625, (257 : ℚ) / 10000, 4, (1 : ℚ) / 21534410165398⟩
def lmout_s15_818 : LagrangeMoutCert := ⟨(5300000000000 : ℚ), (51 : ℚ) / 2000, (16 : ℚ) / 625, 4, (1 : ℚ) / 21926158556110⟩
def lmout_s15_819 : LagrangeMoutCert := ⟨(5800000000000 : ℚ), (63 : ℚ) / 2500, (253 : ℚ) / 10000, 4, (1 : ℚ) / 23867634031079⟩
def lmout_s15_820 : LagrangeMoutCert := ⟨(5900000000000 : ℚ), (63 : ℚ) / 2500, (253 : ℚ) / 10000, 4, (1 : ℚ) / 24249237605049⟩
def lmout_s15_821 : LagrangeMoutCert := ⟨(6600000000000 : ℚ), (31 : ℚ) / 1250, (249 : ℚ) / 10000, 4, (1 : ℚ) / 26952441511102⟩
def lmout_s15_822 : LagrangeMoutCert := ⟨(6800000000000 : ℚ), (247 : ℚ) / 10000, (31 : ℚ) / 1250, 4, (1 : ℚ) / 27722079488305⟩
def lmout_s15_823 : LagrangeMoutCert := ⟨(7200000000000 : ℚ), (123 : ℚ) / 5000, (247 : ℚ) / 10000, 4, (1 : ℚ) / 29247168502151⟩
def lmout_s15_824 : LagrangeMoutCert := ⟨(7300000000000 : ℚ), (49 : ℚ) / 2000, (123 : ℚ) / 5000, 4, (1 : ℚ) / 29634177046983⟩
def lmout_s15_825 : LagrangeMoutCert := ⟨(8200000000000 : ℚ), (121 : ℚ) / 5000, (243 : ℚ) / 10000, 4, (1 : ℚ) / 33059634611196⟩
def lmout_s15_826 : LagrangeMoutCert := ⟨(8400000000000 : ℚ), (241 : ℚ) / 10000, (121 : ℚ) / 5000, 4, (1 : ℚ) / 33820753990219⟩
def lmout_s15_827 : LagrangeMoutCert := ⟨(15000000000000 : ℚ), (14 : ℚ) / 625, (9 : ℚ) / 400, 4, (1 : ℚ) / 58482931850894⟩
def lmout_s15_828 : LagrangeMoutCert := ⟨(16000000000000 : ℚ), (111 : ℚ) / 5000, (223 : ℚ) / 10000, 4, (1 : ℚ) / 62174604154987⟩
def lmout_s15_829 : LagrangeMoutCert := ⟨(17000000000000 : ℚ), (221 : ℚ) / 10000, (111 : ℚ) / 5000, 4, (1 : ℚ) / 65827895597756⟩
def lmout_s15_830 : LagrangeMoutCert := ⟨(18000000000000 : ℚ), (219 : ℚ) / 10000, (11 : ℚ) / 500, 4, (1 : ℚ) / 69497211272276⟩
def lmout_s15_831 : LagrangeMoutCert := ⟨(19000000000000 : ℚ), (109 : ℚ) / 5000, (219 : ℚ) / 10000, 4, (1 : ℚ) / 73139955007005⟩
def lmout_s15_832 : LagrangeMoutCert := ⟨(20000000000000 : ℚ), (27 : ℚ) / 1250, (217 : ℚ) / 10000, 4, (1 : ℚ) / 76798629728294⟩
def lmout_s15_833 : LagrangeMoutCert := ⟨(22000000000000 : ℚ), (107 : ℚ) / 5000, (43 : ℚ) / 2000, 4, (1 : ℚ) / 84041277929755⟩
def lmout_s15_834 : LagrangeMoutCert := ⟨(24000000000000 : ℚ), (211 : ℚ) / 10000, (53 : ℚ) / 2500, 4, (1 : ℚ) / 91301045311999⟩
def lmout_s15_835 : LagrangeMoutCert := ⟨(28000000000000 : ℚ), (207 : ℚ) / 10000, (13 : ℚ) / 625, 4, (1 : ℚ) / 105680737924212⟩
def lmout_s15_836 : LagrangeMoutCert := ⟨(32000000000000 : ℚ), (51 : ℚ) / 2500, (41 : ℚ) / 2000, 4, (1 : ℚ) / 119934844206750⟩
def lmout_s15_837 : LagrangeMoutCert := ⟨(37000000000000 : ℚ), (1 : ℚ) / 50, (201 : ℚ) / 10000, 4, (1 : ℚ) / 137707777840405⟩
def lmout_s15_838 : LagrangeMoutCert := ⟨(40000000000000 : ℚ), (99 : ℚ) / 5000, (199 : ℚ) / 10000, 4, (1 : ℚ) / 148313225198933⟩
def lmout_s15_839 : LagrangeMoutCert := ⟨(43000000000000 : ℚ), (49 : ℚ) / 2500, (197 : ℚ) / 10000, 4, (1 : ℚ) / 158916893382841⟩
def lmout_s15_840 : LagrangeMoutCert := ⟨(47000000000000 : ℚ), (97 : ℚ) / 5000, (39 : ℚ) / 2000, 4, (1 : ℚ) / 172919086608967⟩
def lmout_s15_841 : LagrangeMoutCert := ⟨(52000000000000 : ℚ), (12 : ℚ) / 625, (193 : ℚ) / 10000, 4, (1 : ℚ) / 190325956931115⟩
def lmout_s15_842 : LagrangeMoutCert := ⟨(55000000000000 : ℚ), (191 : ℚ) / 10000, (12 : ℚ) / 625, 4, (1 : ℚ) / 200759696870127⟩
def lmout_s15_843 : LagrangeMoutCert := ⟨(60000000000000 : ℚ), (47 : ℚ) / 2500, (189 : ℚ) / 10000, 4, (1 : ℚ) / 218246398472193⟩
def lmout_s15_844 : LagrangeMoutCert := ⟨(70000000000000 : ℚ), (37 : ℚ) / 2000, (93 : ℚ) / 5000, 4, (1 : ℚ) / 252650544187966⟩
def lmout_s15_845 : LagrangeMoutCert := ⟨(74000000000000 : ℚ), (23 : ℚ) / 1250, (37 : ℚ) / 2000, 4, (1 : ℚ) / 266385615885653⟩
def lmout_s15_846 : LagrangeMoutCert := ⟨(80000000000000 : ℚ), (91 : ℚ) / 5000, (183 : ℚ) / 10000, 4, (1 : ℚ) / 286964413760869⟩
def lmout_s15_847 : LagrangeMoutCert := ⟨(88000000000000 : ℚ), (9 : ℚ) / 500, (181 : ℚ) / 10000, 4, (1 : ℚ) / 314280255087714⟩
def lmout_s15_848 : LagrangeMoutCert := ⟨(91000000000000 : ℚ), (179 : ℚ) / 10000, (9 : ℚ) / 500, 4, (1 : ℚ) / 324527210887390⟩
def lmout_s15_849 : LagrangeMoutCert := ⟨(95000000000000 : ℚ), (89 : ℚ) / 5000, (179 : ℚ) / 10000, 4, (1 : ℚ) / 338142876176276⟩
def lmout_s15_850 : LagrangeMoutCert := ⟨(98000000000000 : ℚ), (177 : ℚ) / 10000, (89 : ℚ) / 5000, 4, (1 : ℚ) / 348435652061766⟩
def lmout_s15_851 : LagrangeMoutCert := ⟨(100000000000000 : ℚ), (177 : ℚ) / 10000, (89 : ℚ) / 5000, 4, (1 : ℚ) / 355094405027162⟩
def lmout_s15_852 : LagrangeMoutCert := ⟨(110000000000000 : ℚ), (7 : ℚ) / 400, (11 : ℚ) / 625, 4, (1 : ℚ) / 388932808522409⟩
def lmout_s15_853 : LagrangeMoutCert := ⟨(120000000000000 : ℚ), (173 : ℚ) / 10000, (87 : ℚ) / 5000, 4, (1 : ℚ) / 422672664073819⟩
def lmout_s15_854 : LagrangeMoutCert := ⟨(140000000000000 : ℚ), (17 : ℚ) / 1000, (171 : ℚ) / 10000, 4, (1 : ℚ) / 489777191691448⟩
def lmout_s15_855 : LagrangeMoutCert := ⟨(150000000000000 : ℚ), (21 : ℚ) / 1250, (169 : ℚ) / 10000, 4, (1 : ℚ) / 523308089983359⟩
def lmout_s15_856 : LagrangeMoutCert := ⟨(170000000000000 : ℚ), (33 : ℚ) / 2000, (83 : ℚ) / 5000, 4, (1 : ℚ) / 590234212420061⟩
def lmout_s15_857 : LagrangeMoutCert := ⟨(280000000000000 : ℚ), (31 : ℚ) / 2000, (39 : ℚ) / 2500, 4, (1 : ℚ) / 952129167438064⟩
def lmout_s15_858 : LagrangeMoutCert := ⟨(450000000000000 : ℚ), (147 : ℚ) / 10000, (37 : ℚ) / 2500, 4, (1 : ℚ) / 1500017182882494⟩
def lmout_s15_859 : LagrangeMoutCert := ⟨(690000000000000 : ℚ), (139 : ℚ) / 10000, (7 : ℚ) / 500, 4, (1 : ℚ) / 2262428099468628⟩
def lmout_s15_860 : LagrangeMoutCert := ⟨(790000000000000 : ℚ), (137 : ℚ) / 10000, (69 : ℚ) / 5000, 4, (1 : ℚ) / 2576840770626410⟩

def hw_r2_s15_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (129187 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 31373 20000 198509 100000 108687 100000 calc_s15_3)⟩, ⟨6, (354041 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 29389 20000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨7, (97951 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 29389 20000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨8, (109261 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 27601 20000 198791 100000 27731 25000 calc_s15_5)⟩, ⟨9, (15328 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 812 625 49727 25000 111761 100000 calc_s15_6)⟩, ⟨10, (8648 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 4903 4000 39803 20000 112477 100000 calc_s15_7)⟩, ⟨11, (3915 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 199201 100000 22731 20000 calc_s15_8)⟩, ⟨12, (2792 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 199201 100000 22731 20000 calc_s15_8)⟩, ⟨13, (1593 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 199201 100000 22731 20000 calc_s15_8)⟩, ⟨14, (727 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 199201 100000 22731 20000 calc_s15_8)⟩]
theorem hw_r2_s15_0_l0_i0_ok : hw_r2_s15_0_l0_i0.all (QuarticHWEntryIgnition.check 19 (21 / 10) (51 / 20) none) = true := by native_decide
def rpp_r2_s15_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 19, (847 / 100000), ⟨[]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e0 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 19, (869 / 50000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e1 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 19, (1339 / 50000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e2 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 19, (73 / 2000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e3 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 19, (453 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e4 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 19, (21 / 400), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (33 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (5 : ℚ) / 16384, (23 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e5 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 19, (633 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (33 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (77 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (23 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (19 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e6 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 19, (3 / 40), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (5 : ℚ) / 4096, (16 : ℚ) / 125⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e7 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 19, (879 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (47 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (27 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(5 : ℚ) / 65536, (3 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (47 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (8 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (53 : ℚ) / 262144, (17 : ℚ) / 250⟩, ⟨(53 : ℚ) / 262144, (7 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (9 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (43 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (27 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e8 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (64 / 625), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e9 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (591 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e10 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (681 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e11 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (1579 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e12 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 10, 19, (509 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (23 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (27 : ℚ) / 500⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (123 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (17 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e13 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 11, 19, (587 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (21 : ℚ) / 500⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (93 : ℚ) / 2000⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (99 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (13 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (29 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (159 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (23 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e14 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (681 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e15 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (1579 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e16 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 19, (1351 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (6 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (107 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (27 : ℚ) / 400⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (147 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (25 : ℚ) / 32768, (159 : ℚ) / 2000⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (21 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (179 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (53 : ℚ) / 500⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e17 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (1579 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e18 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (1439 / 50000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e19 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (73 / 2000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e20 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (453 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e21 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (547 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e22 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (13 / 200), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e23 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (381 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e24 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (443 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e25 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (64 / 625), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e26 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (591 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e27 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (681 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e28 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (547 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e29 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (13 / 200), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e30 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (381 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e31 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (443 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e32 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (64 / 625), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e33 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (591 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e34 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 4, (681 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e35 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (443 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e36 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (64 / 625), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e37 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (591 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e38 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 7, (681 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e39 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (591 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e40 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 12, 9, (681 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e41 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (73 / 2000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e42_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e42 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (453 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e43_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e43 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (547 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e44_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e44 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (13 / 200), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e45_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e45 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (381 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e46_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e46 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (443 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e47_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e47 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (64 / 625), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e48_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e48 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (591 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e49_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e49 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (381 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e50_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e50 = true := by native_decide
def rpp_r2_s15_0_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (443 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_0_l0_i0_e51_ok : QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none rpp_r2_s15_0_l0_i0_e51 = true := by native_decide
def rpp_r2_s15_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r2_s15_0_l0_i0_e0, rpp_r2_s15_0_l0_i0_e1, rpp_r2_s15_0_l0_i0_e2, rpp_r2_s15_0_l0_i0_e3, rpp_r2_s15_0_l0_i0_e4, rpp_r2_s15_0_l0_i0_e5, rpp_r2_s15_0_l0_i0_e6, rpp_r2_s15_0_l0_i0_e7, rpp_r2_s15_0_l0_i0_e8, rpp_r2_s15_0_l0_i0_e9, rpp_r2_s15_0_l0_i0_e10, rpp_r2_s15_0_l0_i0_e11, rpp_r2_s15_0_l0_i0_e12, rpp_r2_s15_0_l0_i0_e13, rpp_r2_s15_0_l0_i0_e14, rpp_r2_s15_0_l0_i0_e15, rpp_r2_s15_0_l0_i0_e16, rpp_r2_s15_0_l0_i0_e17, rpp_r2_s15_0_l0_i0_e18, rpp_r2_s15_0_l0_i0_e19, rpp_r2_s15_0_l0_i0_e20, rpp_r2_s15_0_l0_i0_e21, rpp_r2_s15_0_l0_i0_e22, rpp_r2_s15_0_l0_i0_e23, rpp_r2_s15_0_l0_i0_e24, rpp_r2_s15_0_l0_i0_e25, rpp_r2_s15_0_l0_i0_e26, rpp_r2_s15_0_l0_i0_e27, rpp_r2_s15_0_l0_i0_e28, rpp_r2_s15_0_l0_i0_e29, rpp_r2_s15_0_l0_i0_e30, rpp_r2_s15_0_l0_i0_e31, rpp_r2_s15_0_l0_i0_e32, rpp_r2_s15_0_l0_i0_e33, rpp_r2_s15_0_l0_i0_e34, rpp_r2_s15_0_l0_i0_e35, rpp_r2_s15_0_l0_i0_e36, rpp_r2_s15_0_l0_i0_e37, rpp_r2_s15_0_l0_i0_e38, rpp_r2_s15_0_l0_i0_e39, rpp_r2_s15_0_l0_i0_e40, rpp_r2_s15_0_l0_i0_e41, rpp_r2_s15_0_l0_i0_e42, rpp_r2_s15_0_l0_i0_e43, rpp_r2_s15_0_l0_i0_e44, rpp_r2_s15_0_l0_i0_e45, rpp_r2_s15_0_l0_i0_e46, rpp_r2_s15_0_l0_i0_e47, rpp_r2_s15_0_l0_i0_e48, rpp_r2_s15_0_l0_i0_e49, rpp_r2_s15_0_l0_i0_e50, rpp_r2_s15_0_l0_i0_e51]
theorem rpp_r2_s15_0_l0_i0_ok : rpp_r2_s15_0_l0_i0.all (QuarticRppEntryIgnition.check 19 (21 / 10) (51 / 20) none) = true := by
  simp only [rpp_r2_s15_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s15_0_l0_i0_e0_ok, rpp_r2_s15_0_l0_i0_e1_ok, rpp_r2_s15_0_l0_i0_e2_ok, rpp_r2_s15_0_l0_i0_e3_ok, rpp_r2_s15_0_l0_i0_e4_ok, rpp_r2_s15_0_l0_i0_e5_ok, rpp_r2_s15_0_l0_i0_e6_ok, rpp_r2_s15_0_l0_i0_e7_ok, rpp_r2_s15_0_l0_i0_e8_ok, rpp_r2_s15_0_l0_i0_e9_ok, rpp_r2_s15_0_l0_i0_e10_ok, rpp_r2_s15_0_l0_i0_e11_ok, rpp_r2_s15_0_l0_i0_e12_ok, rpp_r2_s15_0_l0_i0_e13_ok, rpp_r2_s15_0_l0_i0_e14_ok, rpp_r2_s15_0_l0_i0_e15_ok, rpp_r2_s15_0_l0_i0_e16_ok, rpp_r2_s15_0_l0_i0_e17_ok, rpp_r2_s15_0_l0_i0_e18_ok, rpp_r2_s15_0_l0_i0_e19_ok, rpp_r2_s15_0_l0_i0_e20_ok, rpp_r2_s15_0_l0_i0_e21_ok, rpp_r2_s15_0_l0_i0_e22_ok, rpp_r2_s15_0_l0_i0_e23_ok, rpp_r2_s15_0_l0_i0_e24_ok, rpp_r2_s15_0_l0_i0_e25_ok, rpp_r2_s15_0_l0_i0_e26_ok, rpp_r2_s15_0_l0_i0_e27_ok, rpp_r2_s15_0_l0_i0_e28_ok, rpp_r2_s15_0_l0_i0_e29_ok, rpp_r2_s15_0_l0_i0_e30_ok, rpp_r2_s15_0_l0_i0_e31_ok, rpp_r2_s15_0_l0_i0_e32_ok, rpp_r2_s15_0_l0_i0_e33_ok, rpp_r2_s15_0_l0_i0_e34_ok, rpp_r2_s15_0_l0_i0_e35_ok, rpp_r2_s15_0_l0_i0_e36_ok, rpp_r2_s15_0_l0_i0_e37_ok, rpp_r2_s15_0_l0_i0_e38_ok, rpp_r2_s15_0_l0_i0_e39_ok, rpp_r2_s15_0_l0_i0_e40_ok, rpp_r2_s15_0_l0_i0_e41_ok, rpp_r2_s15_0_l0_i0_e42_ok, rpp_r2_s15_0_l0_i0_e43_ok, rpp_r2_s15_0_l0_i0_e44_ok, rpp_r2_s15_0_l0_i0_e45_ok, rpp_r2_s15_0_l0_i0_e46_ok, rpp_r2_s15_0_l0_i0_e47_ok, rpp_r2_s15_0_l0_i0_e48_ok, rpp_r2_s15_0_l0_i0_e49_ok, rpp_r2_s15_0_l0_i0_e50_ok, rpp_r2_s15_0_l0_i0_e51_ok]
def hw_r2_s15_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (733579 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 19147 10000 49583 25000 107079 100000 calc_s15_2)⟩, ⟨6, (396057 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 19147 10000 49583 25000 107079 100000 calc_s15_2)⟩, ⟨7, (216607 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 7019 4000 198509 100000 108687 100000 calc_s15_3)⟩, ⟨8, (11905 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 32277 20000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨9, (32937 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 32277 20000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨10, (36709 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 3723 2500 198791 100000 27731 25000 calc_s15_5)⟩, ⟨11, (10267 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 13783 10000 49727 25000 111761 100000 calc_s15_6)⟩, ⟨12, (5769 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 13783 10000 49727 25000 111761 100000 calc_s15_6)⟩, ⟨13, (6517 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 12793 10000 39803 20000 112477 100000 calc_s15_7)⟩, ⟨14, (3683 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 12793 10000 39803 20000 112477 100000 calc_s15_7)⟩]
theorem hw_r2_s15_1_l0_i0_ok : hw_r2_s15_1_l0_i0.all (QuarticHWEntryIgnition.check 19 (51 / 20) (113 / 40) none) = true := by native_decide
def rpp_r2_s15_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 19, (211 / 25000), ⟨[]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e0 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 19, (433 / 25000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e1 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 19, (667 / 25000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e2 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 19, (183 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e3 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 19, (451 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e4 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 19, (273 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e5 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 19, (633 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (33 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (77 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (23 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (19 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e6 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 19, (3 / 40), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (5 : ℚ) / 4096, (16 : ℚ) / 125⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e7 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 19, (879 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (47 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (5 : ℚ) / 131072, (13 : ℚ) / 500⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(5 : ℚ) / 65536, (3 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (47 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (8 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (53 : ℚ) / 262144, (17 : ℚ) / 250⟩, ⟨(53 : ℚ) / 262144, (7 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (9 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (43 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (27 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e8 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1021 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e9 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (589 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e10 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (17 / 125), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e11 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (63 / 400), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e12 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 10, 19, (509 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (23 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (27 : ℚ) / 500⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (123 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (17 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e13 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 11, 19, (587 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (21 : ℚ) / 500⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (93 : ℚ) / 2000⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (99 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (13 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (29 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (159 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (23 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e14 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (17 / 125), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e15 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (63 / 400), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e16 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 19, (1351 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (6 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (107 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (27 : ℚ) / 400⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (147 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (21 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (179 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (53 : ℚ) / 500⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (93 : ℚ) / 40, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e17 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (63 / 400), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e18 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (59 / 2000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e19 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (367 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e20 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (451 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e21 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (273 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e22 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (81 / 1250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e23 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (19 / 250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e24 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (883 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e25 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (1021 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e26 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (589 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e27 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (17 / 125), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e28 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (273 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e29 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (81 / 1250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e30 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (19 / 250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e31 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (883 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e32 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (1021 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e33 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (589 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e34 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 4, (17 / 125), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e35 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (883 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e36 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1021 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e37 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (589 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e38 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 7, (17 / 125), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e39 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (589 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e40 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 12, 9, (17 / 125), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e41 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (367 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e42_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e42 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (451 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e43_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e43 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (273 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e44_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e44 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (81 / 1250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e45_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e45 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (19 / 250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e46_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e46 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (883 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e47_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e47 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (1021 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e48_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e48 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (589 / 5000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e49_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e49 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (19 / 250), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e50_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e50 = true := by native_decide
def rpp_r2_s15_1_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (883 / 10000), ⟨[([⟨(41 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (93 : ℚ) / 40, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (113 : ℚ) / 40, (0 : ℚ)⟩], [⟨(0 : ℚ), (93 : ℚ) / 40, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i0_e51_ok : QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none rpp_r2_s15_1_l0_i0_e51 = true := by native_decide
def rpp_r2_s15_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r2_s15_1_l0_i0_e0, rpp_r2_s15_1_l0_i0_e1, rpp_r2_s15_1_l0_i0_e2, rpp_r2_s15_1_l0_i0_e3, rpp_r2_s15_1_l0_i0_e4, rpp_r2_s15_1_l0_i0_e5, rpp_r2_s15_1_l0_i0_e6, rpp_r2_s15_1_l0_i0_e7, rpp_r2_s15_1_l0_i0_e8, rpp_r2_s15_1_l0_i0_e9, rpp_r2_s15_1_l0_i0_e10, rpp_r2_s15_1_l0_i0_e11, rpp_r2_s15_1_l0_i0_e12, rpp_r2_s15_1_l0_i0_e13, rpp_r2_s15_1_l0_i0_e14, rpp_r2_s15_1_l0_i0_e15, rpp_r2_s15_1_l0_i0_e16, rpp_r2_s15_1_l0_i0_e17, rpp_r2_s15_1_l0_i0_e18, rpp_r2_s15_1_l0_i0_e19, rpp_r2_s15_1_l0_i0_e20, rpp_r2_s15_1_l0_i0_e21, rpp_r2_s15_1_l0_i0_e22, rpp_r2_s15_1_l0_i0_e23, rpp_r2_s15_1_l0_i0_e24, rpp_r2_s15_1_l0_i0_e25, rpp_r2_s15_1_l0_i0_e26, rpp_r2_s15_1_l0_i0_e27, rpp_r2_s15_1_l0_i0_e28, rpp_r2_s15_1_l0_i0_e29, rpp_r2_s15_1_l0_i0_e30, rpp_r2_s15_1_l0_i0_e31, rpp_r2_s15_1_l0_i0_e32, rpp_r2_s15_1_l0_i0_e33, rpp_r2_s15_1_l0_i0_e34, rpp_r2_s15_1_l0_i0_e35, rpp_r2_s15_1_l0_i0_e36, rpp_r2_s15_1_l0_i0_e37, rpp_r2_s15_1_l0_i0_e38, rpp_r2_s15_1_l0_i0_e39, rpp_r2_s15_1_l0_i0_e40, rpp_r2_s15_1_l0_i0_e41, rpp_r2_s15_1_l0_i0_e42, rpp_r2_s15_1_l0_i0_e43, rpp_r2_s15_1_l0_i0_e44, rpp_r2_s15_1_l0_i0_e45, rpp_r2_s15_1_l0_i0_e46, rpp_r2_s15_1_l0_i0_e47, rpp_r2_s15_1_l0_i0_e48, rpp_r2_s15_1_l0_i0_e49, rpp_r2_s15_1_l0_i0_e50, rpp_r2_s15_1_l0_i0_e51]
theorem rpp_r2_s15_1_l0_i0_ok : rpp_r2_s15_1_l0_i0.all (QuarticRppEntryIgnition.check 19 (51 / 20) (113 / 40) none) = true := by
  simp only [rpp_r2_s15_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s15_1_l0_i0_e0_ok, rpp_r2_s15_1_l0_i0_e1_ok, rpp_r2_s15_1_l0_i0_e2_ok, rpp_r2_s15_1_l0_i0_e3_ok, rpp_r2_s15_1_l0_i0_e4_ok, rpp_r2_s15_1_l0_i0_e5_ok, rpp_r2_s15_1_l0_i0_e6_ok, rpp_r2_s15_1_l0_i0_e7_ok, rpp_r2_s15_1_l0_i0_e8_ok, rpp_r2_s15_1_l0_i0_e9_ok, rpp_r2_s15_1_l0_i0_e10_ok, rpp_r2_s15_1_l0_i0_e11_ok, rpp_r2_s15_1_l0_i0_e12_ok, rpp_r2_s15_1_l0_i0_e13_ok, rpp_r2_s15_1_l0_i0_e14_ok, rpp_r2_s15_1_l0_i0_e15_ok, rpp_r2_s15_1_l0_i0_e16_ok, rpp_r2_s15_1_l0_i0_e17_ok, rpp_r2_s15_1_l0_i0_e18_ok, rpp_r2_s15_1_l0_i0_e19_ok, rpp_r2_s15_1_l0_i0_e20_ok, rpp_r2_s15_1_l0_i0_e21_ok, rpp_r2_s15_1_l0_i0_e22_ok, rpp_r2_s15_1_l0_i0_e23_ok, rpp_r2_s15_1_l0_i0_e24_ok, rpp_r2_s15_1_l0_i0_e25_ok, rpp_r2_s15_1_l0_i0_e26_ok, rpp_r2_s15_1_l0_i0_e27_ok, rpp_r2_s15_1_l0_i0_e28_ok, rpp_r2_s15_1_l0_i0_e29_ok, rpp_r2_s15_1_l0_i0_e30_ok, rpp_r2_s15_1_l0_i0_e31_ok, rpp_r2_s15_1_l0_i0_e32_ok, rpp_r2_s15_1_l0_i0_e33_ok, rpp_r2_s15_1_l0_i0_e34_ok, rpp_r2_s15_1_l0_i0_e35_ok, rpp_r2_s15_1_l0_i0_e36_ok, rpp_r2_s15_1_l0_i0_e37_ok, rpp_r2_s15_1_l0_i0_e38_ok, rpp_r2_s15_1_l0_i0_e39_ok, rpp_r2_s15_1_l0_i0_e40_ok, rpp_r2_s15_1_l0_i0_e41_ok, rpp_r2_s15_1_l0_i0_e42_ok, rpp_r2_s15_1_l0_i0_e43_ok, rpp_r2_s15_1_l0_i0_e44_ok, rpp_r2_s15_1_l0_i0_e45_ok, rpp_r2_s15_1_l0_i0_e46_ok, rpp_r2_s15_1_l0_i0_e47_ok, rpp_r2_s15_1_l0_i0_e48_ok, rpp_r2_s15_1_l0_i0_e49_ok, rpp_r2_s15_1_l0_i0_e50_ok, rpp_r2_s15_1_l0_i0_e51_ok]
def hw_r2_s15_1_l0_i1 : List QuarticHWEntryIgnition := [⟨5, (786541 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 11 10 45269 20000 317 160 1311 1250 calc_s15_1)⟩, ⟨6, (105556 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 5103 2500 49583 25000 107079 100000 calc_s15_2)⟩, ⟨7, (228229 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 18489 10000 198509 100000 108687 100000 calc_s15_3)⟩, ⟨8, (124959 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 18489 10000 198509 100000 108687 100000 calc_s15_3)⟩, ⟨9, (13727 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 3363 2000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨10, (18989 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 3363 2000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨11, (21113 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 30699 20000 198791 100000 27731 25000 calc_s15_5)⟩, ⟨12, 589, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 30699 20000 198791 100000 27731 25000 calc_s15_5)⟩, ⟨13, (6613 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 703 500 49727 25000 111761 100000 calc_s15_6)⟩, ⟨14, 186, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 323 250 39803 20000 112477 100000 calc_s15_7)⟩]
theorem hw_r2_s15_1_l0_i1_ok : hw_r2_s15_1_l0_i1.all (QuarticHWEntryIgnition.check 19 (113 / 40) (31 / 10) none) = true := by native_decide
def rpp_r2_s15_1_l0_i1_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 19, (841 / 100000), ⟨[]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e0_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e0 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 19, (1727 / 100000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e1_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e1 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 19, (133 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e2_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e2 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 19, (91 / 2500), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e3_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e3 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 19, (451 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e4_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e4 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 19, (34 / 625), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e5_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e5 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 19, (633 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (33 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (77 : ℚ) / 2000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (23 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (19 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e6_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e6 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 19, (3 / 40), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (5 : ℚ) / 4096, (16 : ℚ) / 125⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e7_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e7 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 19, (879 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (47 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (5 : ℚ) / 131072, (13 : ℚ) / 500⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(5 : ℚ) / 65536, (3 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (47 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (8 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (53 : ℚ) / 262144, (17 : ℚ) / 250⟩, ⟨(53 : ℚ) / 262144, (7 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (9 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (43 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (27 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e8_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e8 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1019 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e9_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e9 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (47 / 400), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e10_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e10 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (271 / 2000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e11_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e11 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (157 / 1000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e12_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e12 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e13 : QuarticRppEntryIgnition := ⟨.tang, 10, 19, (509 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (23 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (27 : ℚ) / 500⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (123 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (33 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e13_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e13 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e14 : QuarticRppEntryIgnition := ⟨.tang, 11, 19, (587 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (21 : ℚ) / 500⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (93 : ℚ) / 2000⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (99 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (13 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (29 : ℚ) / 500⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (159 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (23 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e14_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e14 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e15 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (271 / 2000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e15_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e15 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e16 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (157 / 1000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e16_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e16 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 19, (1351 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (6 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (107 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (27 : ℚ) / 400⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (147 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (21 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (11 : ℚ) / 125⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (53 : ℚ) / 500⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e17_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e17 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e18 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (157 / 1000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e18_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e18 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (2981 / 100000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e19_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e19 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (37 / 1000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e20_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e20 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (451 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e21_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e21 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (34 / 625), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e22_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e22 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (647 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e23_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e23 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (379 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e24_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e24 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (881 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e25_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e25 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (1019 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e26_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e26 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (47 / 400), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e27_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e27 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (271 / 2000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e28_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e28 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e29 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (34 / 625), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e29_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e29 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (647 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e30_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e30 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (379 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e31_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e31 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (881 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e32_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e32 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (1019 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e33_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e33 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (47 / 400), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e34_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e34 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 4, (271 / 2000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e35_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e35 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (881 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e36_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e36 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1019 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e37_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e37 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (47 / 400), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e38_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e38 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 7, (271 / 2000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e39_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e39 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e40 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (47 / 400), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e40_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e40 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e41 : QuarticRppEntryIgnition := ⟨.tang, 12, 9, (271 / 2000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e41_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e41 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e42 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (37 / 1000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e42_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e42 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e43 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (451 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e43_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e43 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e44 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (34 / 625), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e44_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e44 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e45 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (647 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e45_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e45 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (379 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e46_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e46 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (881 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e47_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e47 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (1019 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e48_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e48 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e49 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (47 / 400), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e49_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e49 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e50 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (379 / 5000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e50_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e50 = true := by native_decide
def rpp_r2_s15_1_l0_i1_e51 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (881 / 10000), ⟨[([⟨(93 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(93 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 40, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(33 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(13 : ℚ) / 40, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_1_l0_i1_e51_ok : QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none rpp_r2_s15_1_l0_i1_e51 = true := by native_decide
def rpp_r2_s15_1_l0_i1 : List QuarticRppEntryIgnition := [rpp_r2_s15_1_l0_i1_e0, rpp_r2_s15_1_l0_i1_e1, rpp_r2_s15_1_l0_i1_e2, rpp_r2_s15_1_l0_i1_e3, rpp_r2_s15_1_l0_i1_e4, rpp_r2_s15_1_l0_i1_e5, rpp_r2_s15_1_l0_i1_e6, rpp_r2_s15_1_l0_i1_e7, rpp_r2_s15_1_l0_i1_e8, rpp_r2_s15_1_l0_i1_e9, rpp_r2_s15_1_l0_i1_e10, rpp_r2_s15_1_l0_i1_e11, rpp_r2_s15_1_l0_i1_e12, rpp_r2_s15_1_l0_i1_e13, rpp_r2_s15_1_l0_i1_e14, rpp_r2_s15_1_l0_i1_e15, rpp_r2_s15_1_l0_i1_e16, rpp_r2_s15_1_l0_i1_e17, rpp_r2_s15_1_l0_i1_e18, rpp_r2_s15_1_l0_i1_e19, rpp_r2_s15_1_l0_i1_e20, rpp_r2_s15_1_l0_i1_e21, rpp_r2_s15_1_l0_i1_e22, rpp_r2_s15_1_l0_i1_e23, rpp_r2_s15_1_l0_i1_e24, rpp_r2_s15_1_l0_i1_e25, rpp_r2_s15_1_l0_i1_e26, rpp_r2_s15_1_l0_i1_e27, rpp_r2_s15_1_l0_i1_e28, rpp_r2_s15_1_l0_i1_e29, rpp_r2_s15_1_l0_i1_e30, rpp_r2_s15_1_l0_i1_e31, rpp_r2_s15_1_l0_i1_e32, rpp_r2_s15_1_l0_i1_e33, rpp_r2_s15_1_l0_i1_e34, rpp_r2_s15_1_l0_i1_e35, rpp_r2_s15_1_l0_i1_e36, rpp_r2_s15_1_l0_i1_e37, rpp_r2_s15_1_l0_i1_e38, rpp_r2_s15_1_l0_i1_e39, rpp_r2_s15_1_l0_i1_e40, rpp_r2_s15_1_l0_i1_e41, rpp_r2_s15_1_l0_i1_e42, rpp_r2_s15_1_l0_i1_e43, rpp_r2_s15_1_l0_i1_e44, rpp_r2_s15_1_l0_i1_e45, rpp_r2_s15_1_l0_i1_e46, rpp_r2_s15_1_l0_i1_e47, rpp_r2_s15_1_l0_i1_e48, rpp_r2_s15_1_l0_i1_e49, rpp_r2_s15_1_l0_i1_e50, rpp_r2_s15_1_l0_i1_e51]
theorem rpp_r2_s15_1_l0_i1_ok : rpp_r2_s15_1_l0_i1.all (QuarticRppEntryIgnition.check 19 (113 / 40) (31 / 10) none) = true := by
  simp only [rpp_r2_s15_1_l0_i1, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s15_1_l0_i1_e0_ok, rpp_r2_s15_1_l0_i1_e1_ok, rpp_r2_s15_1_l0_i1_e2_ok, rpp_r2_s15_1_l0_i1_e3_ok, rpp_r2_s15_1_l0_i1_e4_ok, rpp_r2_s15_1_l0_i1_e5_ok, rpp_r2_s15_1_l0_i1_e6_ok, rpp_r2_s15_1_l0_i1_e7_ok, rpp_r2_s15_1_l0_i1_e8_ok, rpp_r2_s15_1_l0_i1_e9_ok, rpp_r2_s15_1_l0_i1_e10_ok, rpp_r2_s15_1_l0_i1_e11_ok, rpp_r2_s15_1_l0_i1_e12_ok, rpp_r2_s15_1_l0_i1_e13_ok, rpp_r2_s15_1_l0_i1_e14_ok, rpp_r2_s15_1_l0_i1_e15_ok, rpp_r2_s15_1_l0_i1_e16_ok, rpp_r2_s15_1_l0_i1_e17_ok, rpp_r2_s15_1_l0_i1_e18_ok, rpp_r2_s15_1_l0_i1_e19_ok, rpp_r2_s15_1_l0_i1_e20_ok, rpp_r2_s15_1_l0_i1_e21_ok, rpp_r2_s15_1_l0_i1_e22_ok, rpp_r2_s15_1_l0_i1_e23_ok, rpp_r2_s15_1_l0_i1_e24_ok, rpp_r2_s15_1_l0_i1_e25_ok, rpp_r2_s15_1_l0_i1_e26_ok, rpp_r2_s15_1_l0_i1_e27_ok, rpp_r2_s15_1_l0_i1_e28_ok, rpp_r2_s15_1_l0_i1_e29_ok, rpp_r2_s15_1_l0_i1_e30_ok, rpp_r2_s15_1_l0_i1_e31_ok, rpp_r2_s15_1_l0_i1_e32_ok, rpp_r2_s15_1_l0_i1_e33_ok, rpp_r2_s15_1_l0_i1_e34_ok, rpp_r2_s15_1_l0_i1_e35_ok, rpp_r2_s15_1_l0_i1_e36_ok, rpp_r2_s15_1_l0_i1_e37_ok, rpp_r2_s15_1_l0_i1_e38_ok, rpp_r2_s15_1_l0_i1_e39_ok, rpp_r2_s15_1_l0_i1_e40_ok, rpp_r2_s15_1_l0_i1_e41_ok, rpp_r2_s15_1_l0_i1_e42_ok, rpp_r2_s15_1_l0_i1_e43_ok, rpp_r2_s15_1_l0_i1_e44_ok, rpp_r2_s15_1_l0_i1_e45_ok, rpp_r2_s15_1_l0_i1_e46_ok, rpp_r2_s15_1_l0_i1_e47_ok, rpp_r2_s15_1_l0_i1_e48_ok, rpp_r2_s15_1_l0_i1_e49_ok, rpp_r2_s15_1_l0_i1_e50_ok, rpp_r2_s15_1_l0_i1_e51_ok]
def hw_r2_s15_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (85233 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 197509 100000 1 1 calc_s15_9)⟩, ⟨6, (445857 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 43109 20000 49583 25000 107079 100000 calc_s15_2)⟩, ⟨7, (240717 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 43109 20000 49583 25000 107079 100000 calc_s15_2)⟩, ⟨8, 6521, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 19297 10000 198509 100000 108687 100000 calc_s15_3)⟩, ⟨9, (71407 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 19297 10000 198509 100000 108687 100000 calc_s15_3)⟩, ⟨10, (19597 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 34707 20000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨11, (21687 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 34707 20000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨12, (12027 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 15671 10000 198791 100000 27731 25000 calc_s15_5)⟩, ⟨13, (6711 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 15671 10000 198791 100000 27731 25000 calc_s15_5)⟩, ⟨14, (1877 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 28413 20000 49727 25000 111761 100000 calc_s15_6)⟩]
theorem hw_r2_s15_2_l0_i0_ok : hw_r2_s15_2_l0_i0.all (QuarticHWEntryIgnition.check 19 (31 / 10) (69 / 20) none) = true := by native_decide
def rpp_r2_s15_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 19, (419 / 50000), ⟨[]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e0 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 19, (43 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e1 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 19, (53 / 2000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e2 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 19, (363 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e3 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 19, (113 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e4 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 19, (543 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e5 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 19, (161 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e6 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 19, (3 / 40), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (5 : ℚ) / 4096, (16 : ℚ) / 125⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e7 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 19, (439 / 5000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (9 : ℚ) / 500⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (11 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (13 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (19 : ℚ) / 500⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (23 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (8 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (17 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (9 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (43 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (27 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e8 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (127 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e9 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1171 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e10 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (169 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e11 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (783 / 5000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e12 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 10, 19, (203 / 2000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (27 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e13 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 11, 19, (117 / 1000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (79 : ℚ) / 500⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e14 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (169 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e15 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (783 / 5000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e16 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 19, (1351 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (4 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (11 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (6 : ℚ) / 125⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (53 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (27 : ℚ) / 400⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (147 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (21 : ℚ) / 250⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (11 : ℚ) / 125⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (53 : ℚ) / 500⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (59 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e17 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (783 / 5000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e18 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3 / 100), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e19 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (373 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e20 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (113 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e21 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (543 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e22 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (161 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e23 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (189 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e24 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (879 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e25 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (127 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e26 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1171 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e27 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (169 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e28 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (543 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e29 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (161 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e30 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (189 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e31 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (879 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e32 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (127 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e33 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1171 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e34 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 4, (169 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e35 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (879 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e36 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (127 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e37 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1171 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e38 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 7, (169 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e39 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1171 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e40 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 12, 9, (169 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e41 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (373 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e42_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e42 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (113 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e43_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e43 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (543 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e44_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e44 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (161 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e45_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e45 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (189 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e46_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e46 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (879 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e47_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e47 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (127 / 1250), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e48_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e48 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (1171 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e49_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e49 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (189 / 2500), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e50_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e50 = true := by native_decide
def rpp_r2_s15_2_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (879 / 10000), ⟨[([⟨(13 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (59 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (69 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (59 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i0_e51_ok : QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none rpp_r2_s15_2_l0_i0_e51 = true := by native_decide
def rpp_r2_s15_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r2_s15_2_l0_i0_e0, rpp_r2_s15_2_l0_i0_e1, rpp_r2_s15_2_l0_i0_e2, rpp_r2_s15_2_l0_i0_e3, rpp_r2_s15_2_l0_i0_e4, rpp_r2_s15_2_l0_i0_e5, rpp_r2_s15_2_l0_i0_e6, rpp_r2_s15_2_l0_i0_e7, rpp_r2_s15_2_l0_i0_e8, rpp_r2_s15_2_l0_i0_e9, rpp_r2_s15_2_l0_i0_e10, rpp_r2_s15_2_l0_i0_e11, rpp_r2_s15_2_l0_i0_e12, rpp_r2_s15_2_l0_i0_e13, rpp_r2_s15_2_l0_i0_e14, rpp_r2_s15_2_l0_i0_e15, rpp_r2_s15_2_l0_i0_e16, rpp_r2_s15_2_l0_i0_e17, rpp_r2_s15_2_l0_i0_e18, rpp_r2_s15_2_l0_i0_e19, rpp_r2_s15_2_l0_i0_e20, rpp_r2_s15_2_l0_i0_e21, rpp_r2_s15_2_l0_i0_e22, rpp_r2_s15_2_l0_i0_e23, rpp_r2_s15_2_l0_i0_e24, rpp_r2_s15_2_l0_i0_e25, rpp_r2_s15_2_l0_i0_e26, rpp_r2_s15_2_l0_i0_e27, rpp_r2_s15_2_l0_i0_e28, rpp_r2_s15_2_l0_i0_e29, rpp_r2_s15_2_l0_i0_e30, rpp_r2_s15_2_l0_i0_e31, rpp_r2_s15_2_l0_i0_e32, rpp_r2_s15_2_l0_i0_e33, rpp_r2_s15_2_l0_i0_e34, rpp_r2_s15_2_l0_i0_e35, rpp_r2_s15_2_l0_i0_e36, rpp_r2_s15_2_l0_i0_e37, rpp_r2_s15_2_l0_i0_e38, rpp_r2_s15_2_l0_i0_e39, rpp_r2_s15_2_l0_i0_e40, rpp_r2_s15_2_l0_i0_e41, rpp_r2_s15_2_l0_i0_e42, rpp_r2_s15_2_l0_i0_e43, rpp_r2_s15_2_l0_i0_e44, rpp_r2_s15_2_l0_i0_e45, rpp_r2_s15_2_l0_i0_e46, rpp_r2_s15_2_l0_i0_e47, rpp_r2_s15_2_l0_i0_e48, rpp_r2_s15_2_l0_i0_e49, rpp_r2_s15_2_l0_i0_e50, rpp_r2_s15_2_l0_i0_e51]
theorem rpp_r2_s15_2_l0_i0_ok : rpp_r2_s15_2_l0_i0.all (QuarticRppEntryIgnition.check 19 (31 / 10) (69 / 20) none) = true := by
  simp only [rpp_r2_s15_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s15_2_l0_i0_e0_ok, rpp_r2_s15_2_l0_i0_e1_ok, rpp_r2_s15_2_l0_i0_e2_ok, rpp_r2_s15_2_l0_i0_e3_ok, rpp_r2_s15_2_l0_i0_e4_ok, rpp_r2_s15_2_l0_i0_e5_ok, rpp_r2_s15_2_l0_i0_e6_ok, rpp_r2_s15_2_l0_i0_e7_ok, rpp_r2_s15_2_l0_i0_e8_ok, rpp_r2_s15_2_l0_i0_e9_ok, rpp_r2_s15_2_l0_i0_e10_ok, rpp_r2_s15_2_l0_i0_e11_ok, rpp_r2_s15_2_l0_i0_e12_ok, rpp_r2_s15_2_l0_i0_e13_ok, rpp_r2_s15_2_l0_i0_e14_ok, rpp_r2_s15_2_l0_i0_e15_ok, rpp_r2_s15_2_l0_i0_e16_ok, rpp_r2_s15_2_l0_i0_e17_ok, rpp_r2_s15_2_l0_i0_e18_ok, rpp_r2_s15_2_l0_i0_e19_ok, rpp_r2_s15_2_l0_i0_e20_ok, rpp_r2_s15_2_l0_i0_e21_ok, rpp_r2_s15_2_l0_i0_e22_ok, rpp_r2_s15_2_l0_i0_e23_ok, rpp_r2_s15_2_l0_i0_e24_ok, rpp_r2_s15_2_l0_i0_e25_ok, rpp_r2_s15_2_l0_i0_e26_ok, rpp_r2_s15_2_l0_i0_e27_ok, rpp_r2_s15_2_l0_i0_e28_ok, rpp_r2_s15_2_l0_i0_e29_ok, rpp_r2_s15_2_l0_i0_e30_ok, rpp_r2_s15_2_l0_i0_e31_ok, rpp_r2_s15_2_l0_i0_e32_ok, rpp_r2_s15_2_l0_i0_e33_ok, rpp_r2_s15_2_l0_i0_e34_ok, rpp_r2_s15_2_l0_i0_e35_ok, rpp_r2_s15_2_l0_i0_e36_ok, rpp_r2_s15_2_l0_i0_e37_ok, rpp_r2_s15_2_l0_i0_e38_ok, rpp_r2_s15_2_l0_i0_e39_ok, rpp_r2_s15_2_l0_i0_e40_ok, rpp_r2_s15_2_l0_i0_e41_ok, rpp_r2_s15_2_l0_i0_e42_ok, rpp_r2_s15_2_l0_i0_e43_ok, rpp_r2_s15_2_l0_i0_e44_ok, rpp_r2_s15_2_l0_i0_e45_ok, rpp_r2_s15_2_l0_i0_e46_ok, rpp_r2_s15_2_l0_i0_e47_ok, rpp_r2_s15_2_l0_i0_e48_ok, rpp_r2_s15_2_l0_i0_e49_ok, rpp_r2_s15_2_l0_i0_e50_ok, rpp_r2_s15_2_l0_i0_e51_ok]
def hw_r2_s15_2_l0_i1 : List QuarticHWEntryIgnition := [⟨5, (948561 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 197509 100000 1 1 calc_s15_9)⟩, ⟨6, (96191 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 239 80 98933 50000 25617 25000 calc_s15_0)⟩, ⟨7, (255107 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 22843 10000 49583 25000 107079 100000 calc_s15_2)⟩, ⟨8, (137731 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 22843 10000 49583 25000 107079 100000 calc_s15_2)⟩, ⟨9, (18639 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 5037 2500 198509 100000 108687 100000 calc_s15_3)⟩, ⟨10, 2041, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 5037 2500 198509 100000 108687 100000 calc_s15_3)⟩, ⟨11, (2235 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 5037 2500 198509 100000 108687 100000 calc_s15_3)⟩, ⟨12, (12351 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 8931 5000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨13, (3417 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 8931 5000 198659 100000 27481 25000 calc_s15_4)⟩, ⟨14, (1901 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 31821 20000 198791 100000 27731 25000 calc_s15_5)⟩]
theorem hw_r2_s15_2_l0_i1_ok : hw_r2_s15_2_l0_i1.all (QuarticHWEntryIgnition.check 19 (69 / 20) (19 / 5) none) = true := by native_decide
def rpp_r2_s15_2_l0_i1_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 19, (209 / 25000), ⟨[]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e0_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e0 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 19, (343 / 20000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e1_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e1 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 19, (1321 / 50000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e2_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e2 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 19, (181 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e3_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e3 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 19, (91 / 2000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e4_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e4 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 19, (271 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e5_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e5 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 19, (643 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e6_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e6 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 19, (3 / 40), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (5 : ℚ) / 4096, (16 : ℚ) / 125⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e7_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e7 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 19, (7 / 80), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (9 : ℚ) / 500⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (13 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (19 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 2048, (5 : ℚ) / 4096, (27 : ℚ) / 250⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (17 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e8_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e8 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1013 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e9_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e9 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1169 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e10_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e10 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (337 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e11_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e11 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e12 : QuarticRppEntryIgnition := ⟨.tang, 13, 8, (1561 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e12_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e12 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e13 : QuarticRppEntryIgnition := ⟨.tang, 10, 19, (253 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (7 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e13_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e13 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e14 : QuarticRppEntryIgnition := ⟨.tang, 11, 19, (73 / 625), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (7 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 25⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (79 : ℚ) / 500⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e14_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e14 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e15 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (337 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e15_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e15 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e16 : QuarticRppEntryIgnition := ⟨.tang, 13, 10, (1561 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e16_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e16 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 19, (1347 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (67 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (27 : ℚ) / 400⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (39 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (11 : ℚ) / 125⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (67 : ℚ) / 500⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e17_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e17 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e18 : QuarticRppEntryIgnition := ⟨.tang, 13, 11, (1561 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e18_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e18 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e19 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3031 / 100000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e19_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e19 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e20 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (377 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e20_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e20 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e21 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (91 / 2000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e21_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e21 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e22 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (271 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e22_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e22 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e23 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (643 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e23_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e23 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e24 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (377 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e24_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e24 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e25 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (219 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e25_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e25 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e26 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (1013 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e26_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e26 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e27 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1169 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e27_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e27 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e28 : QuarticRppEntryIgnition := ⟨.tang, 12, 1, (337 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e28_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e28 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e29 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (271 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e29_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e29 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e30 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (643 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e30_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e30 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e31 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (377 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e31_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e31 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e32 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (219 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e32_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e32 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e33 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (1013 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e33_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e33 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e34 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1169 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e34_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e34 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e35 : QuarticRppEntryIgnition := ⟨.tang, 12, 4, (337 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e35_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e35 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (219 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e36_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e36 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1013 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e37_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e37 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1169 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e38_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e38 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e39 : QuarticRppEntryIgnition := ⟨.tang, 12, 7, (337 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e39_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e39 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e40 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1169 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e40_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e40 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e41 : QuarticRppEntryIgnition := ⟨.tang, 12, 9, (337 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e41_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e41 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e42 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (377 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e42_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e42 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e43 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (91 / 2000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e43_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e43 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e44 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (271 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e44_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e44 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e45 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (643 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e45_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e45 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (377 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e46_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e46 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (219 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e47_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e47 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (1013 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e48_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e48 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e49 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (1169 / 10000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e49_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e49 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e50 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (377 / 5000), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e50_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e50 = true := by native_decide
def rpp_r2_s15_2_l0_i1_e51 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (219 / 2500), ⟨[([⟨(59 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(59 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(49 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(49 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(39 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(39 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(29 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(29 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(19 : ℚ) / 20, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s15_2_l0_i1_e51_ok : QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none rpp_r2_s15_2_l0_i1_e51 = true := by native_decide
def rpp_r2_s15_2_l0_i1 : List QuarticRppEntryIgnition := [rpp_r2_s15_2_l0_i1_e0, rpp_r2_s15_2_l0_i1_e1, rpp_r2_s15_2_l0_i1_e2, rpp_r2_s15_2_l0_i1_e3, rpp_r2_s15_2_l0_i1_e4, rpp_r2_s15_2_l0_i1_e5, rpp_r2_s15_2_l0_i1_e6, rpp_r2_s15_2_l0_i1_e7, rpp_r2_s15_2_l0_i1_e8, rpp_r2_s15_2_l0_i1_e9, rpp_r2_s15_2_l0_i1_e10, rpp_r2_s15_2_l0_i1_e11, rpp_r2_s15_2_l0_i1_e12, rpp_r2_s15_2_l0_i1_e13, rpp_r2_s15_2_l0_i1_e14, rpp_r2_s15_2_l0_i1_e15, rpp_r2_s15_2_l0_i1_e16, rpp_r2_s15_2_l0_i1_e17, rpp_r2_s15_2_l0_i1_e18, rpp_r2_s15_2_l0_i1_e19, rpp_r2_s15_2_l0_i1_e20, rpp_r2_s15_2_l0_i1_e21, rpp_r2_s15_2_l0_i1_e22, rpp_r2_s15_2_l0_i1_e23, rpp_r2_s15_2_l0_i1_e24, rpp_r2_s15_2_l0_i1_e25, rpp_r2_s15_2_l0_i1_e26, rpp_r2_s15_2_l0_i1_e27, rpp_r2_s15_2_l0_i1_e28, rpp_r2_s15_2_l0_i1_e29, rpp_r2_s15_2_l0_i1_e30, rpp_r2_s15_2_l0_i1_e31, rpp_r2_s15_2_l0_i1_e32, rpp_r2_s15_2_l0_i1_e33, rpp_r2_s15_2_l0_i1_e34, rpp_r2_s15_2_l0_i1_e35, rpp_r2_s15_2_l0_i1_e36, rpp_r2_s15_2_l0_i1_e37, rpp_r2_s15_2_l0_i1_e38, rpp_r2_s15_2_l0_i1_e39, rpp_r2_s15_2_l0_i1_e40, rpp_r2_s15_2_l0_i1_e41, rpp_r2_s15_2_l0_i1_e42, rpp_r2_s15_2_l0_i1_e43, rpp_r2_s15_2_l0_i1_e44, rpp_r2_s15_2_l0_i1_e45, rpp_r2_s15_2_l0_i1_e46, rpp_r2_s15_2_l0_i1_e47, rpp_r2_s15_2_l0_i1_e48, rpp_r2_s15_2_l0_i1_e49, rpp_r2_s15_2_l0_i1_e50, rpp_r2_s15_2_l0_i1_e51]
theorem rpp_r2_s15_2_l0_i1_ok : rpp_r2_s15_2_l0_i1.all (QuarticRppEntryIgnition.check 19 (69 / 20) (19 / 5) none) = true := by
  simp only [rpp_r2_s15_2_l0_i1, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s15_2_l0_i1_e0_ok, rpp_r2_s15_2_l0_i1_e1_ok, rpp_r2_s15_2_l0_i1_e2_ok, rpp_r2_s15_2_l0_i1_e3_ok, rpp_r2_s15_2_l0_i1_e4_ok, rpp_r2_s15_2_l0_i1_e5_ok, rpp_r2_s15_2_l0_i1_e6_ok, rpp_r2_s15_2_l0_i1_e7_ok, rpp_r2_s15_2_l0_i1_e8_ok, rpp_r2_s15_2_l0_i1_e9_ok, rpp_r2_s15_2_l0_i1_e10_ok, rpp_r2_s15_2_l0_i1_e11_ok, rpp_r2_s15_2_l0_i1_e12_ok, rpp_r2_s15_2_l0_i1_e13_ok, rpp_r2_s15_2_l0_i1_e14_ok, rpp_r2_s15_2_l0_i1_e15_ok, rpp_r2_s15_2_l0_i1_e16_ok, rpp_r2_s15_2_l0_i1_e17_ok, rpp_r2_s15_2_l0_i1_e18_ok, rpp_r2_s15_2_l0_i1_e19_ok, rpp_r2_s15_2_l0_i1_e20_ok, rpp_r2_s15_2_l0_i1_e21_ok, rpp_r2_s15_2_l0_i1_e22_ok, rpp_r2_s15_2_l0_i1_e23_ok, rpp_r2_s15_2_l0_i1_e24_ok, rpp_r2_s15_2_l0_i1_e25_ok, rpp_r2_s15_2_l0_i1_e26_ok, rpp_r2_s15_2_l0_i1_e27_ok, rpp_r2_s15_2_l0_i1_e28_ok, rpp_r2_s15_2_l0_i1_e29_ok, rpp_r2_s15_2_l0_i1_e30_ok, rpp_r2_s15_2_l0_i1_e31_ok, rpp_r2_s15_2_l0_i1_e32_ok, rpp_r2_s15_2_l0_i1_e33_ok, rpp_r2_s15_2_l0_i1_e34_ok, rpp_r2_s15_2_l0_i1_e35_ok, rpp_r2_s15_2_l0_i1_e36_ok, rpp_r2_s15_2_l0_i1_e37_ok, rpp_r2_s15_2_l0_i1_e38_ok, rpp_r2_s15_2_l0_i1_e39_ok, rpp_r2_s15_2_l0_i1_e40_ok, rpp_r2_s15_2_l0_i1_e41_ok, rpp_r2_s15_2_l0_i1_e42_ok, rpp_r2_s15_2_l0_i1_e43_ok, rpp_r2_s15_2_l0_i1_e44_ok, rpp_r2_s15_2_l0_i1_e45_ok, rpp_r2_s15_2_l0_i1_e46_ok, rpp_r2_s15_2_l0_i1_e47_ok, rpp_r2_s15_2_l0_i1_e48_ok, rpp_r2_s15_2_l0_i1_e49_ok, rpp_r2_s15_2_l0_i1_e50_ok, rpp_r2_s15_2_l0_i1_e51_ok]
end LonelyRunner.StagedCellsN2Delta20
