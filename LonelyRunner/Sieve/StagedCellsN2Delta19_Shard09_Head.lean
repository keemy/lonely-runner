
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

def calc_s09_0 : QuarticCalcNegCert := ⟨(2439 : ℚ) / 50000, (4881 : ℚ) / 100000, 8, (9251 : ℚ) / 12500, (18503 : ℚ) / 25000, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s09_1 : QuarticCalcNegCert := ⟨(559 : ℚ) / 4000, (6989 : ℚ) / 50000, 8, (34773 : ℚ) / 50000, (1391 : ℚ) / 2000, 4, (48907 : ℚ) / 50000, (4891 : ℚ) / 5000, 4⟩
def calc_s09_2 : QuarticCalcNegCert := ⟨(18231 : ℚ) / 100000, (9117 : ℚ) / 50000, 8, (2133 : ℚ) / 3125, (34129 : ℚ) / 50000, 4, (47199 : ℚ) / 50000, (47201 : ℚ) / 50000, 4⟩
def calc_s09_3 : QuarticCalcNegCert := ⟨(22313 : ℚ) / 100000, (5579 : ℚ) / 25000, 8, (33621 : ℚ) / 50000, (16811 : ℚ) / 25000, 4, (22971 : ℚ) / 25000, (5743 : ℚ) / 6250, 4⟩
def calc_s09_4 : QuarticCalcNegCert := ⟨(5247 : ℚ) / 20000, (13119 : ℚ) / 50000, 8, (16603 : ℚ) / 25000, (33207 : ℚ) / 50000, 4, (562 : ℚ) / 625, (44961 : ℚ) / 50000, 4⟩
def calc_s09_5 : QuarticCalcNegCert := ⟨(30009 : ℚ) / 100000, (7503 : ℚ) / 25000, 8, (32857 : ℚ) / 50000, (16429 : ℚ) / 25000, 4, (44161 : ℚ) / 50000, (22081 : ℚ) / 25000, 4⟩
def calc_s09_6 : QuarticCalcNegCert := ⟨(16823 : ℚ) / 50000, (33649 : ℚ) / 100000, 8, (32557 : ℚ) / 50000, (16279 : ℚ) / 25000, 4, (10873 : ℚ) / 12500, (21747 : ℚ) / 25000, 4⟩
def calc_s09_7 : QuarticCalcNegCert := ⟨(8109 : ℚ) / 20000, (10137 : ℚ) / 25000, 8, (32061 : ℚ) / 50000, (32063 : ℚ) / 50000, 4, (1697 : ℚ) / 2000, (21213 : ℚ) / 25000, 4⟩
def lmin_s09_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s09_1 : LagrangeMinCert := ⟨(1 : ℚ), (1 : ℚ), (1 : ℚ), 2, (14 : ℚ) / 23⟩
def lmin_s09_2 : LagrangeMinCert := ⟨(2 : ℚ), (1 : ℚ), (1 : ℚ), 4, (7 : ℚ) / 19⟩
def lmin_s09_3 : LagrangeMinCert := ⟨(5 : ℚ) / 2, (125 : ℚ) / 128, (63 : ℚ) / 64, 4, (9 : ℚ) / 29⟩
def lmin_s09_4 : LagrangeMinCert := ⟨(3 : ℚ), (61 : ℚ) / 64, (123 : ℚ) / 128, 4, (10 : ℚ) / 39⟩
def lmin_s09_5 : LagrangeMinCert := ⟨(13 : ℚ) / 4, (15 : ℚ) / 16, (121 : ℚ) / 128, 4, (4 : ℚ) / 17⟩
def lmin_s09_6 : LagrangeMinCert := ⟨(4 : ℚ), (117 : ℚ) / 128, (59 : ℚ) / 64, 4, (7 : ℚ) / 37⟩
def lmin_s09_7 : LagrangeMinCert := ⟨(5 : ℚ), (57 : ℚ) / 64, (115 : ℚ) / 128, 4, (10 : ℚ) / 67⟩
def lmin_s09_8 : LagrangeMinCert := ⟨(19 : ℚ) / 2, (13 : ℚ) / 16, (105 : ℚ) / 128, 4, (6 : ℚ) / 79⟩
def lmin_s09_9 : LagrangeMinCert := ⟨(16 : ℚ), (97 : ℚ) / 128, (49 : ℚ) / 64, 4, (4 : ℚ) / 91⟩
def lmin_s09_10 : LagrangeMinCert := ⟨(21 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 4, (5 : ℚ) / 151⟩
def lmin_s09_11 : LagrangeMinCert := ⟨(24 : ℚ), (23 : ℚ) / 32, (93 : ℚ) / 128, 4, (3 : ℚ) / 104⟩
def lmin_s09_12 : LagrangeMinCert := ⟨(26 : ℚ), (91 : ℚ) / 128, (23 : ℚ) / 32, 4, (3 : ℚ) / 113⟩
def lmin_s09_13 : LagrangeMinCert := ⟨(30 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (4 : ℚ) / 175⟩
def lmin_s09_14 : LagrangeMinCert := ⟨(33 : ℚ), (11 : ℚ) / 16, (89 : ℚ) / 128, 4, (2 : ℚ) / 97⟩
def lmin_s09_15 : LagrangeMinCert := ⟨(38 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 4, (1 : ℚ) / 56⟩
def lmin_s09_16 : LagrangeMinCert := ⟨(42 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (1 : ℚ) / 62⟩
def lmin_s09_17 : LagrangeMinCert := ⟨(43 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 191⟩
def lmin_s09_18 : LagrangeMinCert := ⟨(44 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 196⟩
def lmin_s09_19 : LagrangeMinCert := ⟨(47 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (1 : ℚ) / 70⟩
def lmin_s09_20 : LagrangeMinCert := ⟨(48 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (2 : ℚ) / 143⟩
def lmin_s09_21 : LagrangeMinCert := ⟨(49 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (1 : ℚ) / 73⟩
def lmin_s09_22 : LagrangeMinCert := ⟨(50 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 4, (2 : ℚ) / 149⟩
def lmin_s09_23 : LagrangeMinCert := ⟨(53 : ℚ), (83 : ℚ) / 128, (21 : ℚ) / 32, 4, (3 : ℚ) / 238⟩
def lmin_s09_24 : LagrangeMinCert := ⟨(57 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 4, (2 : ℚ) / 171⟩
def lmin_s09_25 : LagrangeMinCert := ⟨(60 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 4, (1 : ℚ) / 90⟩
def lmin_s09_26 : LagrangeMinCert := ⟨(61 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (1 : ℚ) / 92⟩
def lmin_s09_27 : LagrangeMinCert := ⟨(62 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (2 : ℚ) / 187⟩
def lmin_s09_28 : LagrangeMinCert := ⟨(65 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (1 : ℚ) / 98⟩
def lmin_s09_29 : LagrangeMinCert := ⟨(66 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (2 : ℚ) / 199⟩
def lmin_s09_30 : LagrangeMinCert := ⟨(68 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (1 : ℚ) / 103⟩
def lmin_s09_31 : LagrangeMinCert := ⟨(72 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (1 : ℚ) / 109⟩
def lmin_s09_32 : LagrangeMinCert := ⟨(74 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (1 : ℚ) / 112⟩
def lmin_s09_33 : LagrangeMinCert := ⟨(77 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (1 : ℚ) / 117⟩
def lmin_s09_34 : LagrangeMinCert := ⟨(80 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (2 : ℚ) / 243⟩
def lmin_s09_35 : LagrangeMinCert := ⟨(82 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (1 : ℚ) / 125⟩
def lmin_s09_36 : LagrangeMinCert := ⟨(88 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (1 : ℚ) / 134⟩
def lmin_s09_37 : LagrangeMinCert := ⟨(89 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 136⟩
def lmin_s09_38 : LagrangeMinCert := ⟨(95 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 145⟩
def lmin_s09_39 : LagrangeMinCert := ⟨(103 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 158⟩
def lmin_s09_40 : LagrangeMinCert := ⟨(108 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 166⟩
def lmin_s09_41 : LagrangeMinCert := ⟨(112 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 172⟩
def lmin_s09_42 : LagrangeMinCert := ⟨(115 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 177⟩
def lmin_s09_43 : LagrangeMinCert := ⟨(117 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 180⟩
def lmin_s09_44 : LagrangeMinCert := ⟨(126 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 194⟩
def lmin_s09_45 : LagrangeMinCert := ⟨(150 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 233⟩
def lmin_s09_46 : LagrangeMinCert := ⟨(160 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 249⟩
def lmin_s09_47 : LagrangeMinCert := ⟨(196 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 306⟩
def lmin_s09_48 : LagrangeMinCert := ⟨(200 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 313⟩
def lmin_s09_49 : LagrangeMinCert := ⟨(210 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 330⟩
def lmin_s09_50 : LagrangeMinCert := ⟨(240 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 378⟩
def lmin_s09_51 : LagrangeMinCert := ⟨(260 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 411⟩
def lmin_s09_52 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s09_53 : LagrangeMinCert := ⟨(290 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 460⟩
def lmin_s09_54 : LagrangeMinCert := ⟨(330 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 525⟩
def lmin_s09_55 : LagrangeMinCert := ⟨(370 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 590⟩
def lmin_s09_56 : LagrangeMinCert := ⟨(380 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 606⟩
def lmin_s09_57 : LagrangeMinCert := ⟨(440 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 704⟩
def lmin_s09_58 : LagrangeMinCert := ⟨(460 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 739⟩
def lmin_s09_59 : LagrangeMinCert := ⟨(480 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 770⟩
def lmin_s09_60 : LagrangeMinCert := ⟨(490 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 786⟩
def lmin_s09_61 : LagrangeMinCert := ⟨(500 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 802⟩
def lmin_s09_62 : LagrangeMinCert := ⟨(510 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 819⟩
def lmin_s09_63 : LagrangeMinCert := ⟨(530 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 854⟩
def lmin_s09_64 : LagrangeMinCert := ⟨(540 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 869⟩
def lmin_s09_65 : LagrangeMinCert := ⟨(550 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 885⟩
def lmin_s09_66 : LagrangeMinCert := ⟨(560 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 901⟩
def lmin_s09_67 : LagrangeMinCert := ⟨(580 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 939⟩
def lmin_s09_68 : LagrangeMinCert := ⟨(590 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 954⟩
def lmin_s09_69 : LagrangeMinCert := ⟨(620 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1001⟩
def lmin_s09_70 : LagrangeMinCert := ⟨(640 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1033⟩
def lmin_s09_71 : LagrangeMinCert := ⟨(670 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1087⟩
def lmin_s09_72 : LagrangeMinCert := ⟨(690 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1118⟩
def lmin_s09_73 : LagrangeMinCert := ⟨(740 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1199⟩
def lmin_s09_74 : LagrangeMinCert := ⟨(750 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1222⟩
def lmin_s09_75 : LagrangeMinCert := ⟨(760 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1238⟩
def lmin_s09_76 : LagrangeMinCert := ⟨(770 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1253⟩
def lmin_s09_77 : LagrangeMinCert := ⟨(780 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1268⟩
def lmin_s09_78 : LagrangeMinCert := ⟨(830 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1348⟩
def lmin_s09_79 : LagrangeMinCert := ⟨(860 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1406⟩
def lmin_s09_80 : LagrangeMinCert := ⟨(870 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1421⟩
def lmin_s09_81 : LagrangeMinCert := ⟨(890 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1451⟩
def lmin_s09_82 : LagrangeMinCert := ⟨(920 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1499⟩
def lmin_s09_83 : LagrangeMinCert := ⟨(930 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1515⟩
def lmin_s09_84 : LagrangeMinCert := ⟨(970 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1581⟩
def lmin_s09_85 : LagrangeMinCert := ⟨(980 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1607⟩
def lmin_s09_86 : LagrangeMinCert := ⟨(990 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1622⟩
def lmin_s09_87 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s09_88 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s09_89 : LagrangeMinCert := ⟨(1200 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 4, (1 : ℚ) / 1967⟩
def lmin_s09_90 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s09_91 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s09_92 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s09_93 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s09_94 : LagrangeMinCert := ⟨(1700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2824⟩
def lmin_s09_95 : LagrangeMinCert := ⟨(1800 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2977⟩
def lmin_s09_96 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s09_97 : LagrangeMinCert := ⟨(2000 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3327⟩
def lmin_s09_98 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s09_99 : LagrangeMinCert := ⟨(2200 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3643⟩
def lmin_s09_100 : LagrangeMinCert := ⟨(2300 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3841⟩
def lmin_s09_101 : LagrangeMinCert := ⟨(2400 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3993⟩
def lmin_s09_102 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s09_103 : LagrangeMinCert := ⟨(2600 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4317⟩
def lmin_s09_104 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s09_105 : LagrangeMinCert := ⟨(2800 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4671⟩
def lmin_s09_106 : LagrangeMinCert := ⟨(2900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4829⟩
def lmin_s09_107 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s09_108 : LagrangeMinCert := ⟨(3100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 5162⟩
def lmin_s09_109 : LagrangeMinCert := ⟨(3200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5361⟩
def lmin_s09_110 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s09_111 : LagrangeMinCert := ⟨(3400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5675⟩
def lmin_s09_112 : LagrangeMinCert := ⟨(3500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5838⟩
def lmin_s09_113 : LagrangeMinCert := ⟨(3600 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 6007⟩
def lmin_s09_114 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s09_115 : LagrangeMinCert := ⟨(3900 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6531⟩
def lmin_s09_116 : LagrangeMinCert := ⟨(4000 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6691⟩
def lmin_s09_117 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s09_118 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s09_119 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s09_120 : LagrangeMinCert := ⟨(4600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7720⟩
def lmin_s09_121 : LagrangeMinCert := ⟨(4800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8043⟩
def lmin_s09_122 : LagrangeMinCert := ⟨(4900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8209⟩
def lmin_s09_123 : LagrangeMinCert := ⟨(5000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8379⟩
def lmin_s09_124 : LagrangeMinCert := ⟨(5100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8628⟩
def lmin_s09_125 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s09_126 : LagrangeMinCert := ⟨(5300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8931⟩
def lmin_s09_127 : LagrangeMinCert := ⟨(5400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9086⟩
def lmin_s09_128 : LagrangeMinCert := ⟨(5500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9244⟩
def lmin_s09_129 : LagrangeMinCert := ⟨(5700 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9569⟩
def lmin_s09_130 : LagrangeMinCert := ⟨(5800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9736⟩
def lmin_s09_131 : LagrangeMinCert := ⟨(5900 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9905⟩
def lmin_s09_132 : LagrangeMinCert := ⟨(6100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10332⟩
def lmin_s09_133 : LagrangeMinCert := ⟨(6200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10483⟩
def lmin_s09_134 : LagrangeMinCert := ⟨(6300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10636⟩
def lmin_s09_135 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s09_136 : LagrangeMinCert := ⟨(6500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10949⟩
def lmin_s09_137 : LagrangeMinCert := ⟨(6700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11272⟩
def lmin_s09_138 : LagrangeMinCert := ⟨(6800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11436⟩
def lmin_s09_139 : LagrangeMinCert := ⟨(6900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11603⟩
def lmin_s09_140 : LagrangeMinCert := ⟨(7000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11773⟩
def lmin_s09_141 : LagrangeMinCert := ⟨(7100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11945⟩
def lmin_s09_142 : LagrangeMinCert := ⟨(7200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12234⟩
def lmin_s09_143 : LagrangeMinCert := ⟨(7300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12383⟩
def lmin_s09_144 : LagrangeMinCert := ⟨(7500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12688⟩
def lmin_s09_145 : LagrangeMinCert := ⟨(7600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12843⟩
def lmin_s09_146 : LagrangeMinCert := ⟨(7700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13000⟩
def lmin_s09_147 : LagrangeMinCert := ⟨(8000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13482⟩
def lmin_s09_148 : LagrangeMinCert := ⟨(8100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13646⟩
def lmin_s09_149 : LagrangeMinCert := ⟨(8200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13813⟩
def lmin_s09_150 : LagrangeMinCert := ⟨(8600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14644⟩
def lmin_s09_151 : LagrangeMinCert := ⟨(8700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14793⟩
def lmin_s09_152 : LagrangeMinCert := ⟨(8800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14943⟩
def lmin_s09_153 : LagrangeMinCert := ⟨(8900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15095⟩
def lmin_s09_154 : LagrangeMinCert := ⟨(9000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15249⟩
def lmin_s09_155 : LagrangeMinCert := ⟨(9400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15878⟩
def lmin_s09_156 : LagrangeMinCert := ⟨(9600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16203⟩
def lmin_s09_157 : LagrangeMinCert := ⟨(9700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16368⟩
def lmin_s09_158 : LagrangeMinCert := ⟨(9800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16534⟩
def lmin_s09_159 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s09_160 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s09_161 : LagrangeMinCert := ⟨(12000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 20273⟩
def lmin_s09_162 : LagrangeMinCert := ⟨(13000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 22104⟩
def lmin_s09_163 : LagrangeMinCert := ⟨(14000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 23690⟩
def lmin_s09_164 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s09_165 : LagrangeMinCert := ⟨(16000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 27203⟩
def lmin_s09_166 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s09_167 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s09_168 : LagrangeMinCert := ⟨(20000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 33971⟩
def lmin_s09_169 : LagrangeMinCert := ⟨(21000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 35589⟩
def lmin_s09_170 : LagrangeMinCert := ⟨(22000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 37283⟩
def lmin_s09_171 : LagrangeMinCert := ⟨(23000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 39352⟩
def lmin_s09_172 : LagrangeMinCert := ⟨(24000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 40868⟩
def lmin_s09_173 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s09_174 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s09_175 : LagrangeMinCert := ⟨(27000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 45777⟩
def lmin_s09_176 : LagrangeMinCert := ⟨(28000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 48026⟩
def lmin_s09_177 : LagrangeMinCert := ⟨(30000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 51052⟩
def lmin_s09_178 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s09_179 : LagrangeMinCert := ⟨(32000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 54269⟩
def lmin_s09_180 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s09_181 : LagrangeMinCert := ⟨(35000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 59995⟩
def lmin_s09_182 : LagrangeMinCert := ⟨(36000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 61486⟩
def lmin_s09_183 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s09_184 : LagrangeMinCert := ⟨(38000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 64579⟩
def lmin_s09_185 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s09_186 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s09_187 : LagrangeMinCert := ⟨(43000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 73900⟩
def lmin_s09_188 : LagrangeMinCert := ⟨(44000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 75361⟩
def lmin_s09_189 : LagrangeMinCert := ⟨(45000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 76852⟩
def lmin_s09_190 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s09_191 : LagrangeMinCert := ⟨(47000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 79921⟩
def lmin_s09_192 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s09_193 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s09_194 : LagrangeMinCert := ⟨(50000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 84756⟩
def lmin_s09_195 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s09_196 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s09_197 : LagrangeMinCert := ⟨(53000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 91380⟩
def lmin_s09_198 : LagrangeMinCert := ⟨(54000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 92809⟩
def lmin_s09_199 : LagrangeMinCert := ⟨(55000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 94260⟩
def lmin_s09_200 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s09_201 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s09_202 : LagrangeMinCert := ⟨(58000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 98752⟩
def lmin_s09_203 : LagrangeMinCert := ⟨(59000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 100296⟩
def lmin_s09_204 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s09_205 : LagrangeMinCert := ⟨(61000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 103457⟩
def lmin_s09_206 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s09_207 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s09_208 : LagrangeMinCert := ⟨(64000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 108386⟩
def lmin_s09_209 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s09_210 : LagrangeMinCert := ⟨(67000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 115504⟩
def lmin_s09_211 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s09_212 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s09_213 : LagrangeMinCert := ⟨(72000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 122773⟩
def lmin_s09_214 : LagrangeMinCert := ⟨(74000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 125807⟩
def lmin_s09_215 : LagrangeMinCert := ⟨(76000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 128916⟩
def lmin_s09_216 : LagrangeMinCert := ⟨(77000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 130499⟩
def lmin_s09_217 : LagrangeMinCert := ⟨(79000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 133724⟩
def lmin_s09_218 : LagrangeMinCert := ⟨(80000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 135366⟩
def lmin_s09_219 : LagrangeMinCert := ⟨(81000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 137028⟩
def lmin_s09_220 : LagrangeMinCert := ⟨(82000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 138711⟩
def lmin_s09_221 : LagrangeMinCert := ⟨(84000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 142139⟩
def lmin_s09_222 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s09_223 : LagrangeMinCert := ⟨(86000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 147978⟩
def lmin_s09_224 : LagrangeMinCert := ⟨(88000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 150824⟩
def lmin_s09_225 : LagrangeMinCert := ⟨(91000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 155198⟩
def lmin_s09_226 : LagrangeMinCert := ⟨(92000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 156683⟩
def lmin_s09_227 : LagrangeMinCert := ⟨(94000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 159698⟩
def lmin_s09_228 : LagrangeMinCert := ⟨(95000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 161227⟩
def lmin_s09_229 : LagrangeMinCert := ⟨(96000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 162770⟩
def lmin_s09_230 : LagrangeMinCert := ⟨(97000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 164328⟩
def lmin_s09_231 : LagrangeMinCert := ⟨(98000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 165901⟩
def lmin_s09_232 : LagrangeMinCert := ⟨(99000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 167490⟩
def lmin_s09_233 : LagrangeMinCert := ⟨(100000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 169093⟩
def lmin_s09_234 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s09_235 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s09_236 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s09_237 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s09_238 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s09_239 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s09_240 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s09_241 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s09_242 : LagrangeMinCert := ⟨(190000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 366434⟩
def lmin_s09_243 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s09_244 : LagrangeMinCert := ⟨(210000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 406535⟩
def lmin_s09_245 : LagrangeMinCert := ⟨(220000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 424404⟩
def lmin_s09_246 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s09_247 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s09_248 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s09_249 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s09_250 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s09_251 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s09_252 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s09_253 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s09_254 : LagrangeMinCert := ⟨(310000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 597872⟩
def lmin_s09_255 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s09_256 : LagrangeMinCert := ⟨(330000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 638763⟩
def lmin_s09_257 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s09_258 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s09_259 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s09_260 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s09_261 : LagrangeMinCert := ⟨(380000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 736316⟩
def lmin_s09_262 : LagrangeMinCert := ⟨(390000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 754266⟩
def lmin_s09_263 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s09_264 : LagrangeMinCert := ⟨(410000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 791488⟩
def lmin_s09_265 : LagrangeMinCert := ⟨(420000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 810782⟩
def lmin_s09_266 : LagrangeMinCert := ⟨(430000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 835765⟩
def lmin_s09_267 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s09_268 : LagrangeMinCert := ⟨(450000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 871070⟩
def lmin_s09_269 : LagrangeMinCert := ⟨(460000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 889277⟩
def lmin_s09_270 : LagrangeMinCert := ⟨(470000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 907865⟩
def lmin_s09_271 : LagrangeMinCert := ⟨(480000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 926842⟩
def lmin_s09_272 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s09_273 : LagrangeMinCert := ⟨(500000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 972474⟩
def lmin_s09_274 : LagrangeMinCert := ⟨(510000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 989854⟩
def lmin_s09_275 : LagrangeMinCert := ⟨(520000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1007545⟩
def lmin_s09_276 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s09_277 : LagrangeMinCert := ⟨(540000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1043880⟩
def lmin_s09_278 : LagrangeMinCert := ⟨(550000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1062536⟩
def lmin_s09_279 : LagrangeMinCert := ⟨(560000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1081525⟩
def lmin_s09_280 : LagrangeMinCert := ⟨(570000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1100853⟩
def lmin_s09_281 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s09_282 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s09_283 : LagrangeMinCert := ⟨(600000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1164159⟩
def lmin_s09_284 : LagrangeMinCert := ⟨(610000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1181895⟩
def lmin_s09_285 : LagrangeMinCert := ⟨(620000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1199901⟩
def lmin_s09_286 : LagrangeMinCert := ⟨(630000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1218181⟩
def lmin_s09_287 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s09_288 : LagrangeMinCert := ⟨(650000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1255580⟩
def lmin_s09_289 : LagrangeMinCert := ⟨(670000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1294127⟩
def lmin_s09_290 : LagrangeMinCert := ⟨(680000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1324584⟩
def lmin_s09_291 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s09_292 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s09_293 : LagrangeMinCert := ⟨(720000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1394520⟩
def lmin_s09_294 : LagrangeMinCert := ⟨(730000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1412573⟩
def lmin_s09_295 : LagrangeMinCert := ⟨(740000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1430860⟩
def lmin_s09_296 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s09_297 : LagrangeMinCert := ⟨(760000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1468147⟩
def lmin_s09_298 : LagrangeMinCert := ⟨(780000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1506405⟩
def lmin_s09_299 : LagrangeMinCert := ⟨(790000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1525906⟩
def lmin_s09_300 : LagrangeMinCert := ⟨(800000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1558572⟩
def lmin_s09_301 : LagrangeMinCert := ⟨(810000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1575661⟩
def lmin_s09_302 : LagrangeMinCert := ⟨(820000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1592938⟩
def lmin_s09_303 : LagrangeMinCert := ⟨(850000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1645912⟩
def lmin_s09_304 : LagrangeMinCert := ⟨(880000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1700647⟩
def lmin_s09_305 : LagrangeMinCert := ⟨(890000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1719294⟩
def lmin_s09_306 : LagrangeMinCert := ⟨(920000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1776468⟩
def lmin_s09_307 : LagrangeMinCert := ⟨(940000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1832534⟩
def lmin_s09_308 : LagrangeMinCert := ⟨(950000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1849493⟩
def lmin_s09_309 : LagrangeMinCert := ⟨(970000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1883883⟩
def lmin_s09_310 : LagrangeMinCert := ⟨(980000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1901316⟩
def lmin_s09_311 : LagrangeMinCert := ⟨(1000000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1936670⟩
def lmin_s09_312 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s09_313 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s09_314 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s09_315 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s09_316 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s09_317 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s09_318 : LagrangeMinCert := ⟨(1700000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3285866⟩
def lmin_s09_319 : LagrangeMinCert := ⟨(1800000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3469027⟩
def lmin_s09_320 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s09_321 : LagrangeMinCert := ⟨(2000000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3869565⟩
def lmin_s09_322 : LagrangeMinCert := ⟨(2100000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4048027⟩
def lmin_s09_323 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s09_324 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s09_325 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s09_326 : LagrangeMinCert := ⟨(2500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4817793⟩
def lmin_s09_327 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s09_328 : LagrangeMinCert := ⟨(2700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5191014⟩
def lmin_s09_329 : LagrangeMinCert := ⟨(2800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5433943⟩
def lmin_s09_330 : LagrangeMinCert := ⟨(2900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5603486⟩
def lmin_s09_331 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s09_332 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s09_333 : LagrangeMinCert := ⟨(3200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6144505⟩
def lmin_s09_334 : LagrangeMinCert := ⟨(3300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6336208⟩
def lmin_s09_335 : LagrangeMinCert := ⟨(3400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6592372⟩
def lmin_s09_336 : LagrangeMinCert := ⟨(3500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6760447⟩
def lmin_s09_337 : LagrangeMinCert := ⟨(3600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6932806⟩
def lmin_s09_338 : LagrangeMinCert := ⟨(3700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7109557⟩
def lmin_s09_339 : LagrangeMinCert := ⟨(3800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7290812⟩
def lmin_s09_340 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s09_341 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s09_342 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s09_343 : LagrangeMinCert := ⟨(4400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8460649⟩
def lmin_s09_344 : LagrangeMinCert := ⟨(4500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8636065⟩
def lmin_s09_345 : LagrangeMinCert := ⟨(4600000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8815117⟩
def lmin_s09_346 : LagrangeMinCert := ⟨(4700000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8997880⟩
def lmin_s09_347 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s09_348 : LagrangeMinCert := ⟨(4900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9374846⟩
def lmin_s09_349 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s09_350 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s09_351 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s09_352 : LagrangeMinCert := ⟨(5300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10195652⟩
def lmin_s09_353 : LagrangeMinCert := ⟨(5400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10366678⟩
def lmin_s09_354 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s09_355 : LagrangeMinCert := ⟨(5600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10717382⟩
def lmin_s09_356 : LagrangeMinCert := ⟨(5700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10897157⟩
def lmin_s09_357 : LagrangeMinCert := ⟨(5800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11079946⟩
def lmin_s09_358 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s09_359 : LagrangeMinCert := ⟨(6200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 11999328⟩
def lmin_s09_360 : LagrangeMinCert := ⟨(6300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12161286⟩
def lmin_s09_361 : LagrangeMinCert := ⟨(6500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12491786⟩
def lmin_s09_362 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s09_363 : LagrangeMinCert := ⟨(6700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12831265⟩
def lmin_s09_364 : LagrangeMinCert := ⟨(6800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13004447⟩
def lmin_s09_365 : LagrangeMinCert := ⟨(7000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13357853⟩
def lmin_s09_366 : LagrangeMinCert := ⟨(7100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13538139⟩
def lmin_s09_367 : LagrangeMinCert := ⟨(7200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13720858⟩
def lmin_s09_368 : LagrangeMinCert := ⟨(7300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13906042⟩
def lmin_s09_369 : LagrangeMinCert := ⟨(7400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14093725⟩
def lmin_s09_370 : LagrangeMinCert := ⟨(7500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14283939⟩
def lmin_s09_371 : LagrangeMinCert := ⟨(7700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14874929⟩
def lmin_s09_372 : LagrangeMinCert := ⟨(7800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15035524⟩
def lmin_s09_373 : LagrangeMinCert := ⟨(8000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15361934⟩
def lmin_s09_374 : LagrangeMinCert := ⟨(8100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15527785⟩
def lmin_s09_375 : LagrangeMinCert := ⟨(8200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15695427⟩
def lmin_s09_376 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s09_377 : LagrangeMinCert := ⟨(8400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16036157⟩
def lmin_s09_378 : LagrangeMinCert := ⟨(8500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16209285⟩
def lmin_s09_379 : LagrangeMinCert := ⟨(8800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16739961⟩
def lmin_s09_380 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s09_381 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s09_382 : LagrangeMinCert := ⟨(9300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17663291⟩
def lmin_s09_383 : LagrangeMinCert := ⟨(9400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17853978⟩
def lmin_s09_384 : LagrangeMinCert := ⟨(9800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18833096⟩
def lmin_s09_385 : LagrangeMinCert := ⟨(10000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 19157729⟩
def lmin_s09_386 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s09_387 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s09_388 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s09_389 : LagrangeMinCert := ⟨(14000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 26456926⟩
def lmin_s09_390 : LagrangeMinCert := ⟨(15000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 28305209⟩
def lmin_s09_391 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s09_392 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s09_393 : LagrangeMinCert := ⟨(18000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 33869477⟩
def lmin_s09_394 : LagrangeMinCert := ⟨(19000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 35712112⟩
def lmin_s09_395 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s09_396 : LagrangeMinCert := ⟨(21000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 39689529⟩
def lmin_s09_397 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s09_398 : LagrangeMinCert := ⟨(23000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 43101709⟩
def lmin_s09_399 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s09_400 : LagrangeMinCert := ⟨(25000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 47699722⟩
def lmin_s09_401 : LagrangeMinCert := ⟨(26000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 49242651⟩
def lmin_s09_402 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s09_403 : LagrangeMinCert := ⟨(28000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 52479804⟩
def lmin_s09_404 : LagrangeMinCert := ⟨(31000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 57738724⟩
def lmin_s09_405 : LagrangeMinCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 60996854⟩
def lmin_s09_406 : LagrangeMinCert := ⟨(33000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 62500840⟩
def lmin_s09_407 : LagrangeMinCert := ⟨(34000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 64041900⟩
def lmin_s09_408 : LagrangeMinCert := ⟨(35000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 65620947⟩
def lmin_s09_409 : LagrangeMinCert := ⟨(37000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 68896761⟩
def lmin_s09_410 : LagrangeMinCert := ⟨(38000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 70595469⟩
def lmin_s09_411 : LagrangeMinCert := ⟨(39000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 72336044⟩
def lmin_s09_412 : LagrangeMinCert := ⟨(40000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 74119515⟩
def lmin_s09_413 : LagrangeMinCert := ⟨(41000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 75946939⟩
def lmin_s09_414 : LagrangeMinCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 79672826⟩
def lmin_s09_415 : LagrangeMinCert := ⟨(43000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 81157288⟩
def lmin_s09_416 : LagrangeMinCert := ⟨(44000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 82669402⟩
def lmin_s09_417 : LagrangeMinCert := ⟨(45000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 84209681⟩
def lmin_s09_418 : LagrangeMinCert := ⟨(47000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 87376843⟩
def lmin_s09_419 : LagrangeMinCert := ⟨(48000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 89004803⟩
def lmin_s09_420 : LagrangeMinCert := ⟨(49000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 90663083⟩
def lmin_s09_421 : LagrangeMinCert := ⟨(50000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 92352248⟩
def lmin_s09_422 : LagrangeMinCert := ⟨(53000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 97610847⟩
def lmin_s09_423 : LagrangeMinCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 104065238⟩
def lmin_s09_424 : LagrangeMinCert := ⟨(58000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 108479947⟩
def lmin_s09_425 : LagrangeMinCert := ⟨(60000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 111526622⟩
def lmin_s09_426 : LagrangeMinCert := ⟨(61000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 113081889⟩
def lmin_s09_427 : LagrangeMinCert := ⟨(62000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 114658838⟩
def lmin_s09_428 : LagrangeMinCert := ⟨(63000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 116257771⟩
def lmin_s09_429 : LagrangeMinCert := ⟨(64000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 117878993⟩
def lmin_s09_430 : LagrangeMinCert := ⟨(65000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 119522816⟩
def lmin_s09_431 : LagrangeMinCert := ⟨(66000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 121189554⟩
def lmin_s09_432 : LagrangeMinCert := ⟨(67000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 122879525⟩
def lmin_s09_433 : LagrangeMinCert := ⟨(70000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 128092098⟩
def lmin_s09_434 : LagrangeMinCert := ⟨(73000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 133525688⟩
def lmin_s09_435 : LagrangeMinCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 140467903⟩
def lmin_s09_436 : LagrangeMinCert := ⟨(77000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 143384752⟩
def lmin_s09_437 : LagrangeMinCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 144865806⟩
def lmin_s09_438 : LagrangeMinCert := ⟨(81000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 149401366⟩
def lmin_s09_439 : LagrangeMinCert := ⟨(83000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 152503668⟩
def lmin_s09_440 : LagrangeMinCert := ⟨(84000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 154078886⟩
def lmin_s09_441 : LagrangeMinCert := ⟨(87000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 158902803⟩
def lmin_s09_442 : LagrangeMinCert := ⟨(88000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 160544095⟩
def lmin_s09_443 : LagrangeMinCert := ⟨(89000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 162202334⟩
def lmin_s09_444 : LagrangeMinCert := ⟨(94000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 170753903⟩
def lmin_s09_445 : LagrangeMinCert := ⟨(98000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 177918504⟩
def lmin_s09_446 : LagrangeMinCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 186742455⟩
def lmin_s09_447 : LagrangeMinCert := ⟨(110000000 : ℚ), (1001 : ℚ) / 10000, (501 : ℚ) / 5000, 4, (1 : ℚ) / 268300490⟩
def lmin_s09_448 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s09_449 : LagrangeMinCert := ⟨(130000000 : ℚ), (49 : ℚ) / 500, (981 : ℚ) / 10000, 4, (1 : ℚ) / 317632941⟩
def lmin_s09_450 : LagrangeMinCert := ⟨(140000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 342323935⟩
def lmin_s09_451 : LagrangeMinCert := ⟨(150000000 : ℚ), (481 : ℚ) / 5000, (963 : ℚ) / 10000, 4, (1 : ℚ) / 367038338⟩
def lmin_s09_452 : LagrangeMinCert := ⟨(160000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 391752284⟩
def lmin_s09_453 : LagrangeMinCert := ⟨(170000000 : ℚ), (947 : ℚ) / 10000, (237 : ℚ) / 2500, 4, (1 : ℚ) / 416493302⟩
def lmin_s09_454 : LagrangeMinCert := ⟨(180000000 : ℚ), (47 : ℚ) / 500, (941 : ℚ) / 10000, 4, (1 : ℚ) / 441244879⟩
def lmin_s09_455 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s09_456 : LagrangeMinCert := ⟨(200000000 : ℚ), (58 : ℚ) / 625, (929 : ℚ) / 10000, 4, (1 : ℚ) / 490764903⟩
def lmin_s09_457 : LagrangeMinCert := ⟨(210000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 515550463⟩
def lmin_s09_458 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s09_459 : LagrangeMinCert := ⟨(240000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 589938856⟩
def lmin_s09_460 : LagrangeMinCert := ⟨(250000000 : ℚ), (451 : ℚ) / 5000, (903 : ℚ) / 10000, 4, (1 : ℚ) / 614760301⟩
def lmin_s09_461 : LagrangeMinCert := ⟨(260000000 : ℚ), (449 : ℚ) / 5000, (899 : ℚ) / 10000, 4, (1 : ℚ) / 639577451⟩
def lmin_s09_462 : LagrangeMinCert := ⟨(270000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 664424751⟩
def lmin_s09_463 : LagrangeMinCert := ⟨(280000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 689259934⟩
def lmin_s09_464 : LagrangeMinCert := ⟨(290000000 : ℚ), (177 : ℚ) / 2000, (443 : ℚ) / 5000, 4, (1 : ℚ) / 714108466⟩
def lmin_s09_465 : LagrangeMinCert := ⟨(300000000 : ℚ), (441 : ℚ) / 5000, (883 : ℚ) / 10000, 4, (1 : ℚ) / 738944770⟩
def lmin_s09_466 : LagrangeMinCert := ⟨(310000000 : ℚ), (439 : ℚ) / 5000, (879 : ℚ) / 10000, 4, (1 : ℚ) / 763806217⟩
def lmin_s09_467 : LagrangeMinCert := ⟨(320000000 : ℚ), (437 : ℚ) / 5000, (7 : ℚ) / 80, 4, (1 : ℚ) / 788688211⟩
def lmin_s09_468 : LagrangeMinCert := ⟨(330000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 813543949⟩
def lmin_s09_469 : LagrangeMinCert := ⟨(350000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 863297510⟩
def lmin_s09_470 : LagrangeMinCert := ⟨(360000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 888212519⟩
def lmin_s09_471 : LagrangeMinCert := ⟨(370000000 : ℚ), (429 : ℚ) / 5000, (859 : ℚ) / 10000, 4, (1 : ℚ) / 913107501⟩
def lmin_s09_472 : LagrangeMinCert := ⟨(380000000 : ℚ), (107 : ℚ) / 1250, (857 : ℚ) / 10000, 4, (1 : ℚ) / 937975148⟩
def lmin_s09_473 : LagrangeMinCert := ⟨(390000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 962879106⟩
def lmin_s09_474 : LagrangeMinCert := ⟨(400000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 987794007⟩
def lmin_s09_475 : LagrangeMinCert := ⟨(430000000 : ℚ), (421 : ℚ) / 5000, (843 : ℚ) / 10000, 4, (1 : ℚ) / 1062558518⟩
def lmin_s09_476 : LagrangeMinCert := ⟨(460000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 1137338079⟩
def lmin_s09_477 : LagrangeMinCert := ⟨(470000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 1162263489⟩
def lmin_s09_478 : LagrangeMinCert := ⟨(480000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 1187200179⟩
def lmin_s09_479 : LagrangeMinCert := ⟨(490000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 1212144872⟩
def lmin_s09_480 : LagrangeMinCert := ⟨(510000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 1262076763⟩
def lmin_s09_481 : LagrangeMinCert := ⟨(520000000 : ℚ), (411 : ℚ) / 5000, (823 : ℚ) / 10000, 4, (1 : ℚ) / 1287031095⟩
def lmin_s09_482 : LagrangeMinCert := ⟨(550000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 1361886993⟩
def lmin_s09_483 : LagrangeMinCert := ⟨(570000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 1411830278⟩
def lmin_s09_484 : LagrangeMinCert := ⟨(600000000 : ℚ), (101 : ℚ) / 1250, (809 : ℚ) / 10000, 4, (1 : ℚ) / 1486759981⟩
def lmin_s09_485 : LagrangeMinCert := ⟨(630000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 1561719141⟩
def lmin_s09_486 : LagrangeMinCert := ⟨(650000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 1611762739⟩
def lmin_s09_487 : LagrangeMinCert := ⟨(660000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 1636710471⟩
def lmin_s09_488 : LagrangeMinCert := ⟨(670000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 1661754383⟩
def lmin_s09_489 : LagrangeMinCert := ⟨(700000000 : ℚ), (99 : ℚ) / 1250, (793 : ℚ) / 10000, 4, (1 : ℚ) / 1736730723⟩
def lmin_s09_490 : LagrangeMinCert := ⟨(710000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 1761726847⟩
def lmin_s09_491 : LagrangeMinCert := ⟨(730000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 1811757159⟩
def lmin_s09_492 : LagrangeMinCert := ⟨(740000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 1836837978⟩
def lmin_s09_493 : LagrangeMinCert := ⟨(770000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 1911834193⟩
def lmin_s09_494 : LagrangeMinCert := ⟨(780000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 1936899706⟩
def lmin_s09_495 : LagrangeMinCert := ⟨(790000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 1961901420⟩
def lmin_s09_496 : LagrangeMinCert := ⟨(800000000 : ℚ), (779 : ℚ) / 10000, (39 : ℚ) / 500, 4, (1 : ℚ) / 1986918464⟩
def lmin_s09_497 : LagrangeMinCert := ⟨(830000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 2062048098⟩
def lmin_s09_498 : LagrangeMinCert := ⟨(840000000 : ℚ), (387 : ℚ) / 5000, (31 : ℚ) / 400, 4, (1 : ℚ) / 2087069644⟩
def lmin_s09_499 : LagrangeMinCert := ⟨(860000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 2137137524⟩
def lmin_s09_500 : LagrangeMinCert := ⟨(880000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 2187304638⟩
def lmin_s09_501 : LagrangeMinCert := ⟨(890000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 2212335264⟩
def lmin_s09_502 : LagrangeMinCert := ⟨(950000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 2362616993⟩
def lmin_s09_503 : LagrangeMinCert := ⟨(960000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 2387676074⟩
def lmin_s09_504 : LagrangeMinCert := ⟨(980000000 : ℚ), (759 : ℚ) / 10000, (19 : ℚ) / 250, 4, (1 : ℚ) / 2437803049⟩
def lmin_s09_505 : LagrangeMinCert := ⟨(1000000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 2487942582⟩
def lmin_s09_506 : LagrangeMinCert := ⟨(1100000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 2738683982⟩
def lmin_s09_507 : LagrangeMinCert := ⟨(1200000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 2989554589⟩
def lmin_s09_508 : LagrangeMinCert := ⟨(1300000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 3240686651⟩
def lmin_s09_509 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s09_510 : LagrangeMinCert := ⟨(1500000000 : ℚ), (719 : ℚ) / 10000, (9 : ℚ) / 125, 4, (1 : ℚ) / 3743046009⟩
def lmin_s09_511 : LagrangeMinCert := ⟨(1600000000 : ℚ), (713 : ℚ) / 10000, (357 : ℚ) / 5000, 4, (1 : ℚ) / 3994457653⟩
def lmin_s09_512 : LagrangeMinCert := ⟨(1700000000 : ℚ), (177 : ℚ) / 2500, (709 : ℚ) / 10000, 4, (1 : ℚ) / 4245752877⟩
def lmin_s09_513 : LagrangeMinCert := ⟨(1800000000 : ℚ), (703 : ℚ) / 10000, (44 : ℚ) / 625, 4, (1 : ℚ) / 4497253320⟩
def lmin_s09_514 : LagrangeMinCert := ⟨(1900000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 4748910440⟩
def lmin_s09_515 : LagrangeMinCert := ⟨(2000000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 5000489799⟩
def lmin_s09_516 : LagrangeMinCert := ⟨(2200000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 5504243356⟩
def lmin_s09_517 : LagrangeMinCert := ⟨(2300000000 : ℚ), (341 : ℚ) / 5000, (683 : ℚ) / 10000, 4, (1 : ℚ) / 5755911234⟩
def lmin_s09_518 : LagrangeMinCert := ⟨(2400000000 : ℚ), (339 : ℚ) / 5000, (679 : ℚ) / 10000, 4, (1 : ℚ) / 6007865731⟩
def lmin_s09_519 : LagrangeMinCert := ⟨(2500000000 : ℚ), (337 : ℚ) / 5000, (27 : ℚ) / 400, 4, (1 : ℚ) / 6260085807⟩
def lmin_s09_520 : LagrangeMinCert := ⟨(2600000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 6511955379⟩
def lmin_s09_521 : LagrangeMinCert := ⟨(2700000000 : ℚ), (167 : ℚ) / 2500, (669 : ℚ) / 10000, 4, (1 : ℚ) / 6763987960⟩
def lmin_s09_522 : LagrangeMinCert := ⟨(2900000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 7268320930⟩
def lmin_s09_523 : LagrangeMinCert := ⟨(3100000000 : ℚ), (41 : ℚ) / 625, (657 : ℚ) / 10000, 4, (1 : ℚ) / 7773085698⟩
def lmin_s09_524 : LagrangeMinCert := ⟨(3500000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 8782666564⟩
def lmin_s09_525 : LagrangeMinCert := ⟨(4300000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 10803005814⟩
def lmin_s09_526 : LagrangeMinCert := ⟨(4500000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 11308744993⟩
def lmin_s09_527 : LagrangeMinCert := ⟨(4600000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 11561878133⟩
def lmin_s09_528 : LagrangeMinCert := ⟨(4900000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 12320484276⟩
def lmin_s09_529 : LagrangeMinCert := ⟨(5400000000 : ℚ), (153 : ℚ) / 2500, (613 : ℚ) / 10000, 4, (1 : ℚ) / 13584428813⟩
def lmin_s09_530 : LagrangeMinCert := ⟨(6400000000 : ℚ), (599 : ℚ) / 10000, (3 : ℚ) / 50, 4, (1 : ℚ) / 16115236209⟩
def lmin_s09_531 : LagrangeMinCert := ⟨(6900000000 : ℚ), (593 : ℚ) / 10000, (297 : ℚ) / 5000, 4, (1 : ℚ) / 17381878420⟩
def lmin_s09_532 : LagrangeMinCert := ⟨(7200000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 18141385575⟩
def lmin_s09_533 : LagrangeMinCert := ⟨(7600000000 : ℚ), (293 : ℚ) / 5000, (587 : ℚ) / 10000, 4, (1 : ℚ) / 19154705268⟩
def lmin_s09_534 : LagrangeMinCert := ⟨(7700000000 : ℚ), (117 : ℚ) / 2000, (293 : ℚ) / 5000, 4, (1 : ℚ) / 19408142098⟩
def lmin_s09_535 : LagrangeMinCert := ⟨(8300000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 20928045852⟩
def lmin_s09_536 : LagrangeMinCert := ⟨(8700000000 : ℚ), (36 : ℚ) / 625, (577 : ℚ) / 10000, 4, (1 : ℚ) / 21942727635⟩
def lmin_s09_537 : LagrangeMinCert := ⟨(8800000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 22196748086⟩
def lmin_s09_538 : LagrangeMinCert := ⟨(9400000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 23716695078⟩
def lmin_s09_539 : LagrangeMinCert := ⟨(9500000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 23970435933⟩
def lmin_s09_540 : LagrangeMinCert := ⟨(10000000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 25239204787⟩
def lmin_s09_541 : LagrangeMinCert := ⟨(11000000000 : ℚ), (559 : ℚ) / 10000, (7 : ℚ) / 125, 4, (1 : ℚ) / 27777128150⟩
def lmin_s09_542 : LagrangeMinCert := ⟨(12000000000 : ℚ), (553 : ℚ) / 10000, (277 : ℚ) / 5000, 4, (1 : ℚ) / 30314615115⟩
def lmin_s09_543 : LagrangeMinCert := ⟨(13000000000 : ℚ), (137 : ℚ) / 2500, (549 : ℚ) / 10000, 4, (1 : ℚ) / 32851631410⟩
def lmin_s09_544 : LagrangeMinCert := ⟨(14000000000 : ℚ), (543 : ℚ) / 10000, (34 : ℚ) / 625, 4, (1 : ℚ) / 35390835618⟩
def lmin_s09_545 : LagrangeMinCert := ⟨(16000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 40471298618⟩
def lmin_s09_546 : LagrangeMinCert := ⟨(18000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 45554146525⟩
def lmin_s09_547 : LagrangeMinCert := ⟨(19000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 48098054384⟩
def lmin_s09_548 : LagrangeMinCert := ⟨(20000000000 : ℚ), (519 : ℚ) / 10000, (13 : ℚ) / 250, 4, (1 : ℚ) / 50638952997⟩
def lmin_s09_549 : LagrangeMinCert := ⟨(21000000000 : ℚ), (129 : ℚ) / 2500, (517 : ℚ) / 10000, 4, (1 : ℚ) / 53181618181⟩
def lmin_s09_550 : LagrangeMinCert := ⟨(28000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 70996549907⟩
def lmin_s09_551 : LagrangeMinCert := ⟨(31000000000 : ℚ), (491 : ℚ) / 10000, (123 : ℚ) / 2500, 4, (1 : ℚ) / 78630982057⟩
def lmin_s09_552 : LagrangeMinCert := ⟨(32000000000 : ℚ), (489 : ℚ) / 10000, (49 : ℚ) / 1000, 4, (1 : ℚ) / 81177678234⟩
def lmin_s09_553 : LagrangeMinCert := ⟨(35000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 88816320468⟩
def lmin_s09_554 : LagrangeMinCert := ⟨(37000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 93914501320⟩
def lmin_s09_555 : LagrangeMinCert := ⟨(41000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 104104047201⟩
def lmin_s09_556 : LagrangeMinCert := ⟨(55000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 139790722606⟩
def lmin_s09_557 : LagrangeMinCert := ⟨(57000000000 : ℚ), (91 : ℚ) / 2000, (57 : ℚ) / 1250, 4, (1 : ℚ) / 144890722462⟩
def lmin_s09_558 : LagrangeMinCert := ⟨(59000000000 : ℚ), (453 : ℚ) / 10000, (227 : ℚ) / 5000, 4, (1 : ℚ) / 149991593723⟩
def lmin_s09_559 : LagrangeMinCert := ⟨(61000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 155093654563⟩
def lmin_s09_560 : LagrangeMinCert := ⟨(65000000000 : ℚ), (447 : ℚ) / 10000, (28 : ℚ) / 625, 4, (1 : ℚ) / 165306620781⟩
def lmin_s09_561 : LagrangeMinCert := ⟨(68000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 172949306870⟩
def lmin_s09_562 : LagrangeMinCert := ⟨(72000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 183154722631⟩
def lmin_s09_563 : LagrangeMinCert := ⟨(79000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 201038778618⟩
def lmin_s09_564 : LagrangeMinCert := ⟨(84000000000 : ℚ), (433 : ℚ) / 10000, (217 : ℚ) / 5000, 4, (1 : ℚ) / 213785539205⟩
def lmin_s09_565 : LagrangeMinCert := ⟨(85000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 216354180599⟩
def lmin_s09_566 : LagrangeMinCert := ⟨(88000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 223988691097⟩
def lmin_s09_567 : LagrangeMinCert := ⟨(91000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 231646922376⟩
def lmin_s09_568 : LagrangeMinCert := ⟨(92000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 234209942585⟩
def lmin_s09_569 : LagrangeMinCert := ⟨(100000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 254623655002⟩
def lmin_s09_570 : LagrangeMinCert := ⟨(110000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 280158087159⟩
def lmin_s09_571 : LagrangeMinCert := ⟨(120000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 305707203626⟩
def lmin_s09_572 : LagrangeMinCert := ⟨(130000000000 : ℚ), (41 : ℚ) / 1000, (411 : ℚ) / 10000, 4, (1 : ℚ) / 331243793960⟩
def lmin_s09_573 : LagrangeMinCert := ⟨(150000000000 : ℚ), (403 : ℚ) / 10000, (101 : ℚ) / 2500, 4, (1 : ℚ) / 382332345033⟩
def lmin_s09_574 : LagrangeMinCert := ⟨(160000000000 : ℚ), (399 : ℚ) / 10000, (1 : ℚ) / 25, 4, (1 : ℚ) / 407923658904⟩
def lmin_s09_575 : LagrangeMinCert := ⟨(170000000000 : ℚ), (99 : ℚ) / 2500, (397 : ℚ) / 10000, 4, (1 : ℚ) / 433475607170⟩
def lmin_s09_576 : LagrangeMinCert := ⟨(180000000000 : ℚ), (393 : ℚ) / 10000, (197 : ℚ) / 5000, 4, (1 : ℚ) / 459056133751⟩
def lmin_s09_577 : LagrangeMinCert := ⟨(190000000000 : ℚ), (391 : ℚ) / 10000, (49 : ℚ) / 1250, 4, (1 : ℚ) / 484550505968⟩
def lmin_s09_578 : LagrangeMinCert := ⟨(200000000000 : ℚ), (97 : ℚ) / 2500, (389 : ℚ) / 10000, 4, (1 : ℚ) / 510151939248⟩
def lmin_s09_579 : LagrangeMinCert := ⟨(210000000000 : ℚ), (193 : ℚ) / 5000, (387 : ℚ) / 10000, 4, (1 : ℚ) / 535675167952⟩
def lmin_s09_580 : LagrangeMinCert := ⟨(220000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 561228066600⟩
def lmin_s09_581 : LagrangeMinCert := ⟨(230000000000 : ℚ), (191 : ℚ) / 5000, (383 : ℚ) / 10000, 4, (1 : ℚ) / 586792572747⟩
def lmin_s09_582 : LagrangeMinCert := ⟨(240000000000 : ℚ), (379 : ℚ) / 10000, (19 : ℚ) / 500, 4, (1 : ℚ) / 612451694474⟩
def lmin_s09_583 : LagrangeMinCert := ⟨(270000000000 : ℚ), (187 : ℚ) / 5000, (3 : ℚ) / 80, 4, (1 : ℚ) / 689065192150⟩
def lmin_s09_584 : LagrangeMinCert := ⟨(280000000000 : ℚ), (93 : ℚ) / 2500, (373 : ℚ) / 10000, 4, (1 : ℚ) / 714673508787⟩
def lmin_s09_585 : LagrangeMinCert := ⟨(340000000000 : ℚ), (363 : ℚ) / 10000, (91 : ℚ) / 2500, 4, (1 : ℚ) / 868118061762⟩
def lmin_s09_586 : LagrangeMinCert := ⟨(380000000000 : ℚ), (179 : ℚ) / 5000, (359 : ℚ) / 10000, 4, (1 : ℚ) / 970412305028⟩
def lmin_s09_587 : LagrangeMinCert := ⟨(400000000000 : ℚ), (89 : ℚ) / 2500, (357 : ℚ) / 10000, 4, (1 : ℚ) / 1021508607817⟩
def lmin_s09_588 : LagrangeMinCert := ⟨(460000000000 : ℚ), (7 : ℚ) / 200, (351 : ℚ) / 10000, 4, (1 : ℚ) / 1174956922050⟩
def lmin_s09_589 : LagrangeMinCert := ⟨(500000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 1277319576968⟩
def lmin_s09_590 : LagrangeMinCert := ⟨(510000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 1302943280736⟩
def lmin_s09_591 : LagrangeMinCert := ⟨(530000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 1354273024051⟩
def lmin_s09_592 : LagrangeMinCert := ⟨(540000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 1379588571922⟩
def lmin_s09_593 : LagrangeMinCert := ⟨(550000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 1405193021651⟩
def lmin_s09_594 : LagrangeMinCert := ⟨(600000000000 : ℚ), (169 : ℚ) / 5000, (339 : ℚ) / 10000, 4, (1 : ℚ) / 1533191511686⟩
def lmin_s09_595 : LagrangeMinCert := ⟨(610000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 1558951233083⟩
def lmin_s09_596 : LagrangeMinCert := ⟨(620000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 1584239736135⟩
def lmin_s09_597 : LagrangeMinCert := ⟨(630000000000 : ℚ), (21 : ℚ) / 625, (337 : ℚ) / 10000, 4, (1 : ℚ) / 1609910461389⟩
def lmin_s09_598 : LagrangeMinCert := ⟨(650000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 1660983886190⟩
def lmin_s09_599 : LagrangeMinCert := ⟨(660000000000 : ℚ), (167 : ℚ) / 5000, (67 : ℚ) / 2000, 4, (1 : ℚ) / 1686678037327⟩
def lmin_s09_600 : LagrangeMinCert := ⟨(680000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1737749623154⟩
def lmin_s09_601 : LagrangeMinCert := ⟨(700000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 1788880691788⟩
def lmin_s09_602 : LagrangeMinCert := ⟨(740000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1891503985171⟩
def lmin_s09_603 : LagrangeMinCert := ⟨(800000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 2044862227092⟩
def lmin_s09_604 : LagrangeMinCert := ⟨(830000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 2121441675154⟩
def lmin_s09_605 : LagrangeMinCert := ⟨(840000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 2147203320201⟩
def lmin_s09_606 : LagrangeMinCert := ⟨(930000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2377379890097⟩
def lmin_s09_607 : LagrangeMinCert := ⟨(940000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2402841140942⟩
def lmin_s09_608 : LagrangeMinCert := ⟨(970000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2479980957088⟩
def lmin_s09_609 : LagrangeMinCert := ⟨(1100000000000 : ℚ), (313 : ℚ) / 10000, (157 : ℚ) / 5000, 4, (1 : ℚ) / 2812611921649⟩
def lmin_s09_610 : LagrangeMinCert := ⟨(1200000000000 : ℚ), (31 : ℚ) / 1000, (311 : ℚ) / 10000, 4, (1 : ℚ) / 3068046887602⟩
def lmin_s09_611 : LagrangeMinCert := ⟨(1300000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 3323797260735⟩
def lmin_s09_612 : LagrangeMinCert := ⟨(1400000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 3579702365804⟩
def lmin_s09_613 : LagrangeMinCert := ⟨(1500000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 3836049565714⟩
def lmin_s09_614 : LagrangeMinCert := ⟨(1700000000000 : ℚ), (297 : ℚ) / 10000, (149 : ℚ) / 5000, 4, (1 : ℚ) / 4346870503496⟩
def lmin_s09_615 : LagrangeMinCert := ⟨(1900000000000 : ℚ), (293 : ℚ) / 10000, (147 : ℚ) / 5000, 4, (1 : ℚ) / 4858388788192⟩
def lmin_s09_616 : LagrangeMinCert := ⟨(2100000000000 : ℚ), (289 : ℚ) / 10000, (29 : ℚ) / 1000, 4, (1 : ℚ) / 5369975834848⟩
def lmin_s09_617 : LagrangeMinCert := ⟨(2400000000000 : ℚ), (71 : ℚ) / 2500, (57 : ℚ) / 2000, 4, (1 : ℚ) / 6137451840847⟩
def lmin_s09_618 : LagrangeMinCert := ⟨(3000000000000 : ℚ), (69 : ℚ) / 2500, (277 : ℚ) / 10000, 4, (1 : ℚ) / 7672072554917⟩
def lmin_s09_619 : LagrangeMinCert := ⟨(3600000000000 : ℚ), (27 : ℚ) / 1000, (271 : ℚ) / 10000, 4, (1 : ℚ) / 9205070269275⟩
def lmin_s09_620 : LagrangeMinCert := ⟨(4300000000000 : ℚ), (33 : ℚ) / 1250, (53 : ℚ) / 2000, 4, (1 : ℚ) / 10994175196669⟩
def lmin_s09_621 : LagrangeMinCert := ⟨(9100000000000 : ℚ), (3 : ℚ) / 125, (241 : ℚ) / 10000, 4, (1 : ℚ) / 23255075598316⟩
def lmin_s09_622 : LagrangeMinCert := ⟨(11000000000000 : ℚ), (47 : ℚ) / 2000, (59 : ℚ) / 2500, 4, (1 : ℚ) / 28097565541267⟩
def lmout_s09_0 : LagrangeMoutCert := ⟨(0 : ℚ), (51 : ℚ) / 64, (103 : ℚ) / 128, 1, (57050252665013607584529809145856 : ℚ) / 12375453605252259389115787506103515625⟩
def lmout_s09_1 : LagrangeMoutCert := ⟨(1 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 2, (1 : ℚ) / 228814⟩
def lmout_s09_2 : LagrangeMoutCert := ⟨(2 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 2, (1 : ℚ) / 237732⟩
def lmout_s09_3 : LagrangeMoutCert := ⟨(5 : ℚ) / 2, (89 : ℚ) / 128, (45 : ℚ) / 64, 2, (1 : ℚ) / 241578⟩
def lmout_s09_4 : LagrangeMoutCert := ⟨(3 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 2, (1 : ℚ) / 244961⟩
def lmout_s09_5 : LagrangeMoutCert := ⟨(13 : ℚ) / 4, (87 : ℚ) / 128, (11 : ℚ) / 16, 2, (1 : ℚ) / 246627⟩
def lmout_s09_6 : LagrangeMoutCert := ⟨(4 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 2, (1 : ℚ) / 251290⟩
def lmout_s09_7 : LagrangeMoutCert := ⟨(5 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 2, (1 : ℚ) / 256761⟩
def lmout_s09_8 : LagrangeMoutCert := ⟨(19 : ℚ) / 2, (5 : ℚ) / 8, (81 : ℚ) / 128, 2, (1 : ℚ) / 276764⟩
def lmout_s09_9 : LagrangeMoutCert := ⟨(16 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 2, (1 : ℚ) / 298194⟩
def lmout_s09_10 : LagrangeMoutCert := ⟨(21 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 311664⟩
def lmout_s09_11 : LagrangeMoutCert := ⟨(24 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 318931⟩
def lmout_s09_12 : LagrangeMoutCert := ⟨(26 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 2, (1 : ℚ) / 323510⟩
def lmout_s09_13 : LagrangeMoutCert := ⟨(30 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 332097⟩
def lmout_s09_14 : LagrangeMoutCert := ⟨(33 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 2, (1 : ℚ) / 338098⟩
def lmout_s09_15 : LagrangeMoutCert := ⟨(38 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 347531⟩
def lmout_s09_16 : LagrangeMoutCert := ⟨(42 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 354690⟩
def lmout_s09_17 : LagrangeMoutCert := ⟨(43 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 356337⟩
def lmout_s09_18 : LagrangeMoutCert := ⟨(44 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 357992⟩
def lmout_s09_19 : LagrangeMoutCert := ⟨(47 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 363002⟩
def lmout_s09_20 : LagrangeMoutCert := ⟨(48 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 364689⟩
def lmout_s09_21 : LagrangeMoutCert := ⟨(49 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 366203⟩
def lmout_s09_22 : LagrangeMoutCert := ⟨(50 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 367724⟩
def lmout_s09_23 : LagrangeMoutCert := ⟨(53 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 2, (1 : ℚ) / 372323⟩
def lmout_s09_24 : LagrangeMoutCert := ⟨(57 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 378317⟩
def lmout_s09_25 : LagrangeMoutCert := ⟨(60 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 382539⟩
def lmout_s09_26 : LagrangeMoutCert := ⟨(61 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 383957⟩
def lmout_s09_27 : LagrangeMoutCert := ⟨(62 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 385380⟩
def lmout_s09_28 : LagrangeMoutCert := ⟨(65 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 389610⟩
def lmout_s09_29 : LagrangeMoutCert := ⟨(66 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 390897⟩
def lmout_s09_30 : LagrangeMoutCert := ⟨(68 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 393483⟩
def lmout_s09_31 : LagrangeMoutCert := ⟨(72 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 398706⟩
def lmout_s09_32 : LagrangeMoutCert := ⟨(74 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 401343⟩
def lmout_s09_33 : LagrangeMoutCert := ⟨(77 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 405032⟩
def lmout_s09_34 : LagrangeMoutCert := ⟨(80 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 408611⟩
def lmout_s09_35 : LagrangeMoutCert := ⟨(82 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 411015⟩
def lmout_s09_36 : LagrangeMoutCert := ⟨(88 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 418192⟩
def lmout_s09_37 : LagrangeMoutCert := ⟨(89 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 419282⟩
def lmout_s09_38 : LagrangeMoutCert := ⟨(95 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 425885⟩
def lmout_s09_39 : LagrangeMoutCert := ⟨(103 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 434644⟩
def lmout_s09_40 : LagrangeMoutCert := ⟨(108 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 439689⟩
def lmout_s09_41 : LagrangeMoutCert := ⟨(112 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 443767⟩
def lmout_s09_42 : LagrangeMoutCert := ⟨(115 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 446850⟩
def lmout_s09_43 : LagrangeMoutCert := ⟨(117 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 449055⟩
def lmout_s09_44 : LagrangeMoutCert := ⟨(126 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 457381⟩
def lmout_s09_45 : LagrangeMoutCert := ⟨(150 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 478950⟩
def lmout_s09_46 : LagrangeMoutCert := ⟨(160 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 487769⟩
def lmout_s09_47 : LagrangeMoutCert := ⟨(196 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 515702⟩
def lmout_s09_48 : LagrangeMoutCert := ⟨(200 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 518587⟩
def lmout_s09_49 : LagrangeMoutCert := ⟨(210 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 525871⟩
def lmout_s09_50 : LagrangeMoutCert := ⟨(240 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 546550⟩
def lmout_s09_51 : LagrangeMoutCert := ⟨(260 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 560035⟩
def lmout_s09_52 : LagrangeMoutCert := ⟨(270 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 566059⟩
def lmout_s09_53 : LagrangeMoutCert := ⟨(290 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 578302⟩
def lmout_s09_54 : LagrangeMoutCert := ⟨(330 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 601553⟩
def lmout_s09_55 : LagrangeMoutCert := ⟨(370 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 623672⟩
def lmout_s09_56 : LagrangeMoutCert := ⟨(380 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 628762⟩
def lmout_s09_57 : LagrangeMoutCert := ⟨(440 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 659122⟩
def lmout_s09_58 : LagrangeMoutCert := ⟨(460 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 668490⟩
def lmout_s09_59 : LagrangeMoutCert := ⟨(480 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 677992⟩
def lmout_s09_60 : LagrangeMoutCert := ⟨(490 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 683639⟩
def lmout_s09_61 : LagrangeMoutCert := ⟨(500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 687829⟩
def lmout_s09_62 : LagrangeMoutCert := ⟨(510 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 692045⟩
def lmout_s09_63 : LagrangeMoutCert := ⟨(530 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 700554⟩
def lmout_s09_64 : LagrangeMoutCert := ⟨(540 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 704847⟩
def lmout_s09_65 : LagrangeMoutCert := ⟨(550 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 709167⟩
def lmout_s09_66 : LagrangeMoutCert := ⟨(560 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 713513⟩
def lmout_s09_67 : LagrangeMoutCert := ⟨(580 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 723308⟩
def lmout_s09_68 : LagrangeMoutCert := ⟨(590 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 727134⟩
def lmout_s09_69 : LagrangeMoutCert := ⟨(620 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 738734⟩
def lmout_s09_70 : LagrangeMoutCert := ⟨(640 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 746570⟩
def lmout_s09_71 : LagrangeMoutCert := ⟨(670 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 758480⟩
def lmout_s09_72 : LagrangeMoutCert := ⟨(690 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 767655⟩
def lmout_s09_73 : LagrangeMoutCert := ⟨(740 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 785287⟩
def lmout_s09_74 : LagrangeMoutCert := ⟨(750 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 788862⟩
def lmout_s09_75 : LagrangeMoutCert := ⟨(760 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 792453⟩
def lmout_s09_76 : LagrangeMoutCert := ⟨(770 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 796060⟩
def lmout_s09_77 : LagrangeMoutCert := ⟨(780 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 799684⟩
def lmout_s09_78 : LagrangeMoutCert := ⟨(830 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 818937⟩
def lmout_s09_79 : LagrangeMoutCert := ⟨(860 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 828571⟩
def lmout_s09_80 : LagrangeMoutCert := ⟨(870 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 831807⟩
def lmout_s09_81 : LagrangeMoutCert := ⟨(890 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 838317⟩
def lmout_s09_82 : LagrangeMoutCert := ⟨(920 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 848178⟩
def lmout_s09_83 : LagrangeMoutCert := ⟨(930 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 851491⟩
def lmout_s09_84 : LagrangeMoutCert := ⟨(970 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 864872⟩
def lmout_s09_85 : LagrangeMoutCert := ⟨(980 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 869847⟩
def lmout_s09_86 : LagrangeMoutCert := ⟨(990 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 872753⟩
def lmout_s09_87 : LagrangeMoutCert := ⟨(1000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 875668⟩
def lmout_s09_88 : LagrangeMoutCert := ⟨(1100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 905365⟩
def lmout_s09_89 : LagrangeMoutCert := ⟨(1200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 936731⟩
def lmout_s09_90 : LagrangeMoutCert := ⟨(1300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 963755⟩
def lmout_s09_91 : LagrangeMoutCert := ⟨(1400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 991557⟩
def lmout_s09_92 : LagrangeMoutCert := ⟨(1500 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1018453⟩
def lmout_s09_93 : LagrangeMoutCert := ⟨(1600 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1043368⟩
def lmout_s09_94 : LagrangeMoutCert := ⟨(1700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1071375⟩
def lmout_s09_95 : LagrangeMoutCert := ⟨(1800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1093527⟩
def lmout_s09_96 : LagrangeMoutCert := ⟨(1900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1116137⟩
def lmout_s09_97 : LagrangeMoutCert := ⟨(2000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1139215⟩
def lmout_s09_98 : LagrangeMoutCert := ⟨(2100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1164037⟩
def lmout_s09_99 : LagrangeMoutCert := ⟨(2200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1184309⟩
def lmout_s09_100 : LagrangeMoutCert := ⟨(2300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1204933⟩
def lmout_s09_101 : LagrangeMoutCert := ⟨(2400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1225916⟩
def lmout_s09_102 : LagrangeMoutCert := ⟨(2500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1250459⟩
def lmout_s09_103 : LagrangeMoutCert := ⟨(2600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1268733⟩
def lmout_s09_104 : LagrangeMoutCert := ⟨(2700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1287273⟩
def lmout_s09_105 : LagrangeMoutCert := ⟨(2800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1306085⟩
def lmout_s09_106 : LagrangeMoutCert := ⟨(2900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1325171⟩
def lmout_s09_107 : LagrangeMoutCert := ⟨(3000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1344536⟩
def lmout_s09_108 : LagrangeMoutCert := ⟨(3100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1366179⟩
def lmout_s09_109 : LagrangeMoutCert := ⟨(3200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1382867⟩
def lmout_s09_110 : LagrangeMoutCert := ⟨(3300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1399759⟩
def lmout_s09_111 : LagrangeMoutCert := ⟨(3400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1416857⟩
def lmout_s09_112 : LagrangeMoutCert := ⟨(3500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1434164⟩
def lmout_s09_113 : LagrangeMoutCert := ⟨(3600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1451682⟩
def lmout_s09_114 : LagrangeMoutCert := ⟨(3800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1489490⟩
def lmout_s09_115 : LagrangeMoutCert := ⟨(3900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1504636⟩
def lmout_s09_116 : LagrangeMoutCert := ⟨(4000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1519936⟩
def lmout_s09_117 : LagrangeMoutCert := ⟨(4200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1551003⟩
def lmout_s09_118 : LagrangeMoutCert := ⟨(4300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1566774⟩
def lmout_s09_119 : LagrangeMoutCert := ⟨(4400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1582705⟩
def lmout_s09_120 : LagrangeMoutCert := ⟨(4600 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1619457⟩
def lmout_s09_121 : LagrangeMoutCert := ⟨(4800 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1646869⟩
def lmout_s09_122 : LagrangeMoutCert := ⟨(4900 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1660749⟩
def lmout_s09_123 : LagrangeMoutCert := ⟨(5000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1674745⟩
def lmout_s09_124 : LagrangeMoutCert := ⟨(5100 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1688859⟩
def lmout_s09_125 : LagrangeMoutCert := ⟨(5200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1703093⟩
def lmout_s09_126 : LagrangeMoutCert := ⟨(5300 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1717445⟩
def lmout_s09_127 : LagrangeMoutCert := ⟨(5400 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1731919⟩
def lmout_s09_128 : LagrangeMoutCert := ⟨(5500 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1746515⟩
def lmout_s09_129 : LagrangeMoutCert := ⟨(5700 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1780601⟩
def lmout_s09_130 : LagrangeMoutCert := ⟨(5800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1792982⟩
def lmout_s09_131 : LagrangeMoutCert := ⟨(5900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1805449⟩
def lmout_s09_132 : LagrangeMoutCert := ⟨(6100 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1830643⟩
def lmout_s09_133 : LagrangeMoutCert := ⟨(6200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1843371⟩
def lmout_s09_134 : LagrangeMoutCert := ⟨(6300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1856189⟩
def lmout_s09_135 : LagrangeMoutCert := ⟨(6400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1869095⟩
def lmout_s09_136 : LagrangeMoutCert := ⟨(6500 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1882090⟩
def lmout_s09_137 : LagrangeMoutCert := ⟨(6700 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1908353⟩
def lmout_s09_138 : LagrangeMoutCert := ⟨(6800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1921622⟩
def lmout_s09_139 : LagrangeMoutCert := ⟨(6900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1934983⟩
def lmout_s09_140 : LagrangeMoutCert := ⟨(7000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1955309⟩
def lmout_s09_141 : LagrangeMoutCert := ⟨(7100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1966472⟩
def lmout_s09_142 : LagrangeMoutCert := ⟨(7200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1977698⟩
def lmout_s09_143 : LagrangeMoutCert := ⟨(7300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1988988⟩
def lmout_s09_144 : LagrangeMoutCert := ⟨(7500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2011762⟩
def lmout_s09_145 : LagrangeMoutCert := ⟨(7600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2023246⟩
def lmout_s09_146 : LagrangeMoutCert := ⟨(7700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2034796⟩
def lmout_s09_147 : LagrangeMoutCert := ⟨(8000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2069843⟩
def lmout_s09_148 : LagrangeMoutCert := ⟨(8100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2081659⟩
def lmout_s09_149 : LagrangeMoutCert := ⟨(8200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2093542⟩
def lmout_s09_150 : LagrangeMoutCert := ⟨(8600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2152438⟩
def lmout_s09_151 : LagrangeMoutCert := ⟨(8700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2162475⟩
def lmout_s09_152 : LagrangeMoutCert := ⟨(8800 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2172559⟩
def lmout_s09_153 : LagrangeMoutCert := ⟨(8900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2182690⟩
def lmout_s09_154 : LagrangeMoutCert := ⟨(9000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2192868⟩
def lmout_s09_155 : LagrangeMoutCert := ⟨(9400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2234057⟩
def lmout_s09_156 : LagrangeMoutCert := ⟨(9600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2254940⟩
def lmout_s09_157 : LagrangeMoutCert := ⟨(9700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2265455⟩
def lmout_s09_158 : LagrangeMoutCert := ⟨(9800 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2276019⟩
def lmout_s09_159 : LagrangeMoutCert := ⟨(10000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2297294⟩
def lmout_s09_160 : LagrangeMoutCert := ⟨(11000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2414481⟩
def lmout_s09_161 : LagrangeMoutCert := ⟨(12000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2507525⟩
def lmout_s09_162 : LagrangeMoutCert := ⟨(13000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2604152⟩
def lmout_s09_163 : LagrangeMoutCert := ⟨(14000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2710788⟩
def lmout_s09_164 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2794892⟩
def lmout_s09_165 : LagrangeMoutCert := ⟨(16000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2881604⟩
def lmout_s09_166 : LagrangeMoutCert := ⟨(17000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2971003⟩
def lmout_s09_167 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3141861⟩
def lmout_s09_168 : LagrangeMoutCert := ⟨(20000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3219910⟩
def lmout_s09_169 : LagrangeMoutCert := ⟨(21000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3299896⟩
def lmout_s09_170 : LagrangeMoutCert := ⟨(22000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3400546⟩
def lmout_s09_171 : LagrangeMoutCert := ⟨(23000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3467785⟩
def lmout_s09_172 : LagrangeMoutCert := ⟨(24000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3536352⟩
def lmout_s09_173 : LagrangeMoutCert := ⟨(25000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3606274⟩
def lmout_s09_174 : LagrangeMoutCert := ⟨(26000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3677577⟩
def lmout_s09_175 : LagrangeMoutCert := ⟨(27000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3750289⟩
def lmout_s09_176 : LagrangeMoutCert := ⟨(28000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3849992⟩
def lmout_s09_177 : LagrangeMoutCert := ⟨(30000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3971338⟩
def lmout_s09_178 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4033436⟩
def lmout_s09_179 : LagrangeMoutCert := ⟨(32000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4096505⟩
def lmout_s09_180 : LagrangeMoutCert := ⟨(33000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4160559⟩
def lmout_s09_181 : LagrangeMoutCert := ⟨(35000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4291684⟩
def lmout_s09_182 : LagrangeMoutCert := ⟨(36000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4391688⟩
def lmout_s09_183 : LagrangeMoutCert := ⟨(37000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4445621⟩
def lmout_s09_184 : LagrangeMoutCert := ⟨(38000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4500217⟩
def lmout_s09_185 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4611425⟩
def lmout_s09_186 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4668055⟩
def lmout_s09_187 : LagrangeMoutCert := ⟨(43000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4783408⟩
def lmout_s09_188 : LagrangeMoutCert := ⟨(44000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4842147⟩
def lmout_s09_189 : LagrangeMoutCert := ⟨(45000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4901608⟩
def lmout_s09_190 : LagrangeMoutCert := ⟨(46000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4961797⟩
def lmout_s09_191 : LagrangeMoutCert := ⟨(47000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5060279⟩
def lmout_s09_192 : LagrangeMoutCert := ⟨(48000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5108722⟩
def lmout_s09_193 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5157629⟩
def lmout_s09_194 : LagrangeMoutCert := ⟨(50000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5207004⟩
def lmout_s09_195 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5256851⟩
def lmout_s09_196 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5307174⟩
def lmout_s09_197 : LagrangeMoutCert := ⟨(53000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5357979⟩
def lmout_s09_198 : LagrangeMoutCert := ⟨(54000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5409270⟩
def lmout_s09_199 : LagrangeMoutCert := ⟨(55000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5461051⟩
def lmout_s09_200 : LagrangeMoutCert := ⟨(56000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5513327⟩
def lmout_s09_201 : LagrangeMoutCert := ⟨(57000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5566103⟩
def lmout_s09_202 : LagrangeMoutCert := ⟨(58000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5619384⟩
def lmout_s09_203 : LagrangeMoutCert := ⟨(59000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5673174⟩
def lmout_s09_204 : LagrangeMoutCert := ⟨(60000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5727479⟩
def lmout_s09_205 : LagrangeMoutCert := ⟨(61000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5835520⟩
def lmout_s09_206 : LagrangeMoutCert := ⟨(62000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5878720⟩
def lmout_s09_207 : LagrangeMoutCert := ⟨(63000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5922240⟩
def lmout_s09_208 : LagrangeMoutCert := ⟨(64000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5966082⟩
def lmout_s09_209 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6054741⟩
def lmout_s09_210 : LagrangeMoutCert := ⟨(67000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6099563⟩
def lmout_s09_211 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6144716⟩
def lmout_s09_212 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6190204⟩
def lmout_s09_213 : LagrangeMoutCert := ⟨(72000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6328694⟩
def lmout_s09_214 : LagrangeMoutCert := ⟨(74000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6422736⟩
def lmout_s09_215 : LagrangeMoutCert := ⟨(76000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6518173⟩
def lmout_s09_216 : LagrangeMoutCert := ⟨(77000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6566422⟩
def lmout_s09_217 : LagrangeMoutCert := ⟨(79000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6663992⟩
def lmout_s09_218 : LagrangeMoutCert := ⟨(80000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6785816⟩
def lmout_s09_219 : LagrangeMoutCert := ⟨(81000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6824329⟩
def lmout_s09_220 : LagrangeMoutCert := ⟨(82000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6863061⟩
def lmout_s09_221 : LagrangeMoutCert := ⟨(84000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6941184⟩
def lmout_s09_222 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6980578⟩
def lmout_s09_223 : LagrangeMoutCert := ⟨(86000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7020195⟩
def lmout_s09_224 : LagrangeMoutCert := ⟨(88000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7100105⟩
def lmout_s09_225 : LagrangeMoutCert := ⟨(91000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7221678⟩
def lmout_s09_226 : LagrangeMoutCert := ⟨(92000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7262662⟩
def lmout_s09_227 : LagrangeMoutCert := ⟨(94000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7345329⟩
def lmout_s09_228 : LagrangeMoutCert := ⟨(95000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7387015⟩
def lmout_s09_229 : LagrangeMoutCert := ⟨(96000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7428937⟩
def lmout_s09_230 : LagrangeMoutCert := ⟨(97000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7471096⟩
def lmout_s09_231 : LagrangeMoutCert := ⟨(98000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7513494⟩
def lmout_s09_232 : LagrangeMoutCert := ⟨(99000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7556133⟩
def lmout_s09_233 : LagrangeMoutCert := ⟨(100000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7599013⟩
def lmout_s09_234 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 9200713⟩
def lmout_s09_235 : LagrangeMoutCert := ⟨(120000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 9666596⟩
def lmout_s09_236 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 10141252⟩
def lmout_s09_237 : LagrangeMoutCert := ⟨(140000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 10587263⟩
def lmout_s09_238 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 11041202⟩
def lmout_s09_239 : LagrangeMoutCert := ⟨(160000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 11461463⟩
def lmout_s09_240 : LagrangeMoutCert := ⟨(170000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 11912512⟩
def lmout_s09_241 : LagrangeMoutCert := ⟨(180000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 12304317⟩
def lmout_s09_242 : LagrangeMoutCert := ⟨(190000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 12709409⟩
def lmout_s09_243 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 13134156⟩
def lmout_s09_244 : LagrangeMoutCert := ⟨(210000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 13506516⟩
def lmout_s09_245 : LagrangeMoutCert := ⟨(220000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 13889877⟩
def lmout_s09_246 : LagrangeMoutCert := ⟨(230000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 14313240⟩
def lmout_s09_247 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 14662128⟩
def lmout_s09_248 : LagrangeMoutCert := ⟨(250000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 15019957⟩
def lmout_s09_249 : LagrangeMoutCert := ⟨(260000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 15386140⟩
def lmout_s09_250 : LagrangeMoutCert := ⟨(270000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 15793881⟩
def lmout_s09_251 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 16123979⟩
def lmout_s09_252 : LagrangeMoutCert := ⟨(290000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 16460965⟩
def lmout_s09_253 : LagrangeMoutCert := ⟨(300000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 16805563⟩
def lmout_s09_254 : LagrangeMoutCert := ⟨(310000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17232910⟩
def lmout_s09_255 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17540864⟩
def lmout_s09_256 : LagrangeMoutCert := ⟨(330000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17854314⟩
def lmout_s09_257 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18173900⟩
def lmout_s09_258 : LagrangeMoutCert := ⟨(350000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18498727⟩
def lmout_s09_259 : LagrangeMoutCert := ⟨(360000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18829358⟩
def lmout_s09_260 : LagrangeMoutCert := ⟨(370000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19232870⟩
def lmout_s09_261 : LagrangeMoutCert := ⟨(380000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19525846⟩
def lmout_s09_262 : LagrangeMoutCert := ⟨(390000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19823278⟩
def lmout_s09_263 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20125848⟩
def lmout_s09_264 : LagrangeMoutCert := ⟨(410000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20432484⟩
def lmout_s09_265 : LagrangeMoutCert := ⟨(420000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20743790⟩
def lmout_s09_266 : LagrangeMoutCert := ⟨(430000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 21059839⟩
def lmout_s09_267 : LagrangeMoutCert := ⟨(440000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 21448538⟩
def lmout_s09_268 : LagrangeMoutCert := ⟨(450000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 21726176⟩
def lmout_s09_269 : LagrangeMoutCert := ⟨(460000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 22007403⟩
def lmout_s09_270 : LagrangeMoutCert := ⟨(470000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22292942⟩
def lmout_s09_271 : LagrangeMoutCert := ⟨(480000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22581566⟩
def lmout_s09_272 : LagrangeMoutCert := ⟨(490000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22873926⟩
def lmout_s09_273 : LagrangeMoutCert := ⟨(500000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 23170070⟩
def lmout_s09_274 : LagrangeMoutCert := ⟨(510000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 23470048⟩
def lmout_s09_275 : LagrangeMoutCert := ⟨(520000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 23864481⟩
def lmout_s09_276 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24126113⟩
def lmout_s09_277 : LagrangeMoutCert := ⟨(540000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24390609⟩
def lmout_s09_278 : LagrangeMoutCert := ⟨(550000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24658001⟩
def lmout_s09_279 : LagrangeMoutCert := ⟨(560000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 24929115⟩
def lmout_s09_280 : LagrangeMoutCert := ⟨(570000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25202471⟩
def lmout_s09_281 : LagrangeMoutCert := ⟨(580000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25478824⟩
def lmout_s09_282 : LagrangeMoutCert := ⟨(590000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25758208⟩
def lmout_s09_283 : LagrangeMoutCert := ⟨(600000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 26040654⟩
def lmout_s09_284 : LagrangeMoutCert := ⟨(610000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26474192⟩
def lmout_s09_285 : LagrangeMoutCert := ⟨(620000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26719161⟩
def lmout_s09_286 : LagrangeMoutCert := ⟨(630000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26966395⟩
def lmout_s09_287 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 27215912⟩
def lmout_s09_288 : LagrangeMoutCert := ⟨(650000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 27467736⟩
def lmout_s09_289 : LagrangeMoutCert := ⟨(670000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 27979321⟩
def lmout_s09_290 : LagrangeMoutCert := ⟨(680000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28238265⟩
def lmout_s09_291 : LagrangeMoutCert := ⟨(700000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28763364⟩
def lmout_s09_292 : LagrangeMoutCert := ⟨(710000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 29029563⟩
def lmout_s09_293 : LagrangeMoutCert := ⟨(720000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 29298226⟩
def lmout_s09_294 : LagrangeMoutCert := ⟨(730000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 29740371⟩
def lmout_s09_295 : LagrangeMoutCert := ⟨(740000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 29971787⟩
def lmout_s09_296 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 30205002⟩
def lmout_s09_297 : LagrangeMoutCert := ⟨(760000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 30440029⟩
def lmout_s09_298 : LagrangeMoutCert := ⟨(780000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 30916517⟩
def lmout_s09_299 : LagrangeMoutCert := ⟨(790000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31157131⟩
def lmout_s09_300 : LagrangeMoutCert := ⟨(800000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31399617⟩
def lmout_s09_301 : LagrangeMoutCert := ⟨(810000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31643990⟩
def lmout_s09_302 : LagrangeMoutCert := ⟨(820000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31890265⟩
def lmout_s09_303 : LagrangeMoutCert := ⟨(850000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 32640648⟩
def lmout_s09_304 : LagrangeMoutCert := ⟨(880000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 33594574⟩
def lmout_s09_305 : LagrangeMoutCert := ⟨(890000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 33813556⟩
def lmout_s09_306 : LagrangeMoutCert := ⟨(920000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 34479091⟩
def lmout_s09_307 : LagrangeMoutCert := ⟨(940000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 34931147⟩
def lmout_s09_308 : LagrangeMoutCert := ⟨(950000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 35158885⟩
def lmout_s09_309 : LagrangeMoutCert := ⟨(970000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 35618826⟩
def lmout_s09_310 : LagrangeMoutCert := ⟨(980000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 35851047⟩
def lmout_s09_311 : LagrangeMoutCert := ⟨(1000000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 36320041⟩
def lmout_s09_312 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 38818998⟩
def lmout_s09_313 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 40984208⟩
def lmout_s09_314 : LagrangeMoutCert := ⟨(1300000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 2, (1 : ℚ) / 43465843⟩
def lmout_s09_315 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 45471816⟩
def lmout_s09_316 : LagrangeMoutCert := ⟨(1500000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 47569102⟩
def lmout_s09_317 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 49923464⟩
def lmout_s09_318 : LagrangeMoutCert := ⟨(1700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 51822780⟩
def lmout_s09_319 : LagrangeMoutCert := ⟨(1800000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 53792803⟩
def lmout_s09_320 : LagrangeMoutCert := ⟨(1900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 2, (1 : ℚ) / 56226640⟩
def lmout_s09_321 : LagrangeMoutCert := ⟨(2000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 57982547⟩
def lmout_s09_322 : LagrangeMoutCert := ⟨(2100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 59791741⟩
def lmout_s09_323 : LagrangeMoutCert := ⟨(2200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 61657379⟩
def lmout_s09_324 : LagrangeMoutCert := ⟨(2300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 63581218⟩
def lmout_s09_325 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 65792732⟩
def lmout_s09_326 : LagrangeMoutCert := ⟨(2500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 67470233⟩
def lmout_s09_327 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 69190500⟩
def lmout_s09_328 : LagrangeMoutCert := ⟨(2700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 70954620⟩
def lmout_s09_329 : LagrangeMoutCert := ⟨(2800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 72763712⟩
def lmout_s09_330 : LagrangeMoutCert := ⟨(2900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 2, (1 : ℚ) / 75099048⟩
def lmout_s09_331 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 76658367⟩
def lmout_s09_332 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 78247851⟩
def lmout_s09_333 : LagrangeMoutCert := ⟨(3200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 79870287⟩
def lmout_s09_334 : LagrangeMoutCert := ⟨(3300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 81526359⟩
def lmout_s09_335 : LagrangeMoutCert := ⟨(3400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 83216762⟩
def lmout_s09_336 : LagrangeMoutCert := ⟨(3500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 84942209⟩
def lmout_s09_337 : LagrangeMoutCert := ⟨(3600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 87272376⟩
def lmout_s09_338 : LagrangeMoutCert := ⟨(3700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 88738995⟩
def lmout_s09_339 : LagrangeMoutCert := ⟨(3800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 90227634⟩
def lmout_s09_340 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 93280237⟩
def lmout_s09_341 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 94845046⟩
def lmout_s09_342 : LagrangeMoutCert := ⟨(4200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 96436100⟩
def lmout_s09_343 : LagrangeMoutCert := ⟨(4400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 100671878⟩
def lmout_s09_344 : LagrangeMoutCert := ⟨(4500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 102033494⟩
def lmout_s09_345 : LagrangeMoutCert := ⟨(4600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 103410724⟩
def lmout_s09_346 : LagrangeMoutCert := ⟨(4700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 104806541⟩
def lmout_s09_347 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 106221196⟩
def lmout_s09_348 : LagrangeMoutCert := ⟨(4900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 107654942⟩
def lmout_s09_349 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 109108039⟩
def lmout_s09_350 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 110580745⟩
def lmout_s09_351 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 112073327⟩
def lmout_s09_352 : LagrangeMoutCert := ⟨(5300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 113586051⟩
def lmout_s09_353 : LagrangeMoutCert := ⟨(5400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 115119189⟩
def lmout_s09_354 : LagrangeMoutCert := ⟨(5500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 117921721⟩
def lmout_s09_355 : LagrangeMoutCert := ⟨(5600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 119198153⟩
def lmout_s09_356 : LagrangeMoutCert := ⟨(5700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 120485118⟩
def lmout_s09_357 : LagrangeMoutCert := ⟨(5800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 121785977⟩
def lmout_s09_358 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 125773422⟩
def lmout_s09_359 : LagrangeMoutCert := ⟨(6200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 127131370⟩
def lmout_s09_360 : LagrangeMoutCert := ⟨(6300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 128503977⟩
def lmout_s09_361 : LagrangeMoutCert := ⟨(6500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 131293802⟩
def lmout_s09_362 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 132711342⟩
def lmout_s09_363 : LagrangeMoutCert := ⟨(6700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 134144184⟩
def lmout_s09_364 : LagrangeMoutCert := ⟨(6800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 135592493⟩
def lmout_s09_365 : LagrangeMoutCert := ⟨(7000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 139906681⟩
def lmout_s09_366 : LagrangeMoutCert := ⟨(7100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 141111480⟩
def lmout_s09_367 : LagrangeMoutCert := ⟨(7200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 142322537⟩
def lmout_s09_368 : LagrangeMoutCert := ⟨(7300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 143543986⟩
def lmout_s09_369 : LagrangeMoutCert := ⟨(7400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 144775916⟩
def lmout_s09_370 : LagrangeMoutCert := ⟨(7500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 146018418⟩
def lmout_s09_371 : LagrangeMoutCert := ⟨(7700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 148535498⟩
def lmout_s09_372 : LagrangeMoutCert := ⟨(7800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 149810261⟩
def lmout_s09_373 : LagrangeMoutCert := ⟨(8000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 152392695⟩
def lmout_s09_374 : LagrangeMoutCert := ⟨(8100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 153700556⟩
def lmout_s09_375 : LagrangeMoutCert := ⟨(8200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 155019638⟩
def lmout_s09_376 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 156350040⟩
def lmout_s09_377 : LagrangeMoutCert := ⟨(8400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 157691856⟩
def lmout_s09_378 : LagrangeMoutCert := ⟨(8500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 159045186⟩
def lmout_s09_379 : LagrangeMoutCert := ⟨(8800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 165142434⟩
def lmout_s09_380 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 167392823⟩
def lmout_s09_381 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 169669118⟩
def lmout_s09_382 : LagrangeMoutCert := ⟨(9300000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 170818845⟩
def lmout_s09_383 : LagrangeMoutCert := ⟨(9400000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 171976362⟩
def lmout_s09_384 : LagrangeMoutCert := ⟨(9800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 176685389⟩
def lmout_s09_385 : LagrangeMoutCert := ⟨(10000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 179088030⟩
def lmout_s09_386 : LagrangeMoutCert := ⟨(11000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 191600201⟩
def lmout_s09_387 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 205354042⟩
def lmout_s09_388 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 216527167⟩
def lmout_s09_389 : LagrangeMoutCert := ⟨(14000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 228308100⟩
def lmout_s09_390 : LagrangeMoutCert := ⟨(15000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 242532661⟩
def lmout_s09_391 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 252743890⟩
def lmout_s09_392 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 263384970⟩
def lmout_s09_393 : LagrangeMoutCert := ⟨(18000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 274473979⟩
def lmout_s09_394 : LagrangeMoutCert := ⟨(19000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 289620690⟩
def lmout_s09_395 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 298989323⟩
def lmout_s09_396 : LagrangeMoutCert := ⟨(21000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 308660969⟩
def lmout_s09_397 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 318645420⟩
def lmout_s09_398 : LagrangeMoutCert := ⟨(23000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 328952785⟩
def lmout_s09_399 : LagrangeMoutCert := ⟨(24000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 339593496⟩
def lmout_s09_400 : LagrangeMoutCert := ⟨(25000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 354931964⟩
def lmout_s09_401 : LagrangeMoutCert := ⟨(26000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 363683728⟩
def lmout_s09_402 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 372651259⟩
def lmout_s09_403 : LagrangeMoutCert := ⟨(28000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 381839872⟩
def lmout_s09_404 : LagrangeMoutCert := ⟨(31000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 410787341⟩
def lmout_s09_405 : LagrangeMoutCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 420916098⟩
def lmout_s09_406 : LagrangeMoutCert := ⟨(33000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 437082966⟩
def lmout_s09_407 : LagrangeMoutCert := ⟨(34000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 445226935⟩
def lmout_s09_408 : LagrangeMoutCert := ⟨(35000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 453522627⟩
def lmout_s09_409 : LagrangeMoutCert := ⟨(37000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 470580527⟩
def lmout_s09_410 : LagrangeMoutCert := ⟨(38000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 479348543⟩
def lmout_s09_411 : LagrangeMoutCert := ⟨(39000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 488279898⟩
def lmout_s09_412 : LagrangeMoutCert := ⟨(40000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 497377631⟩
def lmout_s09_413 : LagrangeMoutCert := ⟨(41000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 506644840⟩
def lmout_s09_414 : LagrangeMoutCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 516084677⟩
def lmout_s09_415 : LagrangeMoutCert := ⟨(43000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 2, (1 : ℚ) / 535738965⟩
def lmout_s09_416 : LagrangeMoutCert := ⟨(44000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 543225712⟩
def lmout_s09_417 : LagrangeMoutCert := ⟨(45000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 550801475⟩
def lmout_s09_418 : LagrangeMoutCert := ⟨(47000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 566271382⟩
def lmout_s09_419 : LagrangeMoutCert := ⟨(48000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 574168492⟩
def lmout_s09_420 : LagrangeMoutCert := ⟨(49000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 582175715⟩
def lmout_s09_421 : LagrangeMoutCert := ⟨(50000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 590294587⟩
def lmout_s09_422 : LagrangeMoutCert := ⟨(53000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 615336754⟩
def lmout_s09_423 : LagrangeMoutCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 632618871⟩
def lmout_s09_424 : LagrangeMoutCert := ⟨(58000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 672756619⟩
def lmout_s09_425 : LagrangeMoutCert := ⟨(60000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 686746530⟩
def lmout_s09_426 : LagrangeMoutCert := ⟨(61000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 693840328⟩
def lmout_s09_427 : LagrangeMoutCert := ⟨(62000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 701007391⟩
def lmout_s09_428 : LagrangeMoutCert := ⟨(63000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 708248477⟩
def lmout_s09_429 : LagrangeMoutCert := ⟨(64000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 715564350⟩
def lmout_s09_430 : LagrangeMoutCert := ⟨(65000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 722955780⟩
def lmout_s09_431 : LagrangeMoutCert := ⟨(66000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 730423548⟩
def lmout_s09_432 : LagrangeMoutCert := ⟨(67000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 737968441⟩
def lmout_s09_433 : LagrangeMoutCert := ⟨(70000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 761073874⟩
def lmout_s09_434 : LagrangeMoutCert := ⟨(73000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 784902582⟩
def lmout_s09_435 : LagrangeMoutCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 801201347⟩
def lmout_s09_436 : LagrangeMoutCert := ⟨(77000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 817838481⟩
def lmout_s09_437 : LagrangeMoutCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 826286124⟩
def lmout_s09_438 : LagrangeMoutCert := ⟨(81000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 865877182⟩
def lmout_s09_439 : LagrangeMoutCert := ⟨(83000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 879026047⟩
def lmout_s09_440 : LagrangeMoutCert := ⟨(84000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 885675159⟩
def lmout_s09_441 : LagrangeMoutCert := ⟨(87000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 905925748⟩
def lmout_s09_442 : LagrangeMoutCert := ⟨(88000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 912778305⟩
def lmout_s09_443 : LagrangeMoutCert := ⟨(89000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 919682687⟩
def lmout_s09_444 : LagrangeMoutCert := ⟨(94000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 954995796⟩
def lmout_s09_445 : LagrangeMoutCert := ⟨(98000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 984219890⟩
def lmout_s09_446 : LagrangeMoutCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 999165537⟩
def lmout_s09_447 : LagrangeMoutCert := ⟨(110000000 : ℚ), (973 : ℚ) / 10000, (487 : ℚ) / 5000, 4, (1 : ℚ) / 1462050364⟩
def lmout_s09_448 : LagrangeMoutCert := ⟨(120000000 : ℚ), (963 : ℚ) / 10000, (241 : ℚ) / 2500, 4, (1 : ℚ) / 1568703992⟩
def lmout_s09_449 : LagrangeMoutCert := ⟨(130000000 : ℚ), (953 : ℚ) / 10000, (477 : ℚ) / 5000, 4, (1 : ℚ) / 1673940595⟩
def lmout_s09_450 : LagrangeMoutCert := ⟨(140000000 : ℚ), (189 : ℚ) / 2000, (473 : ℚ) / 5000, 4, (1 : ℚ) / 1777830732⟩
def lmout_s09_451 : LagrangeMoutCert := ⟨(150000000 : ℚ), (937 : ℚ) / 10000, (469 : ℚ) / 5000, 4, (1 : ℚ) / 1880553876⟩
def lmout_s09_452 : LagrangeMoutCert := ⟨(160000000 : ℚ), (929 : ℚ) / 10000, (93 : ℚ) / 1000, 4, (1 : ℚ) / 1982209848⟩
def lmout_s09_453 : LagrangeMoutCert := ⟨(170000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 2082851081⟩
def lmout_s09_454 : LagrangeMoutCert := ⟨(180000000 : ℚ), (229 : ℚ) / 2500, (917 : ℚ) / 10000, 4, (1 : ℚ) / 2182529553⟩
def lmout_s09_455 : LagrangeMoutCert := ⟨(190000000 : ℚ), (91 : ℚ) / 1000, (911 : ℚ) / 10000, 4, (1 : ℚ) / 2281369530⟩
def lmout_s09_456 : LagrangeMoutCert := ⟨(200000000 : ℚ), (113 : ℚ) / 1250, (181 : ℚ) / 2000, 4, (1 : ℚ) / 2379415667⟩
def lmout_s09_457 : LagrangeMoutCert := ⟨(210000000 : ℚ), (899 : ℚ) / 10000, (9 : ℚ) / 100, 4, (1 : ℚ) / 2476684757⟩
def lmout_s09_458 : LagrangeMoutCert := ⟨(230000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 2669156175⟩
def lmout_s09_459 : LagrangeMoutCert := ⟨(240000000 : ℚ), (221 : ℚ) / 2500, (177 : ℚ) / 2000, 4, (1 : ℚ) / 2764431966⟩
def lmout_s09_460 : LagrangeMoutCert := ⟨(250000000 : ℚ), (11 : ℚ) / 125, (881 : ℚ) / 10000, 4, (1 : ℚ) / 2859094004⟩
def lmout_s09_461 : LagrangeMoutCert := ⟨(260000000 : ℚ), (7 : ℚ) / 80, (219 : ℚ) / 2500, 4, (1 : ℚ) / 2953228827⟩
def lmout_s09_462 : LagrangeMoutCert := ⟨(270000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 3046778804⟩
def lmout_s09_463 : LagrangeMoutCert := ⟨(280000000 : ℚ), (867 : ℚ) / 10000, (217 : ℚ) / 2500, 4, (1 : ℚ) / 3139832847⟩
def lmout_s09_464 : LagrangeMoutCert := ⟨(290000000 : ℚ), (54 : ℚ) / 625, (173 : ℚ) / 2000, 4, (1 : ℚ) / 3232332574⟩
def lmout_s09_465 : LagrangeMoutCert := ⟨(300000000 : ℚ), (43 : ℚ) / 500, (861 : ℚ) / 10000, 4, (1 : ℚ) / 3324415374⟩
def lmout_s09_466 : LagrangeMoutCert := ⟨(310000000 : ℚ), (107 : ℚ) / 1250, (857 : ℚ) / 10000, 4, (1 : ℚ) / 3416110036⟩
def lmout_s09_467 : LagrangeMoutCert := ⟨(320000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 3507240491⟩
def lmout_s09_468 : LagrangeMoutCert := ⟨(330000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 3597987445⟩
def lmout_s09_469 : LagrangeMoutCert := ⟨(350000000 : ℚ), (211 : ℚ) / 2500, (169 : ℚ) / 2000, 4, (1 : ℚ) / 3778327720⟩
def lmout_s09_470 : LagrangeMoutCert := ⟨(360000000 : ℚ), (841 : ℚ) / 10000, (421 : ℚ) / 5000, 4, (1 : ℚ) / 3867937864⟩
def lmout_s09_471 : LagrangeMoutCert := ⟨(370000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 3957197630⟩
def lmout_s09_472 : LagrangeMoutCert := ⟨(380000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 4046132621⟩
def lmout_s09_473 : LagrangeMoutCert := ⟨(390000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 4134644557⟩
def lmout_s09_474 : LagrangeMoutCert := ⟨(400000000 : ℚ), (83 : ℚ) / 1000, (831 : ℚ) / 10000, 4, (1 : ℚ) / 4222896673⟩
def lmout_s09_475 : LagrangeMoutCert := ⟨(430000000 : ℚ), (823 : ℚ) / 10000, (103 : ℚ) / 1250, 4, (1 : ℚ) / 4485739755⟩
def lmout_s09_476 : LagrangeMoutCert := ⟨(460000000 : ℚ), (51 : ℚ) / 625, (817 : ℚ) / 10000, 4, (1 : ℚ) / 4746004797⟩
def lmout_s09_477 : LagrangeMoutCert := ⟨(470000000 : ℚ), (407 : ℚ) / 5000, (163 : ℚ) / 2000, 4, (1 : ℚ) / 4832217672⟩
def lmout_s09_478 : LagrangeMoutCert := ⟨(480000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 4918316177⟩
def lmout_s09_479 : LagrangeMoutCert := ⟨(490000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 5004004833⟩
def lmout_s09_480 : LagrangeMoutCert := ⟨(510000000 : ℚ), (161 : ℚ) / 2000, (403 : ℚ) / 5000, 4, (1 : ℚ) / 5174699404⟩
def lmout_s09_481 : LagrangeMoutCert := ⟨(520000000 : ℚ), (201 : ℚ) / 2500, (161 : ℚ) / 2000, 4, (1 : ℚ) / 5259560927⟩
def lmout_s09_482 : LagrangeMoutCert := ⟨(550000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 5513210348⟩
def lmout_s09_483 : LagrangeMoutCert := ⟨(570000000 : ℚ), (397 : ℚ) / 5000, (159 : ℚ) / 2000, 4, (1 : ℚ) / 5681363321⟩
def lmout_s09_484 : LagrangeMoutCert := ⟨(600000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 5931887805⟩
def lmout_s09_485 : LagrangeMoutCert := ⟨(630000000 : ℚ), (157 : ℚ) / 2000, (393 : ℚ) / 5000, 4, (1 : ℚ) / 6180542709⟩
def lmout_s09_486 : LagrangeMoutCert := ⟨(650000000 : ℚ), (391 : ℚ) / 5000, (783 : ℚ) / 10000, 4, (1 : ℚ) / 6345517651⟩
def lmout_s09_487 : LagrangeMoutCert := ⟨(660000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 6427830503⟩
def lmout_s09_488 : LagrangeMoutCert := ⟨(670000000 : ℚ), (779 : ℚ) / 10000, (39 : ℚ) / 500, 4, (1 : ℚ) / 6509808107⟩
def lmout_s09_489 : LagrangeMoutCert := ⟨(700000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 6755006781⟩
def lmout_s09_490 : LagrangeMoutCert := ⟨(710000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 6836508350⟩
def lmout_s09_491 : LagrangeMoutCert := ⟨(730000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 6998794616⟩
def lmout_s09_492 : LagrangeMoutCert := ⟨(740000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 7079866629⟩
def lmout_s09_493 : LagrangeMoutCert := ⟨(770000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 7322000270⟩
def lmout_s09_494 : LagrangeMoutCert := ⟨(780000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 7402286658⟩
def lmout_s09_495 : LagrangeMoutCert := ⟨(790000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 7482471344⟩
def lmout_s09_496 : LagrangeMoutCert := ⟨(800000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 7562550611⟩
def lmout_s09_497 : LagrangeMoutCert := ⟨(830000000 : ℚ), (379 : ℚ) / 5000, (759 : ℚ) / 10000, 4, (1 : ℚ) / 7802316497⟩
def lmout_s09_498 : LagrangeMoutCert := ⟨(840000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 7881856381⟩
def lmout_s09_499 : LagrangeMoutCert := ⟨(860000000 : ℚ), (151 : ℚ) / 2000, (189 : ℚ) / 2500, 4, (1 : ℚ) / 8040606418⟩
def lmout_s09_500 : LagrangeMoutCert := ⟨(880000000 : ℚ), (753 : ℚ) / 10000, (377 : ℚ) / 5000, 4, (1 : ℚ) / 8198910152⟩
def lmout_s09_501 : LagrangeMoutCert := ⟨(890000000 : ℚ), (47 : ℚ) / 625, (753 : ℚ) / 10000, 4, (1 : ℚ) / 8277893499⟩
def lmout_s09_502 : LagrangeMoutCert := ⟨(950000000 : ℚ), (373 : ℚ) / 5000, (747 : ℚ) / 10000, 4, (1 : ℚ) / 8749465488⟩
def lmout_s09_503 : LagrangeMoutCert := ⟨(960000000 : ℚ), (149 : ℚ) / 2000, (373 : ℚ) / 5000, 4, (1 : ℚ) / 8827685301⟩
def lmout_s09_504 : LagrangeMoutCert := ⟨(980000000 : ℚ), (743 : ℚ) / 10000, (93 : ℚ) / 1250, 4, (1 : ℚ) / 8983822456⟩
def lmout_s09_505 : LagrangeMoutCert := ⟨(1000000000 : ℚ), (741 : ℚ) / 10000, (371 : ℚ) / 5000, 4, (1 : ℚ) / 9139576467⟩
def lmout_s09_506 : LagrangeMoutCert := ⟨(1100000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 9912437768⟩
def lmout_s09_507 : LagrangeMoutCert := ⟨(1200000000 : ℚ), (29 : ℚ) / 400, (363 : ℚ) / 5000, 4, (1 : ℚ) / 10675794999⟩
def lmout_s09_508 : LagrangeMoutCert := ⟨(1300000000 : ℚ), (717 : ℚ) / 10000, (359 : ℚ) / 5000, 4, (1 : ℚ) / 11431871902⟩
def lmout_s09_509 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (711 : ℚ) / 10000, (89 : ℚ) / 1250, 4, (1 : ℚ) / 12179882426⟩
def lmout_s09_510 : LagrangeMoutCert := ⟨(1500000000 : ℚ), (141 : ℚ) / 2000, (353 : ℚ) / 5000, 4, (1 : ℚ) / 12921613514⟩
def lmout_s09_511 : LagrangeMoutCert := ⟨(1600000000 : ℚ), (699 : ℚ) / 10000, (7 : ℚ) / 100, 4, (1 : ℚ) / 13657534741⟩
def lmout_s09_512 : LagrangeMoutCert := ⟨(1700000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 14387385125⟩
def lmout_s09_513 : LagrangeMoutCert := ⟨(1800000000 : ℚ), (689 : ℚ) / 10000, (69 : ℚ) / 1000, 4, (1 : ℚ) / 15112288015⟩
def lmout_s09_514 : LagrangeMoutCert := ⟨(1900000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 15831992973⟩
def lmout_s09_515 : LagrangeMoutCert := ⟨(2000000000 : ℚ), (17 : ℚ) / 250, (681 : ℚ) / 10000, 4, (1 : ℚ) / 16547729184⟩
def lmout_s09_516 : LagrangeMoutCert := ⟨(2200000000 : ℚ), (42 : ℚ) / 625, (673 : ℚ) / 10000, 4, (1 : ℚ) / 17966015994⟩
def lmout_s09_517 : LagrangeMoutCert := ⟨(2300000000 : ℚ), (669 : ℚ) / 10000, (67 : ℚ) / 1000, 4, (1 : ℚ) / 18668901432⟩
def lmout_s09_518 : LagrangeMoutCert := ⟨(2400000000 : ℚ), (133 : ℚ) / 2000, (333 : ℚ) / 5000, 4, (1 : ℚ) / 19368809954⟩
def lmout_s09_519 : LagrangeMoutCert := ⟨(2500000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 20064897063⟩
def lmout_s09_520 : LagrangeMoutCert := ⟨(2600000000 : ℚ), (329 : ℚ) / 5000, (659 : ℚ) / 10000, 4, (1 : ℚ) / 20758914973⟩
def lmout_s09_521 : LagrangeMoutCert := ⟨(2700000000 : ℚ), (131 : ℚ) / 2000, (41 : ℚ) / 625, 4, (1 : ℚ) / 21448752888⟩
def lmout_s09_522 : LagrangeMoutCert := ⟨(2900000000 : ℚ), (13 : ℚ) / 200, (651 : ℚ) / 10000, 4, (1 : ℚ) / 22819074759⟩
def lmout_s09_523 : LagrangeMoutCert := ⟨(3100000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 24180157544⟩
def lmout_s09_524 : LagrangeMoutCert := ⟨(3500000000 : ℚ), (127 : ℚ) / 2000, (159 : ℚ) / 2500, 4, (1 : ℚ) / 26870960121⟩
def lmout_s09_525 : LagrangeMoutCert := ⟨(4300000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 32154942448⟩
def lmout_s09_526 : LagrangeMoutCert := ⟨(4500000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 33459054140⟩
def lmout_s09_527 : LagrangeMoutCert := ⟨(4600000000 : ℚ), (307 : ℚ) / 5000, (123 : ℚ) / 2000, 4, (1 : ℚ) / 34107400972⟩
def lmout_s09_528 : LagrangeMoutCert := ⟨(4900000000 : ℚ), (609 : ℚ) / 10000, (61 : ℚ) / 1000, 4, (1 : ℚ) / 36046055040⟩
def lmout_s09_529 : LagrangeMoutCert := ⟨(5400000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 39251207791⟩
def lmout_s09_530 : LagrangeMoutCert := ⟨(6400000000 : ℚ), (589 : ℚ) / 10000, (59 : ℚ) / 1000, 4, (1 : ℚ) / 45563596460⟩
def lmout_s09_531 : LagrangeMoutCert := ⟨(6900000000 : ℚ), (583 : ℚ) / 10000, (73 : ℚ) / 1250, 4, (1 : ℚ) / 48683327869⟩
def lmout_s09_532 : LagrangeMoutCert := ⟨(7200000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 50541899422⟩
def lmout_s09_533 : LagrangeMoutCert := ⟨(7600000000 : ℚ), (577 : ℚ) / 10000, (289 : ℚ) / 5000, 4, (1 : ℚ) / 53005506845⟩
def lmout_s09_534 : LagrangeMoutCert := ⟨(7700000000 : ℚ), (36 : ℚ) / 625, (577 : ℚ) / 10000, 4, (1 : ℚ) / 53619887921⟩
def lmout_s09_535 : LagrangeMoutCert := ⟨(8300000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 57291623667⟩
def lmout_s09_536 : LagrangeMoutCert := ⟨(8700000000 : ℚ), (567 : ℚ) / 10000, (71 : ℚ) / 1250, 4, (1 : ℚ) / 59721460520⟩
def lmout_s09_537 : LagrangeMoutCert := ⟨(8800000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 60328381326⟩
def lmout_s09_538 : LagrangeMoutCert := ⟨(9400000000 : ℚ), (281 : ℚ) / 5000, (563 : ℚ) / 10000, 4, (1 : ℚ) / 63948910448⟩
def lmout_s09_539 : LagrangeMoutCert := ⟨(9500000000 : ℚ), (561 : ℚ) / 10000, (281 : ℚ) / 5000, 4, (1 : ℚ) / 64550365866⟩
def lmout_s09_540 : LagrangeMoutCert := ⟨(10000000000 : ℚ), (557 : ℚ) / 10000, (279 : ℚ) / 5000, 4, (1 : ℚ) / 67549839686⟩
def lmout_s09_541 : LagrangeMoutCert := ⟨(11000000000 : ℚ), (551 : ℚ) / 10000, (69 : ℚ) / 1250, 4, (1 : ℚ) / 73498261955⟩
def lmout_s09_542 : LagrangeMoutCert := ⟨(12000000000 : ℚ), (109 : ℚ) / 2000, (273 : ℚ) / 5000, 4, (1 : ℚ) / 79395752050⟩
def lmout_s09_543 : LagrangeMoutCert := ⟨(13000000000 : ℚ), (539 : ℚ) / 10000, (27 : ℚ) / 500, 4, (1 : ℚ) / 85249795095⟩
def lmout_s09_544 : LagrangeMoutCert := ⟨(14000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 91056918008⟩
def lmout_s09_545 : LagrangeMoutCert := ⟨(16000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 102546067268⟩
def lmout_s09_546 : LagrangeMoutCert := ⟨(18000000000 : ℚ), (259 : ℚ) / 5000, (519 : ℚ) / 10000, 4, (1 : ℚ) / 113907557285⟩
def lmout_s09_547 : LagrangeMoutCert := ⟨(19000000000 : ℚ), (103 : ℚ) / 2000, (129 : ℚ) / 2500, 4, (1 : ℚ) / 119540112192⟩
def lmout_s09_548 : LagrangeMoutCert := ⟨(20000000000 : ℚ), (511 : ℚ) / 10000, (32 : ℚ) / 625, 4, (1 : ℚ) / 125153480996⟩
def lmout_s09_549 : LagrangeMoutCert := ⟨(21000000000 : ℚ), (127 : ℚ) / 2500, (509 : ℚ) / 10000, 4, (1 : ℚ) / 130733406026⟩
def lmout_s09_550 : LagrangeMoutCert := ⟨(28000000000 : ℚ), (49 : ℚ) / 1000, (491 : ℚ) / 10000, 4, (1 : ℚ) / 169191283945⟩
def lmout_s09_551 : LagrangeMoutCert := ⟨(31000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 185390101559⟩
def lmout_s09_552 : LagrangeMoutCert := ⟨(32000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 190762640157⟩
def lmout_s09_553 : LagrangeMoutCert := ⟨(35000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 206776605483⟩
def lmout_s09_554 : LagrangeMoutCert := ⟨(37000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 217387948212⟩
def lmout_s09_555 : LagrangeMoutCert := ⟨(41000000000 : ℚ), (117 : ℚ) / 2500, (469 : ℚ) / 10000, 4, (1 : ℚ) / 238471536837⟩
def lmout_s09_556 : LagrangeMoutCert := ⟨(55000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 311001974213⟩
def lmout_s09_557 : LagrangeMoutCert := ⟨(57000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 321227577148⟩
def lmout_s09_558 : LagrangeMoutCert := ⟨(59000000000 : ℚ), (447 : ℚ) / 10000, (28 : ℚ) / 625, 4, (1 : ℚ) / 331426266179⟩
def lmout_s09_559 : LagrangeMoutCert := ⟨(61000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 341601081302⟩
def lmout_s09_560 : LagrangeMoutCert := ⟨(65000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 361841387454⟩
def lmout_s09_561 : LagrangeMoutCert := ⟨(68000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 376983740038⟩
def lmout_s09_562 : LagrangeMoutCert := ⟨(72000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 397060825175⟩
def lmout_s09_563 : LagrangeMoutCert := ⟨(79000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 431995216605⟩
def lmout_s09_564 : LagrangeMoutCert := ⟨(84000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 456784202720⟩
def lmout_s09_565 : LagrangeMoutCert := ⟨(85000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 461749915805⟩
def lmout_s09_566 : LagrangeMoutCert := ⟨(88000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 476576896752⟩
def lmout_s09_567 : LagrangeMoutCert := ⟨(91000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 491309673018⟩
def lmout_s09_568 : LagrangeMoutCert := ⟨(92000000000 : ℚ), (423 : ℚ) / 10000, (53 : ℚ) / 1250, 4, (1 : ℚ) / 496235282890⟩
def lmout_s09_569 : LagrangeMoutCert := ⟨(100000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 535400017239⟩
def lmout_s09_570 : LagrangeMoutCert := ⟨(110000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 584032261232⟩
def lmout_s09_571 : LagrangeMoutCert := ⟨(120000000000 : ℚ), (409 : ℚ) / 10000, (41 : ℚ) / 1000, 4, (1 : ℚ) / 632367607831⟩
def lmout_s09_572 : LagrangeMoutCert := ⟨(130000000000 : ℚ), (81 : ℚ) / 2000, (203 : ℚ) / 5000, 4, (1 : ℚ) / 680353714081⟩
def lmout_s09_573 : LagrangeMoutCert := ⟨(150000000000 : ℚ), (199 : ℚ) / 5000, (399 : ℚ) / 10000, 4, (1 : ℚ) / 775512310359⟩
def lmout_s09_574 : LagrangeMoutCert := ⟨(160000000000 : ℚ), (79 : ℚ) / 2000, (99 : ℚ) / 2500, 4, (1 : ℚ) / 822722031851⟩
def lmout_s09_575 : LagrangeMoutCert := ⟨(170000000000 : ℚ), (49 : ℚ) / 1250, (393 : ℚ) / 10000, 4, (1 : ℚ) / 869734827571⟩
def lmout_s09_576 : LagrangeMoutCert := ⟨(180000000000 : ℚ), (389 : ℚ) / 10000, (39 : ℚ) / 1000, 4, (1 : ℚ) / 916573158152⟩
def lmout_s09_577 : LagrangeMoutCert := ⟨(190000000000 : ℚ), (387 : ℚ) / 10000, (97 : ℚ) / 2500, 4, (1 : ℚ) / 963154675056⟩
def lmout_s09_578 : LagrangeMoutCert := ⟨(200000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 1009629773092⟩
def lmout_s09_579 : LagrangeMoutCert := ⟨(210000000000 : ℚ), (191 : ℚ) / 5000, (383 : ℚ) / 10000, 4, (1 : ℚ) / 1055874240014⟩
def lmout_s09_580 : LagrangeMoutCert := ⟨(220000000000 : ℚ), (19 : ℚ) / 500, (381 : ℚ) / 10000, 4, (1 : ℚ) / 1101995858000⟩
def lmout_s09_581 : LagrangeMoutCert := ⟨(230000000000 : ℚ), (377 : ℚ) / 10000, (189 : ℚ) / 5000, 4, (1 : ℚ) / 1148113533696⟩
def lmout_s09_582 : LagrangeMoutCert := ⟨(240000000000 : ℚ), (3 : ℚ) / 80, (47 : ℚ) / 1250, 4, (1 : ℚ) / 1193954753505⟩
def lmout_s09_583 : LagrangeMoutCert := ⟨(270000000000 : ℚ), (37 : ℚ) / 1000, (371 : ℚ) / 10000, 4, (1 : ℚ) / 1330542960419⟩
def lmout_s09_584 : LagrangeMoutCert := ⟨(280000000000 : ℚ), (23 : ℚ) / 625, (369 : ℚ) / 10000, 4, (1 : ℚ) / 1375973366493⟩
def lmout_s09_585 : LagrangeMoutCert := ⟨(340000000000 : ℚ), (359 : ℚ) / 10000, (9 : ℚ) / 250, 4, (1 : ℚ) / 1645913473746⟩
def lmout_s09_586 : LagrangeMoutCert := ⟨(380000000000 : ℚ), (71 : ℚ) / 2000, (89 : ℚ) / 2500, 4, (1 : ℚ) / 1823665070743⟩
def lmout_s09_587 : LagrangeMoutCert := ⟨(400000000000 : ℚ), (22 : ℚ) / 625, (353 : ℚ) / 10000, 4, (1 : ℚ) / 1912402213191⟩
def lmout_s09_588 : LagrangeMoutCert := ⟨(460000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 2176299986512⟩
def lmout_s09_589 : LagrangeMoutCert := ⟨(500000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 2350786564378⟩
def lmout_s09_590 : LagrangeMoutCert := ⟨(510000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 2394326967071⟩
def lmout_s09_591 : LagrangeMoutCert := ⟨(530000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 2481373112466⟩
def lmout_s09_592 : LagrangeMoutCert := ⟨(540000000000 : ℚ), (339 : ℚ) / 10000, (17 : ℚ) / 500, 4, (1 : ℚ) / 2524911142260⟩
def lmout_s09_593 : LagrangeMoutCert := ⟨(550000000000 : ℚ), (339 : ℚ) / 10000, (17 : ℚ) / 500, 4, (1 : ℚ) / 2567864104469⟩
def lmout_s09_594 : LagrangeMoutCert := ⟨(600000000000 : ℚ), (67 : ℚ) / 2000, (21 : ℚ) / 625, 4, (1 : ℚ) / 2783750025221⟩
def lmout_s09_595 : LagrangeMoutCert := ⟨(610000000000 : ℚ), (167 : ℚ) / 5000, (67 : ℚ) / 2000, 4, (1 : ℚ) / 2826993777879⟩
def lmout_s09_596 : LagrangeMoutCert := ⟨(620000000000 : ℚ), (167 : ℚ) / 5000, (67 : ℚ) / 2000, 4, (1 : ℚ) / 2869675867349⟩
def lmout_s09_597 : LagrangeMoutCert := ⟨(630000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 2912672485059⟩
def lmout_s09_598 : LagrangeMoutCert := ⟨(650000000000 : ℚ), (83 : ℚ) / 2500, (333 : ℚ) / 10000, 4, (1 : ℚ) / 2998345174300⟩
def lmout_s09_599 : LagrangeMoutCert := ⟨(660000000000 : ℚ), (331 : ℚ) / 10000, (83 : ℚ) / 2500, 4, (1 : ℚ) / 3041261218358⟩
def lmout_s09_600 : LagrangeMoutCert := ⟨(680000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 3126658072303⟩
def lmout_s09_601 : LagrangeMoutCert := ⟨(700000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 3211977519226⟩
def lmout_s09_602 : LagrangeMoutCert := ⟨(740000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 3382625293834⟩
def lmout_s09_603 : LagrangeMoutCert := ⟨(800000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 3636735994225⟩
def lmout_s09_604 : LagrangeMoutCert := ⟨(830000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 3763135269100⟩
def lmout_s09_605 : LagrangeMoutCert := ⟨(840000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 3805650843384⟩
def lmout_s09_606 : LagrangeMoutCert := ⟨(930000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4183778360074⟩
def lmout_s09_607 : LagrangeMoutCert := ⟨(940000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4225330768599⟩
def lmout_s09_608 : LagrangeMoutCert := ⟨(970000000000 : ℚ), (63 : ℚ) / 2000, (79 : ℚ) / 2500, 4, (1 : ℚ) / 4351741588225⟩
def lmout_s09_609 : LagrangeMoutCert := ⟨(1100000000000 : ℚ), (311 : ℚ) / 10000, (39 : ℚ) / 1250, 4, (1 : ℚ) / 4891855774491⟩
def lmout_s09_610 : LagrangeMoutCert := ⟨(1200000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 5306052869644⟩
def lmout_s09_611 : LagrangeMoutCert := ⟨(1300000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 5717564009933⟩
def lmout_s09_612 : LagrangeMoutCert := ⟨(1400000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 6127853635271⟩
def lmout_s09_613 : LagrangeMoutCert := ⟨(1500000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 6534775817910⟩
def lmout_s09_614 : LagrangeMoutCert := ⟨(1700000000000 : ℚ), (147 : ℚ) / 5000, (59 : ℚ) / 2000, 4, (1 : ℚ) / 7346894742274⟩
def lmout_s09_615 : LagrangeMoutCert := ⟨(1900000000000 : ℚ), (29 : ℚ) / 1000, (291 : ℚ) / 10000, 4, (1 : ℚ) / 8152835347523⟩
def lmout_s09_616 : LagrangeMoutCert := ⟨(2100000000000 : ℚ), (287 : ℚ) / 10000, (18 : ℚ) / 625, 4, (1 : ℚ) / 8953360456834⟩
def lmout_s09_617 : LagrangeMoutCert := ⟨(2400000000000 : ℚ), (141 : ℚ) / 5000, (283 : ℚ) / 10000, 4, (1 : ℚ) / 10147434685846⟩
def lmout_s09_618 : LagrangeMoutCert := ⟨(3000000000000 : ℚ), (137 : ℚ) / 5000, (11 : ℚ) / 400, 4, (1 : ℚ) / 12512718037778⟩
def lmout_s09_619 : LagrangeMoutCert := ⟨(3600000000000 : ℚ), (67 : ℚ) / 2500, (269 : ℚ) / 10000, 4, (1 : ℚ) / 14851220628501⟩
def lmout_s09_620 : LagrangeMoutCert := ⟨(4300000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 17555058071623⟩
def lmout_s09_621 : LagrangeMoutCert := ⟨(9100000000000 : ℚ), (239 : ℚ) / 10000, (3 : ℚ) / 125, 4, (1 : ℚ) / 35619299832962⟩
def lmout_s09_622 : LagrangeMoutCert := ⟨(11000000000000 : ℚ), (233 : ℚ) / 10000, (117 : ℚ) / 5000, 4, (1 : ℚ) / 42626615913411⟩

def hw_r1_s09_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (74031 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 31373 20000 200399 100000 54421 50000 calc_s09_2)⟩, ⟨6, 10126, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 29389 20000 40123 20000 2203 2000 calc_s09_3)⟩, ⟨7, (111753 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 27601 20000 200803 100000 11121 10000 calc_s09_4)⟩, ⟨8, (12421 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 812 625 200969 100000 3503 3125 calc_s09_5)⟩, ⟨9, (17361 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 4903 4000 201117 100000 56427 50000 calc_s09_6)⟩, ⟨10, (19483 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 4903 4000 201117 100000 56427 50000 calc_s09_6)⟩, ⟨11, (5513 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 20137 10000 114103 100000 calc_s09_7)⟩, ⟨12, (6247 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 20137 10000 114103 100000 calc_s09_7)⟩, ⟨13, 177, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 21953 20000 20137 10000 114103 100000 calc_s09_7)⟩]
theorem hw_r1_s09_0_l0_i0_ok : hw_r1_s09_0_l0_i0.all (QuarticHWEntryIgnition.check 18 (21 / 10) (51 / 20) none) = true := by native_decide
def rpp_r1_s09_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (183 / 20000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e0 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (1879 / 100000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e1 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (29 / 1000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e2 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (397 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e3 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (493 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e4 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (573 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (17 : ℚ) / 400⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (21 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e5 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (713 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e6 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (839 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e7 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (49 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e8 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e9 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1323 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e10 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (1543 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e11 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (173 / 2500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (7 : ℚ) / 200⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (17 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (69 : ℚ) / 500⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e12 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (823 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 40⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (29 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (41 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (29 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e13 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (483 / 5000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (107 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (23 : ℚ) / 400⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (119 : ℚ) / 2000⟩, ⟨(25 : ℚ) / 131072, (53 : ℚ) / 262144, (61 : ℚ) / 1000⟩, ⟨(53 : ℚ) / 262144, (7 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (8 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (31 : ℚ) / 400⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e14 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e15 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1323 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e16 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (1543 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e17 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (281 / 2500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 200⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (27 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (8 : ℚ) / 125⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (12 : ℚ) / 125⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (83 : ℚ) / 500⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e18 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (261 / 2000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (17 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (21 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (111 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (31 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(11 : ℚ) / 16384, (25 : ℚ) / 32768, (41 : ℚ) / 500⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (43 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (23 : ℚ) / 250⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (7 : ℚ) / 50⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (41 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e19 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (1543 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e20 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3123 / 100000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e21 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (397 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e22 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (493 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e23 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (599 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e24 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (713 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e25 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (839 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e26 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (49 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e27 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e28 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1323 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e29 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (599 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e30 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (713 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e31 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (839 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e32 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (49 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e33 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e34 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1323 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e35 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (49 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e36 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e37 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1323 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e38 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1323 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e39 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (493 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e40 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (599 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e41 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (713 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e42 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (839 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e43 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (49 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e44 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e45 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (839 / 10000), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e46 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (49 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e47 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (57 / 500), ⟨[([⟨(8 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (51 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (41 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e48 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (2369 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e49 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (3123 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e50 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (397 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e51 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (493 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e52 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (599 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e53 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (713 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e54 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (839 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e55 = true := by native_decide
def rpp_r1_s09_0_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (49 / 500), ⟨[]⟩⟩
private theorem rpp_r1_s09_0_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none rpp_r1_s09_0_l0_i0_e56 = true := by native_decide
def rpp_r1_s09_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s09_0_l0_i0_e0, rpp_r1_s09_0_l0_i0_e1, rpp_r1_s09_0_l0_i0_e2, rpp_r1_s09_0_l0_i0_e3, rpp_r1_s09_0_l0_i0_e4, rpp_r1_s09_0_l0_i0_e5, rpp_r1_s09_0_l0_i0_e6, rpp_r1_s09_0_l0_i0_e7, rpp_r1_s09_0_l0_i0_e8, rpp_r1_s09_0_l0_i0_e9, rpp_r1_s09_0_l0_i0_e10, rpp_r1_s09_0_l0_i0_e11, rpp_r1_s09_0_l0_i0_e12, rpp_r1_s09_0_l0_i0_e13, rpp_r1_s09_0_l0_i0_e14, rpp_r1_s09_0_l0_i0_e15, rpp_r1_s09_0_l0_i0_e16, rpp_r1_s09_0_l0_i0_e17, rpp_r1_s09_0_l0_i0_e18, rpp_r1_s09_0_l0_i0_e19, rpp_r1_s09_0_l0_i0_e20, rpp_r1_s09_0_l0_i0_e21, rpp_r1_s09_0_l0_i0_e22, rpp_r1_s09_0_l0_i0_e23, rpp_r1_s09_0_l0_i0_e24, rpp_r1_s09_0_l0_i0_e25, rpp_r1_s09_0_l0_i0_e26, rpp_r1_s09_0_l0_i0_e27, rpp_r1_s09_0_l0_i0_e28, rpp_r1_s09_0_l0_i0_e29, rpp_r1_s09_0_l0_i0_e30, rpp_r1_s09_0_l0_i0_e31, rpp_r1_s09_0_l0_i0_e32, rpp_r1_s09_0_l0_i0_e33, rpp_r1_s09_0_l0_i0_e34, rpp_r1_s09_0_l0_i0_e35, rpp_r1_s09_0_l0_i0_e36, rpp_r1_s09_0_l0_i0_e37, rpp_r1_s09_0_l0_i0_e38, rpp_r1_s09_0_l0_i0_e39, rpp_r1_s09_0_l0_i0_e40, rpp_r1_s09_0_l0_i0_e41, rpp_r1_s09_0_l0_i0_e42, rpp_r1_s09_0_l0_i0_e43, rpp_r1_s09_0_l0_i0_e44, rpp_r1_s09_0_l0_i0_e45, rpp_r1_s09_0_l0_i0_e46, rpp_r1_s09_0_l0_i0_e47, rpp_r1_s09_0_l0_i0_e48, rpp_r1_s09_0_l0_i0_e49, rpp_r1_s09_0_l0_i0_e50, rpp_r1_s09_0_l0_i0_e51, rpp_r1_s09_0_l0_i0_e52, rpp_r1_s09_0_l0_i0_e53, rpp_r1_s09_0_l0_i0_e54, rpp_r1_s09_0_l0_i0_e55, rpp_r1_s09_0_l0_i0_e56]
theorem rpp_r1_s09_0_l0_i0_ok : rpp_r1_s09_0_l0_i0.all (QuarticRppEntryIgnition.check 18 (21 / 10) (51 / 20) none) = true := by
  simp only [rpp_r1_s09_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s09_0_l0_i0_e0_ok, rpp_r1_s09_0_l0_i0_e1_ok, rpp_r1_s09_0_l0_i0_e2_ok, rpp_r1_s09_0_l0_i0_e3_ok, rpp_r1_s09_0_l0_i0_e4_ok, rpp_r1_s09_0_l0_i0_e5_ok, rpp_r1_s09_0_l0_i0_e6_ok, rpp_r1_s09_0_l0_i0_e7_ok, rpp_r1_s09_0_l0_i0_e8_ok, rpp_r1_s09_0_l0_i0_e9_ok, rpp_r1_s09_0_l0_i0_e10_ok, rpp_r1_s09_0_l0_i0_e11_ok, rpp_r1_s09_0_l0_i0_e12_ok, rpp_r1_s09_0_l0_i0_e13_ok, rpp_r1_s09_0_l0_i0_e14_ok, rpp_r1_s09_0_l0_i0_e15_ok, rpp_r1_s09_0_l0_i0_e16_ok, rpp_r1_s09_0_l0_i0_e17_ok, rpp_r1_s09_0_l0_i0_e18_ok, rpp_r1_s09_0_l0_i0_e19_ok, rpp_r1_s09_0_l0_i0_e20_ok, rpp_r1_s09_0_l0_i0_e21_ok, rpp_r1_s09_0_l0_i0_e22_ok, rpp_r1_s09_0_l0_i0_e23_ok, rpp_r1_s09_0_l0_i0_e24_ok, rpp_r1_s09_0_l0_i0_e25_ok, rpp_r1_s09_0_l0_i0_e26_ok, rpp_r1_s09_0_l0_i0_e27_ok, rpp_r1_s09_0_l0_i0_e28_ok, rpp_r1_s09_0_l0_i0_e29_ok, rpp_r1_s09_0_l0_i0_e30_ok, rpp_r1_s09_0_l0_i0_e31_ok, rpp_r1_s09_0_l0_i0_e32_ok, rpp_r1_s09_0_l0_i0_e33_ok, rpp_r1_s09_0_l0_i0_e34_ok, rpp_r1_s09_0_l0_i0_e35_ok, rpp_r1_s09_0_l0_i0_e36_ok, rpp_r1_s09_0_l0_i0_e37_ok, rpp_r1_s09_0_l0_i0_e38_ok, rpp_r1_s09_0_l0_i0_e39_ok, rpp_r1_s09_0_l0_i0_e40_ok, rpp_r1_s09_0_l0_i0_e41_ok, rpp_r1_s09_0_l0_i0_e42_ok, rpp_r1_s09_0_l0_i0_e43_ok, rpp_r1_s09_0_l0_i0_e44_ok, rpp_r1_s09_0_l0_i0_e45_ok, rpp_r1_s09_0_l0_i0_e46_ok, rpp_r1_s09_0_l0_i0_e47_ok, rpp_r1_s09_0_l0_i0_e48_ok, rpp_r1_s09_0_l0_i0_e49_ok, rpp_r1_s09_0_l0_i0_e50_ok, rpp_r1_s09_0_l0_i0_e51_ok, rpp_r1_s09_0_l0_i0_e52_ok, rpp_r1_s09_0_l0_i0_e53_ok, rpp_r1_s09_0_l0_i0_e54_ok, rpp_r1_s09_0_l0_i0_e55_ok, rpp_r1_s09_0_l0_i0_e56_ok]
def hw_r1_s09_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (208597 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 19147 10000 200141 100000 53571 50000 calc_s09_1)⟩, ⟨6, (56223 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 7019 4000 200399 100000 54421 50000 calc_s09_2)⟩, ⟨7, (30536 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 7019 4000 200399 100000 54421 50000 calc_s09_2)⟩, ⟨8, (67053 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 32277 20000 40123 20000 2203 2000 calc_s09_3)⟩, ⟨9, (9247 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 3723 2500 200803 100000 11121 10000 calc_s09_4)⟩, ⟨10, (10249 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 13783 10000 200969 100000 3503 3125 calc_s09_5)⟩, ⟨11, (11433 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 13783 10000 200969 100000 3503 3125 calc_s09_5)⟩, ⟨12, (3201 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 12793 10000 201117 100000 56427 50000 calc_s09_6)⟩, ⟨13, (898 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 12793 10000 201117 100000 56427 50000 calc_s09_6)⟩]
theorem hw_r1_s09_1_l0_i0_ok : hw_r1_s09_1_l0_i0.all (QuarticHWEntryIgnition.check 18 (51 / 20) (31 / 10) none) = true := by native_decide
def rpp_r1_s09_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (227 / 25000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e0 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (1867 / 100000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e1 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (2881 / 100000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e2 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (79 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e3 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (491 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e4 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (119 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e5 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (709 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e6 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (167 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e7 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (39 / 400), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e8 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e9 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1317 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e10 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (307 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e11 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (173 / 2500), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (5 : ℚ) / 131072, (17 : ℚ) / 500⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (17 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (69 : ℚ) / 500⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e12 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (823 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 40⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (29 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (41 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (29 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e13 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (193 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (13 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (23 : ℚ) / 400⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (129 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (19 : ℚ) / 250⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e14 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e15 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1317 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e16 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (307 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e17 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (281 / 2500), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 200⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (27 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (8 : ℚ) / 125⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (12 : ℚ) / 125⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (331 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e18 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (261 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (17 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (21 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (11 : ℚ) / 200⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (31 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (139 : ℚ) / 2000⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(11 : ℚ) / 16384, (25 : ℚ) / 32768, (41 : ℚ) / 500⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (43 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (23 : ℚ) / 250⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (13 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e19 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (307 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e20 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3169 / 100000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e21 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (397 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e22 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (491 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e23 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (119 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e24 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (709 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e25 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (167 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e26 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (39 / 400), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e27 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e28 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1317 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e29 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (119 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e30 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (709 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e31 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (167 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e32 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (39 / 400), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e33 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e34 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1317 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e35 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (39 / 400), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e36 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e37 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1317 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e38 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1317 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e39 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (491 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e40 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (119 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e41 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (709 / 10000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e42 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (167 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e43 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (39 / 400), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e44 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e45 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (167 / 2000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e46 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (39 / 400), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e47 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (567 / 5000), ⟨[([⟨(41 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(41 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(31 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(31 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(21 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 20, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(11 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 20, (13 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (31 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (13 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e48 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (2399 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e49 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (3169 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e50 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (397 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e51 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (491 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e52 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (119 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e53 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (709 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e54 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (167 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e55 = true := by native_decide
def rpp_r1_s09_1_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (39 / 400), ⟨[]⟩⟩
private theorem rpp_r1_s09_1_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none rpp_r1_s09_1_l0_i0_e56 = true := by native_decide
def rpp_r1_s09_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s09_1_l0_i0_e0, rpp_r1_s09_1_l0_i0_e1, rpp_r1_s09_1_l0_i0_e2, rpp_r1_s09_1_l0_i0_e3, rpp_r1_s09_1_l0_i0_e4, rpp_r1_s09_1_l0_i0_e5, rpp_r1_s09_1_l0_i0_e6, rpp_r1_s09_1_l0_i0_e7, rpp_r1_s09_1_l0_i0_e8, rpp_r1_s09_1_l0_i0_e9, rpp_r1_s09_1_l0_i0_e10, rpp_r1_s09_1_l0_i0_e11, rpp_r1_s09_1_l0_i0_e12, rpp_r1_s09_1_l0_i0_e13, rpp_r1_s09_1_l0_i0_e14, rpp_r1_s09_1_l0_i0_e15, rpp_r1_s09_1_l0_i0_e16, rpp_r1_s09_1_l0_i0_e17, rpp_r1_s09_1_l0_i0_e18, rpp_r1_s09_1_l0_i0_e19, rpp_r1_s09_1_l0_i0_e20, rpp_r1_s09_1_l0_i0_e21, rpp_r1_s09_1_l0_i0_e22, rpp_r1_s09_1_l0_i0_e23, rpp_r1_s09_1_l0_i0_e24, rpp_r1_s09_1_l0_i0_e25, rpp_r1_s09_1_l0_i0_e26, rpp_r1_s09_1_l0_i0_e27, rpp_r1_s09_1_l0_i0_e28, rpp_r1_s09_1_l0_i0_e29, rpp_r1_s09_1_l0_i0_e30, rpp_r1_s09_1_l0_i0_e31, rpp_r1_s09_1_l0_i0_e32, rpp_r1_s09_1_l0_i0_e33, rpp_r1_s09_1_l0_i0_e34, rpp_r1_s09_1_l0_i0_e35, rpp_r1_s09_1_l0_i0_e36, rpp_r1_s09_1_l0_i0_e37, rpp_r1_s09_1_l0_i0_e38, rpp_r1_s09_1_l0_i0_e39, rpp_r1_s09_1_l0_i0_e40, rpp_r1_s09_1_l0_i0_e41, rpp_r1_s09_1_l0_i0_e42, rpp_r1_s09_1_l0_i0_e43, rpp_r1_s09_1_l0_i0_e44, rpp_r1_s09_1_l0_i0_e45, rpp_r1_s09_1_l0_i0_e46, rpp_r1_s09_1_l0_i0_e47, rpp_r1_s09_1_l0_i0_e48, rpp_r1_s09_1_l0_i0_e49, rpp_r1_s09_1_l0_i0_e50, rpp_r1_s09_1_l0_i0_e51, rpp_r1_s09_1_l0_i0_e52, rpp_r1_s09_1_l0_i0_e53, rpp_r1_s09_1_l0_i0_e54, rpp_r1_s09_1_l0_i0_e55, rpp_r1_s09_1_l0_i0_e56]
theorem rpp_r1_s09_1_l0_i0_ok : rpp_r1_s09_1_l0_i0.all (QuarticRppEntryIgnition.check 18 (51 / 20) (31 / 10) none) = true := by
  simp only [rpp_r1_s09_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s09_1_l0_i0_e0_ok, rpp_r1_s09_1_l0_i0_e1_ok, rpp_r1_s09_1_l0_i0_e2_ok, rpp_r1_s09_1_l0_i0_e3_ok, rpp_r1_s09_1_l0_i0_e4_ok, rpp_r1_s09_1_l0_i0_e5_ok, rpp_r1_s09_1_l0_i0_e6_ok, rpp_r1_s09_1_l0_i0_e7_ok, rpp_r1_s09_1_l0_i0_e8_ok, rpp_r1_s09_1_l0_i0_e9_ok, rpp_r1_s09_1_l0_i0_e10_ok, rpp_r1_s09_1_l0_i0_e11_ok, rpp_r1_s09_1_l0_i0_e12_ok, rpp_r1_s09_1_l0_i0_e13_ok, rpp_r1_s09_1_l0_i0_e14_ok, rpp_r1_s09_1_l0_i0_e15_ok, rpp_r1_s09_1_l0_i0_e16_ok, rpp_r1_s09_1_l0_i0_e17_ok, rpp_r1_s09_1_l0_i0_e18_ok, rpp_r1_s09_1_l0_i0_e19_ok, rpp_r1_s09_1_l0_i0_e20_ok, rpp_r1_s09_1_l0_i0_e21_ok, rpp_r1_s09_1_l0_i0_e22_ok, rpp_r1_s09_1_l0_i0_e23_ok, rpp_r1_s09_1_l0_i0_e24_ok, rpp_r1_s09_1_l0_i0_e25_ok, rpp_r1_s09_1_l0_i0_e26_ok, rpp_r1_s09_1_l0_i0_e27_ok, rpp_r1_s09_1_l0_i0_e28_ok, rpp_r1_s09_1_l0_i0_e29_ok, rpp_r1_s09_1_l0_i0_e30_ok, rpp_r1_s09_1_l0_i0_e31_ok, rpp_r1_s09_1_l0_i0_e32_ok, rpp_r1_s09_1_l0_i0_e33_ok, rpp_r1_s09_1_l0_i0_e34_ok, rpp_r1_s09_1_l0_i0_e35_ok, rpp_r1_s09_1_l0_i0_e36_ok, rpp_r1_s09_1_l0_i0_e37_ok, rpp_r1_s09_1_l0_i0_e38_ok, rpp_r1_s09_1_l0_i0_e39_ok, rpp_r1_s09_1_l0_i0_e40_ok, rpp_r1_s09_1_l0_i0_e41_ok, rpp_r1_s09_1_l0_i0_e42_ok, rpp_r1_s09_1_l0_i0_e43_ok, rpp_r1_s09_1_l0_i0_e44_ok, rpp_r1_s09_1_l0_i0_e45_ok, rpp_r1_s09_1_l0_i0_e46_ok, rpp_r1_s09_1_l0_i0_e47_ok, rpp_r1_s09_1_l0_i0_e48_ok, rpp_r1_s09_1_l0_i0_e49_ok, rpp_r1_s09_1_l0_i0_e50_ok, rpp_r1_s09_1_l0_i0_e51_ok, rpp_r1_s09_1_l0_i0_e52_ok, rpp_r1_s09_1_l0_i0_e53_ok, rpp_r1_s09_1_l0_i0_e54_ok, rpp_r1_s09_1_l0_i0_e55_ok, rpp_r1_s09_1_l0_i0_e56_ok]
def hw_r1_s09_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (118674 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 54613 20000 49853 25000 25617 25000 calc_s09_0)⟩, ⟨6, (251419 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 43109 20000 200141 100000 53571 50000 calc_s09_1)⟩, ⟨7, (134593 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 43109 20000 200141 100000 53571 50000 calc_s09_1)⟩, ⟨8, (36477 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 19297 10000 200399 100000 54421 50000 calc_s09_2)⟩, ⟨9, (39623 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 19297 10000 200399 100000 54421 50000 calc_s09_2)⟩, ⟨10, (5434 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 34707 20000 40123 20000 2203 2000 calc_s09_3)⟩, ⟨11, (5969 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 15671 10000 200803 100000 11121 10000 calc_s09_4)⟩, ⟨12, (6611 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 15671 10000 200803 100000 11121 10000 calc_s09_4)⟩, ⟨13, (3661 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 15671 10000 200803 100000 11121 10000 calc_s09_4)⟩]
theorem hw_r1_s09_2_l0_i0_ok : hw_r1_s09_2_l0_i0.all (QuarticHWEntryIgnition.check 18 (31 / 10) (19 / 5) none) = true := by native_decide
def rpp_r1_s09_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (451 / 50000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e0 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (927 / 50000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e1 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (2861 / 100000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e2 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (393 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e3 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (49 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e4 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (37 / 625), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e5 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (141 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e6 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (83 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e7 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (969 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e8 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e9 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1309 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e10 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (61 / 400), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e11 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (141 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e12 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (823 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 40⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (29 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (41 : ℚ) / 1000⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (29 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e13 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (193 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (13 : ℚ) / 250⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (23 : ℚ) / 400⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (129 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (19 : ℚ) / 250⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e14 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e15 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1309 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e16 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (61 / 400), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e17 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (281 / 2500), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (17 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (9 : ℚ) / 200⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (27 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (8 : ℚ) / 125⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (12 : ℚ) / 125⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (331 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e18 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (261 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (17 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (19 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (21 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (11 : ℚ) / 200⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (31 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (139 : ℚ) / 2000⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (19 : ℚ) / 250⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (2 : ℚ) / 25⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (21 : ℚ) / 250⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (43 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (23 : ℚ) / 250⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (33 : ℚ) / 10, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e19 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (61 / 400), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e20 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3211 / 100000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e21 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (201 / 5000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e22 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (49 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e23 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (37 / 625), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e24 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (141 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e25 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (83 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e26 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (969 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e27 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e28 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1309 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e29 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (37 / 625), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e30 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (141 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e31 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (83 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e32 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (969 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e33 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e34 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1309 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e35 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (969 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e36 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e37 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1309 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e38 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1309 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(0 : ℚ), (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e39 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (49 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e40 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (37 / 625), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e41 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (141 / 2000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e42 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (83 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e43 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (969 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e44 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e45 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (83 / 1000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e46 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (969 / 10000), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e47 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (141 / 1250), ⟨[([⟨(13 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(13 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(21 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(8 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(8 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 10, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(11 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 5, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(3 : ℚ) / 5, (33 : ℚ) / 10, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (19 : ℚ) / 5, (0 : ℚ)⟩], [⟨(1 : ℚ) / 10, (33 : ℚ) / 10, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e48 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (121 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e49 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (3211 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e50 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (201 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e51 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (49 / 1000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e52 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (37 / 625), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e53 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (141 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e54 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (83 / 1000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e55 = true := by native_decide
def rpp_r1_s09_2_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (969 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s09_2_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none rpp_r1_s09_2_l0_i0_e56 = true := by native_decide
def rpp_r1_s09_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s09_2_l0_i0_e0, rpp_r1_s09_2_l0_i0_e1, rpp_r1_s09_2_l0_i0_e2, rpp_r1_s09_2_l0_i0_e3, rpp_r1_s09_2_l0_i0_e4, rpp_r1_s09_2_l0_i0_e5, rpp_r1_s09_2_l0_i0_e6, rpp_r1_s09_2_l0_i0_e7, rpp_r1_s09_2_l0_i0_e8, rpp_r1_s09_2_l0_i0_e9, rpp_r1_s09_2_l0_i0_e10, rpp_r1_s09_2_l0_i0_e11, rpp_r1_s09_2_l0_i0_e12, rpp_r1_s09_2_l0_i0_e13, rpp_r1_s09_2_l0_i0_e14, rpp_r1_s09_2_l0_i0_e15, rpp_r1_s09_2_l0_i0_e16, rpp_r1_s09_2_l0_i0_e17, rpp_r1_s09_2_l0_i0_e18, rpp_r1_s09_2_l0_i0_e19, rpp_r1_s09_2_l0_i0_e20, rpp_r1_s09_2_l0_i0_e21, rpp_r1_s09_2_l0_i0_e22, rpp_r1_s09_2_l0_i0_e23, rpp_r1_s09_2_l0_i0_e24, rpp_r1_s09_2_l0_i0_e25, rpp_r1_s09_2_l0_i0_e26, rpp_r1_s09_2_l0_i0_e27, rpp_r1_s09_2_l0_i0_e28, rpp_r1_s09_2_l0_i0_e29, rpp_r1_s09_2_l0_i0_e30, rpp_r1_s09_2_l0_i0_e31, rpp_r1_s09_2_l0_i0_e32, rpp_r1_s09_2_l0_i0_e33, rpp_r1_s09_2_l0_i0_e34, rpp_r1_s09_2_l0_i0_e35, rpp_r1_s09_2_l0_i0_e36, rpp_r1_s09_2_l0_i0_e37, rpp_r1_s09_2_l0_i0_e38, rpp_r1_s09_2_l0_i0_e39, rpp_r1_s09_2_l0_i0_e40, rpp_r1_s09_2_l0_i0_e41, rpp_r1_s09_2_l0_i0_e42, rpp_r1_s09_2_l0_i0_e43, rpp_r1_s09_2_l0_i0_e44, rpp_r1_s09_2_l0_i0_e45, rpp_r1_s09_2_l0_i0_e46, rpp_r1_s09_2_l0_i0_e47, rpp_r1_s09_2_l0_i0_e48, rpp_r1_s09_2_l0_i0_e49, rpp_r1_s09_2_l0_i0_e50, rpp_r1_s09_2_l0_i0_e51, rpp_r1_s09_2_l0_i0_e52, rpp_r1_s09_2_l0_i0_e53, rpp_r1_s09_2_l0_i0_e54, rpp_r1_s09_2_l0_i0_e55, rpp_r1_s09_2_l0_i0_e56]
theorem rpp_r1_s09_2_l0_i0_ok : rpp_r1_s09_2_l0_i0.all (QuarticRppEntryIgnition.check 18 (31 / 10) (19 / 5) none) = true := by
  simp only [rpp_r1_s09_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s09_2_l0_i0_e0_ok, rpp_r1_s09_2_l0_i0_e1_ok, rpp_r1_s09_2_l0_i0_e2_ok, rpp_r1_s09_2_l0_i0_e3_ok, rpp_r1_s09_2_l0_i0_e4_ok, rpp_r1_s09_2_l0_i0_e5_ok, rpp_r1_s09_2_l0_i0_e6_ok, rpp_r1_s09_2_l0_i0_e7_ok, rpp_r1_s09_2_l0_i0_e8_ok, rpp_r1_s09_2_l0_i0_e9_ok, rpp_r1_s09_2_l0_i0_e10_ok, rpp_r1_s09_2_l0_i0_e11_ok, rpp_r1_s09_2_l0_i0_e12_ok, rpp_r1_s09_2_l0_i0_e13_ok, rpp_r1_s09_2_l0_i0_e14_ok, rpp_r1_s09_2_l0_i0_e15_ok, rpp_r1_s09_2_l0_i0_e16_ok, rpp_r1_s09_2_l0_i0_e17_ok, rpp_r1_s09_2_l0_i0_e18_ok, rpp_r1_s09_2_l0_i0_e19_ok, rpp_r1_s09_2_l0_i0_e20_ok, rpp_r1_s09_2_l0_i0_e21_ok, rpp_r1_s09_2_l0_i0_e22_ok, rpp_r1_s09_2_l0_i0_e23_ok, rpp_r1_s09_2_l0_i0_e24_ok, rpp_r1_s09_2_l0_i0_e25_ok, rpp_r1_s09_2_l0_i0_e26_ok, rpp_r1_s09_2_l0_i0_e27_ok, rpp_r1_s09_2_l0_i0_e28_ok, rpp_r1_s09_2_l0_i0_e29_ok, rpp_r1_s09_2_l0_i0_e30_ok, rpp_r1_s09_2_l0_i0_e31_ok, rpp_r1_s09_2_l0_i0_e32_ok, rpp_r1_s09_2_l0_i0_e33_ok, rpp_r1_s09_2_l0_i0_e34_ok, rpp_r1_s09_2_l0_i0_e35_ok, rpp_r1_s09_2_l0_i0_e36_ok, rpp_r1_s09_2_l0_i0_e37_ok, rpp_r1_s09_2_l0_i0_e38_ok, rpp_r1_s09_2_l0_i0_e39_ok, rpp_r1_s09_2_l0_i0_e40_ok, rpp_r1_s09_2_l0_i0_e41_ok, rpp_r1_s09_2_l0_i0_e42_ok, rpp_r1_s09_2_l0_i0_e43_ok, rpp_r1_s09_2_l0_i0_e44_ok, rpp_r1_s09_2_l0_i0_e45_ok, rpp_r1_s09_2_l0_i0_e46_ok, rpp_r1_s09_2_l0_i0_e47_ok, rpp_r1_s09_2_l0_i0_e48_ok, rpp_r1_s09_2_l0_i0_e49_ok, rpp_r1_s09_2_l0_i0_e50_ok, rpp_r1_s09_2_l0_i0_e51_ok, rpp_r1_s09_2_l0_i0_e52_ok, rpp_r1_s09_2_l0_i0_e53_ok, rpp_r1_s09_2_l0_i0_e54_ok, rpp_r1_s09_2_l0_i0_e55_ok, rpp_r1_s09_2_l0_i0_e56_ok]
end LonelyRunner.StagedCellsN2Delta19
