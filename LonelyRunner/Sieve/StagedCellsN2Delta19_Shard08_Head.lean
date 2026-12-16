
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

def calc_s08_0 : QuarticCalcNegCert := ⟨(5247 : ℚ) / 20000, (13119 : ℚ) / 50000, 8, (16603 : ℚ) / 25000, (33207 : ℚ) / 50000, 4, (562 : ℚ) / 625, (44961 : ℚ) / 50000, 4⟩
def calc_s08_1 : QuarticCalcNegCert := ⟨(30009 : ℚ) / 100000, (7503 : ℚ) / 25000, 8, (32857 : ℚ) / 50000, (16429 : ℚ) / 25000, 4, (44161 : ℚ) / 50000, (22081 : ℚ) / 25000, 4⟩
def calc_s08_2 : QuarticCalcNegCert := ⟨(16823 : ℚ) / 50000, (33649 : ℚ) / 100000, 8, (32557 : ℚ) / 50000, (16279 : ℚ) / 25000, 4, (10873 : ℚ) / 12500, (21747 : ℚ) / 25000, 4⟩
def calc_s08_3 : QuarticCalcNegCert := ⟨(8109 : ℚ) / 20000, (10137 : ℚ) / 25000, 8, (32061 : ℚ) / 50000, (32063 : ℚ) / 50000, 4, (1697 : ℚ) / 2000, (21213 : ℚ) / 25000, 4⟩
def calc_s08_4 : QuarticCalcNegCert := ⟨(46999 : ℚ) / 100000, (23501 : ℚ) / 50000, 8, (6333 : ℚ) / 10000, (31667 : ℚ) / 50000, 4, (41599 : ℚ) / 50000, (104 : ℚ) / 125, 4⟩
def calc_s08_5 : QuarticCalcNegCert := ⟨(1399 : ℚ) / 2500, (55963 : ℚ) / 100000, 8, (15597 : ℚ) / 25000, (6239 : ℚ) / 10000, 4, (10161 : ℚ) / 12500, (8129 : ℚ) / 10000, 4⟩
def calc_s08_6 : QuarticCalcNegCert := ⟨(8023 : ℚ) / 12500, (64187 : ℚ) / 100000, 8, (15411 : ℚ) / 25000, (30823 : ℚ) / 50000, 4, (3991 : ℚ) / 5000, (39911 : ℚ) / 50000, 4⟩
def calc_s08_7 : QuarticCalcNegCert := ⟨(4637 : ℚ) / 6250, (14839 : ℚ) / 20000, 8, (30427 : ℚ) / 50000, (7607 : ℚ) / 12500, 4, (39149 : ℚ) / 50000, (783 : ℚ) / 1000, 4⟩
def calc_s08_8 : QuarticCalcNegCert := ⟨(83289 : ℚ) / 100000, (20823 : ℚ) / 25000, 8, (30111 : ℚ) / 50000, (1882 : ℚ) / 3125, 4, (4819 : ℚ) / 6250, (38553 : ℚ) / 50000, 4⟩
def lmin_s08_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s08_1 : LagrangeMinCert := ⟨(1 : ℚ) / 4, (1 : ℚ), (1 : ℚ), 2, (23 : ℚ) / 26⟩
def lmin_s08_2 : LagrangeMinCert := ⟨(1 : ℚ) / 2, (1 : ℚ), (1 : ℚ), 2, (18 : ℚ) / 23⟩
def lmin_s08_3 : LagrangeMinCert := ⟨(1 : ℚ), (1 : ℚ), (1 : ℚ), 2, (14 : ℚ) / 23⟩
def lmin_s08_4 : LagrangeMinCert := ⟨(3 : ℚ) / 2, (1 : ℚ), (1 : ℚ), 4, (9 : ℚ) / 19⟩
def lmin_s08_5 : LagrangeMinCert := ⟨(2 : ℚ), (1 : ℚ), (1 : ℚ), 4, (7 : ℚ) / 19⟩
def lmin_s08_6 : LagrangeMinCert := ⟨(5 : ℚ) / 2, (125 : ℚ) / 128, (63 : ℚ) / 64, 4, (9 : ℚ) / 29⟩
def lmin_s08_7 : LagrangeMinCert := ⟨(3 : ℚ), (61 : ℚ) / 64, (123 : ℚ) / 128, 4, (10 : ℚ) / 39⟩
def lmin_s08_8 : LagrangeMinCert := ⟨(13 : ℚ) / 4, (15 : ℚ) / 16, (121 : ℚ) / 128, 4, (4 : ℚ) / 17⟩
def lmin_s08_9 : LagrangeMinCert := ⟨(4 : ℚ), (117 : ℚ) / 128, (59 : ℚ) / 64, 4, (7 : ℚ) / 37⟩
def lmin_s08_10 : LagrangeMinCert := ⟨(5 : ℚ), (57 : ℚ) / 64, (115 : ℚ) / 128, 4, (10 : ℚ) / 67⟩
def lmin_s08_11 : LagrangeMinCert := ⟨(21 : ℚ) / 4, (113 : ℚ) / 128, (57 : ℚ) / 64, 4, (16 : ℚ) / 113⟩
def lmin_s08_12 : LagrangeMinCert := ⟨(25 : ℚ) / 4, (55 : ℚ) / 64, (111 : ℚ) / 128, 4, (13 : ℚ) / 110⟩
def lmin_s08_13 : LagrangeMinCert := ⟨(13 : ℚ) / 2, (55 : ℚ) / 64, (111 : ℚ) / 128, 4, (6 : ℚ) / 53⟩
def lmin_s08_14 : LagrangeMinCert := ⟨(8 : ℚ), (107 : ℚ) / 128, (27 : ℚ) / 32, 4, (1 : ℚ) / 11⟩
def lmin_s08_15 : LagrangeMinCert := ⟨(45 : ℚ) / 4, (51 : ℚ) / 64, (103 : ℚ) / 128, 4, (3 : ℚ) / 47⟩
def lmin_s08_16 : LagrangeMinCert := ⟨(19 : ℚ), (95 : ℚ) / 128, (3 : ℚ) / 4, 4, (4 : ℚ) / 109⟩
def lmin_s08_17 : LagrangeMinCert := ⟨(22 : ℚ), (93 : ℚ) / 128, (47 : ℚ) / 64, 4, (3 : ℚ) / 95⟩
def lmin_s08_18 : LagrangeMinCert := ⟨(28 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 4, (4 : ℚ) / 163⟩
def lmin_s08_19 : LagrangeMinCert := ⟨(34 : ℚ), (11 : ℚ) / 16, (89 : ℚ) / 128, 4, (1 : ℚ) / 50⟩
def lmin_s08_20 : LagrangeMinCert := ⟨(35 : ℚ), (11 : ℚ) / 16, (89 : ℚ) / 128, 4, (2 : ℚ) / 103⟩
def lmin_s08_21 : LagrangeMinCert := ⟨(40 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (1 : ℚ) / 59⟩
def lmin_s08_22 : LagrangeMinCert := ⟨(41 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (2 : ℚ) / 121⟩
def lmin_s08_23 : LagrangeMinCert := ⟨(42 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 4, (1 : ℚ) / 62⟩
def lmin_s08_24 : LagrangeMinCert := ⟨(43 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 191⟩
def lmin_s08_25 : LagrangeMinCert := ⟨(45 : ℚ), (85 : ℚ) / 128, (43 : ℚ) / 64, 4, (3 : ℚ) / 200⟩
def lmin_s08_26 : LagrangeMinCert := ⟨(56 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 4, (1 : ℚ) / 84⟩
def lmin_s08_27 : LagrangeMinCert := ⟨(58 : ℚ), (41 : ℚ) / 64, (83 : ℚ) / 128, 4, (1 : ℚ) / 87⟩
def lmin_s08_28 : LagrangeMinCert := ⟨(62 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 4, (2 : ℚ) / 187⟩
def lmin_s08_29 : LagrangeMinCert := ⟨(67 : ℚ), (5 : ℚ) / 8, (81 : ℚ) / 128, 4, (2 : ℚ) / 203⟩
def lmin_s08_30 : LagrangeMinCert := ⟨(78 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (1 : ℚ) / 118⟩
def lmin_s08_31 : LagrangeMinCert := ⟨(80 : ℚ), (79 : ℚ) / 128, (5 : ℚ) / 8, 4, (2 : ℚ) / 243⟩
def lmin_s08_32 : LagrangeMinCert := ⟨(81 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (2 : ℚ) / 247⟩
def lmin_s08_33 : LagrangeMinCert := ⟨(85 : ℚ), (39 : ℚ) / 64, (79 : ℚ) / 128, 4, (2 : ℚ) / 259⟩
def lmin_s08_34 : LagrangeMinCert := ⟨(89 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 136⟩
def lmin_s08_35 : LagrangeMinCert := ⟨(90 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (2 : ℚ) / 275⟩
def lmin_s08_36 : LagrangeMinCert := ⟨(92 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (2 : ℚ) / 281⟩
def lmin_s08_37 : LagrangeMinCert := ⟨(93 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (1 : ℚ) / 142⟩
def lmin_s08_38 : LagrangeMinCert := ⟨(94 : ℚ), (77 : ℚ) / 128, (39 : ℚ) / 64, 4, (2 : ℚ) / 287⟩
def lmin_s08_39 : LagrangeMinCert := ⟨(99 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 152⟩
def lmin_s08_40 : LagrangeMinCert := ⟨(100 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 153⟩
def lmin_s08_41 : LagrangeMinCert := ⟨(102 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 156⟩
def lmin_s08_42 : LagrangeMinCert := ⟨(104 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 159⟩
def lmin_s08_43 : LagrangeMinCert := ⟨(105 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 161⟩
def lmin_s08_44 : LagrangeMinCert := ⟨(106 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (2 : ℚ) / 325⟩
def lmin_s08_45 : LagrangeMinCert := ⟨(108 : ℚ), (19 : ℚ) / 32, (77 : ℚ) / 128, 4, (1 : ℚ) / 166⟩
def lmin_s08_46 : LagrangeMinCert := ⟨(112 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 172⟩
def lmin_s08_47 : LagrangeMinCert := ⟨(115 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 177⟩
def lmin_s08_48 : LagrangeMinCert := ⟨(121 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 187⟩
def lmin_s08_49 : LagrangeMinCert := ⟨(122 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 188⟩
def lmin_s08_50 : LagrangeMinCert := ⟨(127 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 196⟩
def lmin_s08_51 : LagrangeMinCert := ⟨(130 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 4, (1 : ℚ) / 201⟩
def lmin_s08_52 : LagrangeMinCert := ⟨(136 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 211⟩
def lmin_s08_53 : LagrangeMinCert := ⟨(138 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 214⟩
def lmin_s08_54 : LagrangeMinCert := ⟨(145 : ℚ), (73 : ℚ) / 128, (37 : ℚ) / 64, 4, (1 : ℚ) / 225⟩
def lmin_s08_55 : LagrangeMinCert := ⟨(147 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 229⟩
def lmin_s08_56 : LagrangeMinCert := ⟨(148 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 230⟩
def lmin_s08_57 : LagrangeMinCert := ⟨(149 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 232⟩
def lmin_s08_58 : LagrangeMinCert := ⟨(151 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 235⟩
def lmin_s08_59 : LagrangeMinCert := ⟨(158 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 245⟩
def lmin_s08_60 : LagrangeMinCert := ⟨(171 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 267⟩
def lmin_s08_61 : LagrangeMinCert := ⟨(176 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 4, (1 : ℚ) / 274⟩
def lmin_s08_62 : LagrangeMinCert := ⟨(188 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 294⟩
def lmin_s08_63 : LagrangeMinCert := ⟨(190 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 297⟩
def lmin_s08_64 : LagrangeMinCert := ⟨(195 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 305⟩
def lmin_s08_65 : LagrangeMinCert := ⟨(200 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 4, (1 : ℚ) / 313⟩
def lmin_s08_66 : LagrangeMinCert := ⟨(210 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 330⟩
def lmin_s08_67 : LagrangeMinCert := ⟨(220 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 4, (1 : ℚ) / 345⟩
def lmin_s08_68 : LagrangeMinCert := ⟨(230 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 362⟩
def lmin_s08_69 : LagrangeMinCert := ⟨(240 : ℚ), (17 : ℚ) / 32, (69 : ℚ) / 128, 4, (1 : ℚ) / 378⟩
def lmin_s08_70 : LagrangeMinCert := ⟨(260 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 411⟩
def lmin_s08_71 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s08_72 : LagrangeMinCert := ⟨(280 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 442⟩
def lmin_s08_73 : LagrangeMinCert := ⟨(300 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 475⟩
def lmin_s08_74 : LagrangeMinCert := ⟨(320 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 510⟩
def lmin_s08_75 : LagrangeMinCert := ⟨(330 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 525⟩
def lmin_s08_76 : LagrangeMinCert := ⟨(370 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 590⟩
def lmin_s08_77 : LagrangeMinCert := ⟨(380 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 606⟩
def lmin_s08_78 : LagrangeMinCert := ⟨(390 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 622⟩
def lmin_s08_79 : LagrangeMinCert := ⟨(420 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 672⟩
def lmin_s08_80 : LagrangeMinCert := ⟨(440 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 704⟩
def lmin_s08_81 : LagrangeMinCert := ⟨(450 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 720⟩
def lmin_s08_82 : LagrangeMinCert := ⟨(460 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 739⟩
def lmin_s08_83 : LagrangeMinCert := ⟨(470 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 755⟩
def lmin_s08_84 : LagrangeMinCert := ⟨(490 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 786⟩
def lmin_s08_85 : LagrangeMinCert := ⟨(500 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 802⟩
def lmin_s08_86 : LagrangeMinCert := ⟨(510 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 819⟩
def lmin_s08_87 : LagrangeMinCert := ⟨(570 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 918⟩
def lmin_s08_88 : LagrangeMinCert := ⟨(580 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 939⟩
def lmin_s08_89 : LagrangeMinCert := ⟨(600 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 970⟩
def lmin_s08_90 : LagrangeMinCert := ⟨(640 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1033⟩
def lmin_s08_91 : LagrangeMinCert := ⟨(650 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1050⟩
def lmin_s08_92 : LagrangeMinCert := ⟨(660 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1072⟩
def lmin_s08_93 : LagrangeMinCert := ⟨(690 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1118⟩
def lmin_s08_94 : LagrangeMinCert := ⟨(700 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1134⟩
def lmin_s08_95 : LagrangeMinCert := ⟨(710 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1150⟩
def lmin_s08_96 : LagrangeMinCert := ⟨(730 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1182⟩
def lmin_s08_97 : LagrangeMinCert := ⟨(750 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1222⟩
def lmin_s08_98 : LagrangeMinCert := ⟨(800 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1300⟩
def lmin_s08_99 : LagrangeMinCert := ⟨(830 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1348⟩
def lmin_s08_100 : LagrangeMinCert := ⟨(880 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1436⟩
def lmin_s08_101 : LagrangeMinCert := ⟨(900 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1467⟩
def lmin_s08_102 : LagrangeMinCert := ⟨(920 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1499⟩
def lmin_s08_103 : LagrangeMinCert := ⟨(980 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1607⟩
def lmin_s08_104 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s08_105 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s08_106 : LagrangeMinCert := ⟨(1200 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 4, (1 : ℚ) / 1967⟩
def lmin_s08_107 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s08_108 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s08_109 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s08_110 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s08_111 : LagrangeMinCert := ⟨(1700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2824⟩
def lmin_s08_112 : LagrangeMinCert := ⟨(1800 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2977⟩
def lmin_s08_113 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s08_114 : LagrangeMinCert := ⟨(2000 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3327⟩
def lmin_s08_115 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s08_116 : LagrangeMinCert := ⟨(2200 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3643⟩
def lmin_s08_117 : LagrangeMinCert := ⟨(2300 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3841⟩
def lmin_s08_118 : LagrangeMinCert := ⟨(2400 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3993⟩
def lmin_s08_119 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s08_120 : LagrangeMinCert := ⟨(2600 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4317⟩
def lmin_s08_121 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s08_122 : LagrangeMinCert := ⟨(2800 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4671⟩
def lmin_s08_123 : LagrangeMinCert := ⟨(2900 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4829⟩
def lmin_s08_124 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s08_125 : LagrangeMinCert := ⟨(3100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 5162⟩
def lmin_s08_126 : LagrangeMinCert := ⟨(3200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5361⟩
def lmin_s08_127 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s08_128 : LagrangeMinCert := ⟨(3400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5675⟩
def lmin_s08_129 : LagrangeMinCert := ⟨(3500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5838⟩
def lmin_s08_130 : LagrangeMinCert := ⟨(3600 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 6007⟩
def lmin_s08_131 : LagrangeMinCert := ⟨(3700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6223⟩
def lmin_s08_132 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s08_133 : LagrangeMinCert := ⟨(3900 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6531⟩
def lmin_s08_134 : LagrangeMinCert := ⟨(4000 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6691⟩
def lmin_s08_135 : LagrangeMinCert := ⟨(4100 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6854⟩
def lmin_s08_136 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s08_137 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s08_138 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s08_139 : LagrangeMinCert := ⟨(4500 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7564⟩
def lmin_s08_140 : LagrangeMinCert := ⟨(4600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7720⟩
def lmin_s08_141 : LagrangeMinCert := ⟨(4700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7880⟩
def lmin_s08_142 : LagrangeMinCert := ⟨(4800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8043⟩
def lmin_s08_143 : LagrangeMinCert := ⟨(4900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8209⟩
def lmin_s08_144 : LagrangeMinCert := ⟨(5000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8379⟩
def lmin_s08_145 : LagrangeMinCert := ⟨(5100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8628⟩
def lmin_s08_146 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s08_147 : LagrangeMinCert := ⟨(5300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8931⟩
def lmin_s08_148 : LagrangeMinCert := ⟨(5400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9086⟩
def lmin_s08_149 : LagrangeMinCert := ⟨(5700 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9569⟩
def lmin_s08_150 : LagrangeMinCert := ⟨(5800 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9736⟩
def lmin_s08_151 : LagrangeMinCert := ⟨(5900 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9905⟩
def lmin_s08_152 : LagrangeMinCert := ⟨(6000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10183⟩
def lmin_s08_153 : LagrangeMinCert := ⟨(6100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10332⟩
def lmin_s08_154 : LagrangeMinCert := ⟨(6200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10483⟩
def lmin_s08_155 : LagrangeMinCert := ⟨(6300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10636⟩
def lmin_s08_156 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s08_157 : LagrangeMinCert := ⟨(6500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10949⟩
def lmin_s08_158 : LagrangeMinCert := ⟨(6600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11109⟩
def lmin_s08_159 : LagrangeMinCert := ⟨(6700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11272⟩
def lmin_s08_160 : LagrangeMinCert := ⟨(6800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11436⟩
def lmin_s08_161 : LagrangeMinCert := ⟨(6900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11603⟩
def lmin_s08_162 : LagrangeMinCert := ⟨(7000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11773⟩
def lmin_s08_163 : LagrangeMinCert := ⟨(7100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11945⟩
def lmin_s08_164 : LagrangeMinCert := ⟨(7200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12234⟩
def lmin_s08_165 : LagrangeMinCert := ⟨(7300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12383⟩
def lmin_s08_166 : LagrangeMinCert := ⟨(7400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12535⟩
def lmin_s08_167 : LagrangeMinCert := ⟨(7500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12688⟩
def lmin_s08_168 : LagrangeMinCert := ⟨(7600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12843⟩
def lmin_s08_169 : LagrangeMinCert := ⟨(7700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13000⟩
def lmin_s08_170 : LagrangeMinCert := ⟨(7800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13158⟩
def lmin_s08_171 : LagrangeMinCert := ⟨(7900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13319⟩
def lmin_s08_172 : LagrangeMinCert := ⟨(8000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13482⟩
def lmin_s08_173 : LagrangeMinCert := ⟨(8100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13646⟩
def lmin_s08_174 : LagrangeMinCert := ⟨(8200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13813⟩
def lmin_s08_175 : LagrangeMinCert := ⟨(8400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14153⟩
def lmin_s08_176 : LagrangeMinCert := ⟨(8500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14325⟩
def lmin_s08_177 : LagrangeMinCert := ⟨(8700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14793⟩
def lmin_s08_178 : LagrangeMinCert := ⟨(8800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14943⟩
def lmin_s08_179 : LagrangeMinCert := ⟨(8900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15095⟩
def lmin_s08_180 : LagrangeMinCert := ⟨(9000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15249⟩
def lmin_s08_181 : LagrangeMinCert := ⟨(9100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15404⟩
def lmin_s08_182 : LagrangeMinCert := ⟨(9200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15560⟩
def lmin_s08_183 : LagrangeMinCert := ⟨(9300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15719⟩
def lmin_s08_184 : LagrangeMinCert := ⟨(9400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15878⟩
def lmin_s08_185 : LagrangeMinCert := ⟨(9600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16203⟩
def lmin_s08_186 : LagrangeMinCert := ⟨(9900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16702⟩
def lmin_s08_187 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s08_188 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s08_189 : LagrangeMinCert := ⟨(12000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 20273⟩
def lmin_s08_190 : LagrangeMinCert := ⟨(13000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 22104⟩
def lmin_s08_191 : LagrangeMinCert := ⟨(14000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 23690⟩
def lmin_s08_192 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s08_193 : LagrangeMinCert := ⟨(16000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 27203⟩
def lmin_s08_194 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s08_195 : LagrangeMinCert := ⟨(18000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 30483⟩
def lmin_s08_196 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s08_197 : LagrangeMinCert := ⟨(20000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 33971⟩
def lmin_s08_198 : LagrangeMinCert := ⟨(21000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 35589⟩
def lmin_s08_199 : LagrangeMinCert := ⟨(22000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 37283⟩
def lmin_s08_200 : LagrangeMinCert := ⟨(23000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 39352⟩
def lmin_s08_201 : LagrangeMinCert := ⟨(24000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 40868⟩
def lmin_s08_202 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s08_203 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s08_204 : LagrangeMinCert := ⟨(27000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 45777⟩
def lmin_s08_205 : LagrangeMinCert := ⟨(28000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 48026⟩
def lmin_s08_206 : LagrangeMinCert := ⟨(29000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 49516⟩
def lmin_s08_207 : LagrangeMinCert := ⟨(30000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 51052⟩
def lmin_s08_208 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s08_209 : LagrangeMinCert := ⟨(32000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 54269⟩
def lmin_s08_210 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s08_211 : LagrangeMinCert := ⟨(34000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 58541⟩
def lmin_s08_212 : LagrangeMinCert := ⟨(35000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 59995⟩
def lmin_s08_213 : LagrangeMinCert := ⟨(36000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 61486⟩
def lmin_s08_214 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s08_215 : LagrangeMinCert := ⟨(38000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 64579⟩
def lmin_s08_216 : LagrangeMinCert := ⟨(39000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 66183⟩
def lmin_s08_217 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s08_218 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s08_219 : LagrangeMinCert := ⟨(42000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 72467⟩
def lmin_s08_220 : LagrangeMinCert := ⟨(43000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 73900⟩
def lmin_s08_221 : LagrangeMinCert := ⟨(44000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 75361⟩
def lmin_s08_222 : LagrangeMinCert := ⟨(45000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 76852⟩
def lmin_s08_223 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s08_224 : LagrangeMinCert := ⟨(47000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 79921⟩
def lmin_s08_225 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s08_226 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s08_227 : LagrangeMinCert := ⟨(50000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 84756⟩
def lmin_s08_228 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s08_229 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s08_230 : LagrangeMinCert := ⟨(53000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 91380⟩
def lmin_s08_231 : LagrangeMinCert := ⟨(54000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 92809⟩
def lmin_s08_232 : LagrangeMinCert := ⟨(55000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 94260⟩
def lmin_s08_233 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s08_234 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s08_235 : LagrangeMinCert := ⟨(58000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 98752⟩
def lmin_s08_236 : LagrangeMinCert := ⟨(59000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 100296⟩
def lmin_s08_237 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s08_238 : LagrangeMinCert := ⟨(61000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 103457⟩
def lmin_s08_239 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s08_240 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s08_241 : LagrangeMinCert := ⟨(64000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 108386⟩
def lmin_s08_242 : LagrangeMinCert := ⟨(65000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 110081⟩
def lmin_s08_243 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s08_244 : LagrangeMinCert := ⟨(67000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 115504⟩
def lmin_s08_245 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s08_246 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s08_247 : LagrangeMinCert := ⟨(71000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 121283⟩
def lmin_s08_248 : LagrangeMinCert := ⟨(72000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 122773⟩
def lmin_s08_249 : LagrangeMinCert := ⟨(73000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 124280⟩
def lmin_s08_250 : LagrangeMinCert := ⟨(74000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 125807⟩
def lmin_s08_251 : LagrangeMinCert := ⟨(75000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 127352⟩
def lmin_s08_252 : LagrangeMinCert := ⟨(76000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 128916⟩
def lmin_s08_253 : LagrangeMinCert := ⟨(77000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 130499⟩
def lmin_s08_254 : LagrangeMinCert := ⟨(78000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 132101⟩
def lmin_s08_255 : LagrangeMinCert := ⟨(80000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 135366⟩
def lmin_s08_256 : LagrangeMinCert := ⟨(81000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 137028⟩
def lmin_s08_257 : LagrangeMinCert := ⟨(83000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 140414⟩
def lmin_s08_258 : LagrangeMinCert := ⟨(84000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 142139⟩
def lmin_s08_259 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s08_260 : LagrangeMinCert := ⟨(86000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 147978⟩
def lmin_s08_261 : LagrangeMinCert := ⟨(87000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 149394⟩
def lmin_s08_262 : LagrangeMinCert := ⟨(88000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 150824⟩
def lmin_s08_263 : LagrangeMinCert := ⟨(90000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 153726⟩
def lmin_s08_264 : LagrangeMinCert := ⟨(91000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 155198⟩
def lmin_s08_265 : LagrangeMinCert := ⟨(92000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 156683⟩
def lmin_s08_266 : LagrangeMinCert := ⟨(94000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 159698⟩
def lmin_s08_267 : LagrangeMinCert := ⟨(95000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 161227⟩
def lmin_s08_268 : LagrangeMinCert := ⟨(96000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 162770⟩
def lmin_s08_269 : LagrangeMinCert := ⟨(97000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 164328⟩
def lmin_s08_270 : LagrangeMinCert := ⟨(99000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 167490⟩
def lmin_s08_271 : LagrangeMinCert := ⟨(100000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 169093⟩
def lmin_s08_272 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s08_273 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s08_274 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s08_275 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s08_276 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s08_277 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s08_278 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s08_279 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s08_280 : LagrangeMinCert := ⟨(190000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 366434⟩
def lmin_s08_281 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s08_282 : LagrangeMinCert := ⟨(210000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 406535⟩
def lmin_s08_283 : LagrangeMinCert := ⟨(220000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 424404⟩
def lmin_s08_284 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s08_285 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s08_286 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s08_287 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s08_288 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s08_289 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s08_290 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s08_291 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s08_292 : LagrangeMinCert := ⟨(310000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 597872⟩
def lmin_s08_293 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s08_294 : LagrangeMinCert := ⟨(330000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 638763⟩
def lmin_s08_295 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s08_296 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s08_297 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s08_298 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s08_299 : LagrangeMinCert := ⟨(380000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 736316⟩
def lmin_s08_300 : LagrangeMinCert := ⟨(390000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 754266⟩
def lmin_s08_301 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s08_302 : LagrangeMinCert := ⟨(410000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 791488⟩
def lmin_s08_303 : LagrangeMinCert := ⟨(420000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 810782⟩
def lmin_s08_304 : LagrangeMinCert := ⟨(430000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 835765⟩
def lmin_s08_305 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s08_306 : LagrangeMinCert := ⟨(450000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 871070⟩
def lmin_s08_307 : LagrangeMinCert := ⟨(460000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 889277⟩
def lmin_s08_308 : LagrangeMinCert := ⟨(470000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 907865⟩
def lmin_s08_309 : LagrangeMinCert := ⟨(480000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 926842⟩
def lmin_s08_310 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s08_311 : LagrangeMinCert := ⟨(500000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 972474⟩
def lmin_s08_312 : LagrangeMinCert := ⟨(510000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 989854⟩
def lmin_s08_313 : LagrangeMinCert := ⟨(520000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1007545⟩
def lmin_s08_314 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s08_315 : LagrangeMinCert := ⟨(540000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1043880⟩
def lmin_s08_316 : LagrangeMinCert := ⟨(550000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1062536⟩
def lmin_s08_317 : LagrangeMinCert := ⟨(560000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1081525⟩
def lmin_s08_318 : LagrangeMinCert := ⟨(570000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1100853⟩
def lmin_s08_319 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s08_320 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s08_321 : LagrangeMinCert := ⟨(600000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1164159⟩
def lmin_s08_322 : LagrangeMinCert := ⟨(610000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1181895⟩
def lmin_s08_323 : LagrangeMinCert := ⟨(620000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1199901⟩
def lmin_s08_324 : LagrangeMinCert := ⟨(630000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1218181⟩
def lmin_s08_325 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s08_326 : LagrangeMinCert := ⟨(650000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1255580⟩
def lmin_s08_327 : LagrangeMinCert := ⟨(660000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1274708⟩
def lmin_s08_328 : LagrangeMinCert := ⟨(670000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1294127⟩
def lmin_s08_329 : LagrangeMinCert := ⟨(680000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1324584⟩
def lmin_s08_330 : LagrangeMinCert := ⟨(690000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1341732⟩
def lmin_s08_331 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s08_332 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s08_333 : LagrangeMinCert := ⟨(720000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1394520⟩
def lmin_s08_334 : LagrangeMinCert := ⟨(740000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1430860⟩
def lmin_s08_335 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s08_336 : LagrangeMinCert := ⟨(760000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1468147⟩
def lmin_s08_337 : LagrangeMinCert := ⟨(770000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1487153⟩
def lmin_s08_338 : LagrangeMinCert := ⟨(780000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1506405⟩
def lmin_s08_339 : LagrangeMinCert := ⟨(800000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1558572⟩
def lmin_s08_340 : LagrangeMinCert := ⟨(810000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1575661⟩
def lmin_s08_341 : LagrangeMinCert := ⟨(820000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1592938⟩
def lmin_s08_342 : LagrangeMinCert := ⟨(830000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1610404⟩
def lmin_s08_343 : LagrangeMinCert := ⟨(840000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1628061⟩
def lmin_s08_344 : LagrangeMinCert := ⟨(850000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1645912⟩
def lmin_s08_345 : LagrangeMinCert := ⟨(860000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1663958⟩
def lmin_s08_346 : LagrangeMinCert := ⟨(870000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1682203⟩
def lmin_s08_347 : LagrangeMinCert := ⟨(880000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1700647⟩
def lmin_s08_348 : LagrangeMinCert := ⟨(890000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1719294⟩
def lmin_s08_349 : LagrangeMinCert := ⟨(900000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1738144⟩
def lmin_s08_350 : LagrangeMinCert := ⟨(910000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1757202⟩
def lmin_s08_351 : LagrangeMinCert := ⟨(920000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1776468⟩
def lmin_s08_352 : LagrangeMinCert := ⟨(930000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1795946⟩
def lmin_s08_353 : LagrangeMinCert := ⟨(940000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1832534⟩
def lmin_s08_354 : LagrangeMinCert := ⟨(950000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1849493⟩
def lmin_s08_355 : LagrangeMinCert := ⟨(960000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1866608⟩
def lmin_s08_356 : LagrangeMinCert := ⟨(970000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1883883⟩
def lmin_s08_357 : LagrangeMinCert := ⟨(990000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1918912⟩
def lmin_s08_358 : LagrangeMinCert := ⟨(1000000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1936670⟩
def lmin_s08_359 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s08_360 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s08_361 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s08_362 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s08_363 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s08_364 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s08_365 : LagrangeMinCert := ⟨(1700000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3285866⟩
def lmin_s08_366 : LagrangeMinCert := ⟨(1800000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3469027⟩
def lmin_s08_367 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s08_368 : LagrangeMinCert := ⟨(2000000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3869565⟩
def lmin_s08_369 : LagrangeMinCert := ⟨(2100000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4048027⟩
def lmin_s08_370 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s08_371 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s08_372 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s08_373 : LagrangeMinCert := ⟨(2500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4817793⟩
def lmin_s08_374 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s08_375 : LagrangeMinCert := ⟨(2700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5191014⟩
def lmin_s08_376 : LagrangeMinCert := ⟨(2800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5433943⟩
def lmin_s08_377 : LagrangeMinCert := ⟨(2900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5603486⟩
def lmin_s08_378 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s08_379 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s08_380 : LagrangeMinCert := ⟨(3200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6144505⟩
def lmin_s08_381 : LagrangeMinCert := ⟨(3300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6336208⟩
def lmin_s08_382 : LagrangeMinCert := ⟨(3400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6592372⟩
def lmin_s08_383 : LagrangeMinCert := ⟨(3500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6760447⟩
def lmin_s08_384 : LagrangeMinCert := ⟨(3600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6932806⟩
def lmin_s08_385 : LagrangeMinCert := ⟨(3700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7109557⟩
def lmin_s08_386 : LagrangeMinCert := ⟨(3800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7290812⟩
def lmin_s08_387 : LagrangeMinCert := ⟨(3900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7476687⟩
def lmin_s08_388 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s08_389 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s08_390 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s08_391 : LagrangeMinCert := ⟨(4300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8288795⟩
def lmin_s08_392 : LagrangeMinCert := ⟨(4400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8460649⟩
def lmin_s08_393 : LagrangeMinCert := ⟨(4500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8636065⟩
def lmin_s08_394 : LagrangeMinCert := ⟨(4600000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8815117⟩
def lmin_s08_395 : LagrangeMinCert := ⟨(4700000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8997880⟩
def lmin_s08_396 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s08_397 : LagrangeMinCert := ⟨(4900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9374846⟩
def lmin_s08_398 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s08_399 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s08_400 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s08_401 : LagrangeMinCert := ⟨(5300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10195652⟩
def lmin_s08_402 : LagrangeMinCert := ⟨(5400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10366678⟩
def lmin_s08_403 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s08_404 : LagrangeMinCert := ⟨(5700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10897157⟩
def lmin_s08_405 : LagrangeMinCert := ⟨(5800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11079946⟩
def lmin_s08_406 : LagrangeMinCert := ⟨(5900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11265800⟩
def lmin_s08_407 : LagrangeMinCert := ⟨(6000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11454770⟩
def lmin_s08_408 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s08_409 : LagrangeMinCert := ⟨(6200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 11999328⟩
def lmin_s08_410 : LagrangeMinCert := ⟨(6300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12161286⟩
def lmin_s08_411 : LagrangeMinCert := ⟨(6400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12325428⟩
def lmin_s08_412 : LagrangeMinCert := ⟨(6500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12491786⟩
def lmin_s08_413 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s08_414 : LagrangeMinCert := ⟨(6700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12831265⟩
def lmin_s08_415 : LagrangeMinCert := ⟨(6800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13004447⟩
def lmin_s08_416 : LagrangeMinCert := ⟨(6900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13179966⟩
def lmin_s08_417 : LagrangeMinCert := ⟨(7000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13357853⟩
def lmin_s08_418 : LagrangeMinCert := ⟨(7100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13538139⟩
def lmin_s08_419 : LagrangeMinCert := ⟨(7300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13906042⟩
def lmin_s08_420 : LagrangeMinCert := ⟨(7500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14283939⟩
def lmin_s08_421 : LagrangeMinCert := ⟨(7600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14716048⟩
def lmin_s08_422 : LagrangeMinCert := ⟨(7700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14874929⟩
def lmin_s08_423 : LagrangeMinCert := ⟨(7800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15035524⟩
def lmin_s08_424 : LagrangeMinCert := ⟨(7900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15197853⟩
def lmin_s08_425 : LagrangeMinCert := ⟨(8000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15361934⟩
def lmin_s08_426 : LagrangeMinCert := ⟨(8200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15695427⟩
def lmin_s08_427 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s08_428 : LagrangeMinCert := ⟨(8400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16036157⟩
def lmin_s08_429 : LagrangeMinCert := ⟨(8500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16209285⟩
def lmin_s08_430 : LagrangeMinCert := ⟨(8600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16384282⟩
def lmin_s08_431 : LagrangeMinCert := ⟨(8700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16561167⟩
def lmin_s08_432 : LagrangeMinCert := ⟨(8800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16739961⟩
def lmin_s08_433 : LagrangeMinCert := ⟨(8900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16920684⟩
def lmin_s08_434 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s08_435 : LagrangeMinCert := ⟨(9100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17288003⟩
def lmin_s08_436 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s08_437 : LagrangeMinCert := ⟨(9300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17663291⟩
def lmin_s08_438 : LagrangeMinCert := ⟨(9500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18356430⟩
def lmin_s08_439 : LagrangeMinCert := ⟨(9600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18513963⟩
def lmin_s08_440 : LagrangeMinCert := ⟨(9800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18833096⟩
def lmin_s08_441 : LagrangeMinCert := ⟨(9900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18994720⟩
def lmin_s08_442 : LagrangeMinCert := ⟨(10000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 19157729⟩
def lmin_s08_443 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s08_444 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s08_445 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s08_446 : LagrangeMinCert := ⟨(14000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 26456926⟩
def lmin_s08_447 : LagrangeMinCert := ⟨(15000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 28305209⟩
def lmin_s08_448 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s08_449 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s08_450 : LagrangeMinCert := ⟨(18000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 33869477⟩
def lmin_s08_451 : LagrangeMinCert := ⟨(19000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 35712112⟩
def lmin_s08_452 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s08_453 : LagrangeMinCert := ⟨(21000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 39689529⟩
def lmin_s08_454 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s08_455 : LagrangeMinCert := ⟨(23000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 43101709⟩
def lmin_s08_456 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s08_457 : LagrangeMinCert := ⟨(25000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 47699722⟩
def lmin_s08_458 : LagrangeMinCert := ⟨(26000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 49242651⟩
def lmin_s08_459 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s08_460 : LagrangeMinCert := ⟨(28000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 52479804⟩
def lmin_s08_461 : LagrangeMinCert := ⟨(29000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 54177302⟩
def lmin_s08_462 : LagrangeMinCert := ⟨(30000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 55929684⟩
def lmin_s08_463 : LagrangeMinCert := ⟨(31000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 57738724⟩
def lmin_s08_464 : LagrangeMinCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 60996854⟩
def lmin_s08_465 : LagrangeMinCert := ⟨(34000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 64041900⟩
def lmin_s08_466 : LagrangeMinCert := ⟨(35000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 65620947⟩
def lmin_s08_467 : LagrangeMinCert := ⟨(36000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 67238914⟩
def lmin_s08_468 : LagrangeMinCert := ⟨(37000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 68896761⟩
def lmin_s08_469 : LagrangeMinCert := ⟨(38000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 70595469⟩
def lmin_s08_470 : LagrangeMinCert := ⟨(39000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 72336044⟩
def lmin_s08_471 : LagrangeMinCert := ⟨(40000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 74119515⟩
def lmin_s08_472 : LagrangeMinCert := ⟨(41000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 75946939⟩
def lmin_s08_473 : LagrangeMinCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 79672826⟩
def lmin_s08_474 : LagrangeMinCert := ⟨(43000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 81157288⟩
def lmin_s08_475 : LagrangeMinCert := ⟨(44000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 82669402⟩
def lmin_s08_476 : LagrangeMinCert := ⟨(45000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 84209681⟩
def lmin_s08_477 : LagrangeMinCert := ⟨(46000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 85778650⟩
def lmin_s08_478 : LagrangeMinCert := ⟨(47000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 87376843⟩
def lmin_s08_479 : LagrangeMinCert := ⟨(48000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 89004803⟩
def lmin_s08_480 : LagrangeMinCert := ⟨(49000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 90663083⟩
def lmin_s08_481 : LagrangeMinCert := ⟨(50000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 92352248⟩
def lmin_s08_482 : LagrangeMinCert := ⟨(51000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 94072872⟩
def lmin_s08_483 : LagrangeMinCert := ⟨(52000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 95825540⟩
def lmin_s08_484 : LagrangeMinCert := ⟨(53000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 97610847⟩
def lmin_s08_485 : LagrangeMinCert := ⟨(54000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 99429401⟩
def lmin_s08_486 : LagrangeMinCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 104065238⟩
def lmin_s08_487 : LagrangeMinCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 105516480⟩
def lmin_s08_488 : LagrangeMinCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 106987956⟩
def lmin_s08_489 : LagrangeMinCert := ⟨(58000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 108479947⟩
def lmin_s08_490 : LagrangeMinCert := ⟨(59000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 109992740⟩
def lmin_s08_491 : LagrangeMinCert := ⟨(61000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 113081889⟩
def lmin_s08_492 : LagrangeMinCert := ⟨(62000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 114658838⟩
def lmin_s08_493 : LagrangeMinCert := ⟨(63000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 116257771⟩
def lmin_s08_494 : LagrangeMinCert := ⟨(64000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 117878993⟩
def lmin_s08_495 : LagrangeMinCert := ⟨(65000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 119522816⟩
def lmin_s08_496 : LagrangeMinCert := ⟨(66000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 121189554⟩
def lmin_s08_497 : LagrangeMinCert := ⟨(67000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 122879525⟩
def lmin_s08_498 : LagrangeMinCert := ⟨(69000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 126330467⟩
def lmin_s08_499 : LagrangeMinCert := ⟨(70000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 128092098⟩
def lmin_s08_500 : LagrangeMinCert := ⟨(71000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 129878283⟩
def lmin_s08_501 : LagrangeMinCert := ⟨(73000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 133525688⟩
def lmin_s08_502 : LagrangeMinCert := ⟨(74000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 139031800⟩
def lmin_s08_503 : LagrangeMinCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 140467903⟩
def lmin_s08_504 : LagrangeMinCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 141918835⟩
def lmin_s08_505 : LagrangeMinCert := ⟨(77000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 143384752⟩
def lmin_s08_506 : LagrangeMinCert := ⟨(79000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 146362154⟩
def lmin_s08_507 : LagrangeMinCert := ⟨(80000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 147873954⟩
def lmin_s08_508 : LagrangeMinCert := ⟨(81000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 149401366⟩
def lmin_s08_509 : LagrangeMinCert := ⟨(84000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 154078886⟩
def lmin_s08_510 : LagrangeMinCert := ⟨(85000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 155670369⟩
def lmin_s08_511 : LagrangeMinCert := ⟨(87000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 158902803⟩
def lmin_s08_512 : LagrangeMinCert := ⟨(88000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 160544095⟩
def lmin_s08_513 : LagrangeMinCert := ⟨(89000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 162202334⟩
def lmin_s08_514 : LagrangeMinCert := ⟨(90000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 163877694⟩
def lmin_s08_515 : LagrangeMinCert := ⟨(91000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 165570351⟩
def lmin_s08_516 : LagrangeMinCert := ⟨(92000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 167280485⟩
def lmin_s08_517 : LagrangeMinCert := ⟨(95000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 172517553⟩
def lmin_s08_518 : LagrangeMinCert := ⟨(96000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 174299411⟩
def lmin_s08_519 : LagrangeMinCert := ⟨(97000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 176099665⟩
def lmin_s08_520 : LagrangeMinCert := ⟨(98000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 177918504⟩
def lmin_s08_521 : LagrangeMinCert := ⟨(99000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 185340535⟩
def lmin_s08_522 : LagrangeMinCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 186742455⟩
def lmin_s08_523 : LagrangeMinCert := ⟨(110000000 : ℚ), (1001 : ℚ) / 10000, (501 : ℚ) / 5000, 4, (1 : ℚ) / 268300490⟩
def lmin_s08_524 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s08_525 : LagrangeMinCert := ⟨(130000000 : ℚ), (49 : ℚ) / 500, (981 : ℚ) / 10000, 4, (1 : ℚ) / 317632941⟩
def lmin_s08_526 : LagrangeMinCert := ⟨(140000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 342323935⟩
def lmin_s08_527 : LagrangeMinCert := ⟨(150000000 : ℚ), (481 : ℚ) / 5000, (963 : ℚ) / 10000, 4, (1 : ℚ) / 367038338⟩
def lmin_s08_528 : LagrangeMinCert := ⟨(160000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 391752284⟩
def lmin_s08_529 : LagrangeMinCert := ⟨(170000000 : ℚ), (947 : ℚ) / 10000, (237 : ℚ) / 2500, 4, (1 : ℚ) / 416493302⟩
def lmin_s08_530 : LagrangeMinCert := ⟨(180000000 : ℚ), (47 : ℚ) / 500, (941 : ℚ) / 10000, 4, (1 : ℚ) / 441244879⟩
def lmin_s08_531 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s08_532 : LagrangeMinCert := ⟨(200000000 : ℚ), (58 : ℚ) / 625, (929 : ℚ) / 10000, 4, (1 : ℚ) / 490764903⟩
def lmin_s08_533 : LagrangeMinCert := ⟨(210000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 515550463⟩
def lmin_s08_534 : LagrangeMinCert := ⟨(220000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 540332998⟩
def lmin_s08_535 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s08_536 : LagrangeMinCert := ⟨(240000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 589938856⟩
def lmin_s08_537 : LagrangeMinCert := ⟨(250000000 : ℚ), (451 : ℚ) / 5000, (903 : ℚ) / 10000, 4, (1 : ℚ) / 614760301⟩
def lmin_s08_538 : LagrangeMinCert := ⟨(260000000 : ℚ), (449 : ℚ) / 5000, (899 : ℚ) / 10000, 4, (1 : ℚ) / 639577451⟩
def lmin_s08_539 : LagrangeMinCert := ⟨(270000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 664424751⟩
def lmin_s08_540 : LagrangeMinCert := ⟨(280000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 689259934⟩
def lmin_s08_541 : LagrangeMinCert := ⟨(290000000 : ℚ), (177 : ℚ) / 2000, (443 : ℚ) / 5000, 4, (1 : ℚ) / 714108466⟩
def lmin_s08_542 : LagrangeMinCert := ⟨(300000000 : ℚ), (441 : ℚ) / 5000, (883 : ℚ) / 10000, 4, (1 : ℚ) / 738944770⟩
def lmin_s08_543 : LagrangeMinCert := ⟨(310000000 : ℚ), (439 : ℚ) / 5000, (879 : ℚ) / 10000, 4, (1 : ℚ) / 763806217⟩
def lmin_s08_544 : LagrangeMinCert := ⟨(320000000 : ℚ), (437 : ℚ) / 5000, (7 : ℚ) / 80, 4, (1 : ℚ) / 788688211⟩
def lmin_s08_545 : LagrangeMinCert := ⟨(330000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 813543949⟩
def lmin_s08_546 : LagrangeMinCert := ⟨(340000000 : ℚ), (217 : ℚ) / 2500, (869 : ℚ) / 10000, 4, (1 : ℚ) / 838415692⟩
def lmin_s08_547 : LagrangeMinCert := ⟨(350000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 863297510⟩
def lmin_s08_548 : LagrangeMinCert := ⟨(360000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 888212519⟩
def lmin_s08_549 : LagrangeMinCert := ⟨(370000000 : ℚ), (429 : ℚ) / 5000, (859 : ℚ) / 10000, 4, (1 : ℚ) / 913107501⟩
def lmin_s08_550 : LagrangeMinCert := ⟨(390000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 962879106⟩
def lmin_s08_551 : LagrangeMinCert := ⟨(400000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 987794007⟩
def lmin_s08_552 : LagrangeMinCert := ⟨(410000000 : ℚ), (847 : ℚ) / 10000, (53 : ℚ) / 625, 4, (1 : ℚ) / 1012725825⟩
def lmin_s08_553 : LagrangeMinCert := ⟨(420000000 : ℚ), (169 : ℚ) / 2000, (423 : ℚ) / 5000, 4, (1 : ℚ) / 1037615839⟩
def lmin_s08_554 : LagrangeMinCert := ⟨(430000000 : ℚ), (421 : ℚ) / 5000, (843 : ℚ) / 10000, 4, (1 : ℚ) / 1062558518⟩
def lmin_s08_555 : LagrangeMinCert := ⟨(440000000 : ℚ), (21 : ℚ) / 250, (841 : ℚ) / 10000, 4, (1 : ℚ) / 1087462921⟩
def lmin_s08_556 : LagrangeMinCert := ⟨(450000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 1112389146⟩
def lmin_s08_557 : LagrangeMinCert := ⟨(460000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 1137338079⟩
def lmin_s08_558 : LagrangeMinCert := ⟨(470000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 1162263489⟩
def lmin_s08_559 : LagrangeMinCert := ⟨(480000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 1187200179⟩
def lmin_s08_560 : LagrangeMinCert := ⟨(490000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 1212144872⟩
def lmin_s08_561 : LagrangeMinCert := ⟨(510000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 1262076763⟩
def lmin_s08_562 : LagrangeMinCert := ⟨(520000000 : ℚ), (411 : ℚ) / 5000, (823 : ℚ) / 10000, 4, (1 : ℚ) / 1287031095⟩
def lmin_s08_563 : LagrangeMinCert := ⟨(530000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 1311992628⟩
def lmin_s08_564 : LagrangeMinCert := ⟨(540000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 1336961754⟩
def lmin_s08_565 : LagrangeMinCert := ⟨(550000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 1361886993⟩
def lmin_s08_566 : LagrangeMinCert := ⟨(560000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 1386855189⟩
def lmin_s08_567 : LagrangeMinCert := ⟨(570000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 1411830278⟩
def lmin_s08_568 : LagrangeMinCert := ⟨(590000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 1461813141⟩
def lmin_s08_569 : LagrangeMinCert := ⟨(610000000 : ℚ), (403 : ℚ) / 5000, (807 : ℚ) / 10000, 4, (1 : ℚ) / 1511749750⟩
def lmin_s08_570 : LagrangeMinCert := ⟨(620000000 : ℚ), (201 : ℚ) / 2500, (161 : ℚ) / 2000, 4, (1 : ℚ) / 1536760290⟩
def lmin_s08_571 : LagrangeMinCert := ⟨(630000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 1561719141⟩
def lmin_s08_572 : LagrangeMinCert := ⟨(640000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 1586724525⟩
def lmin_s08_573 : LagrangeMinCert := ⟨(650000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 1611762739⟩
def lmin_s08_574 : LagrangeMinCert := ⟨(680000000 : ℚ), (159 : ℚ) / 2000, (199 : ℚ) / 2500, 4, (1 : ℚ) / 1686712655⟩
def lmin_s08_575 : LagrangeMinCert := ⟨(690000000 : ℚ), (793 : ℚ) / 10000, (397 : ℚ) / 5000, 4, (1 : ℚ) / 1711769777⟩
def lmin_s08_576 : LagrangeMinCert := ⟨(710000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 1761726847⟩
def lmin_s08_577 : LagrangeMinCert := ⟨(720000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 1786769325⟩
def lmin_s08_578 : LagrangeMinCert := ⟨(730000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 1811757159⟩
def lmin_s08_579 : LagrangeMinCert := ⟨(740000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 1836837978⟩
def lmin_s08_580 : LagrangeMinCert := ⟨(760000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 1886814212⟩
def lmin_s08_581 : LagrangeMinCert := ⟨(780000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 1936899706⟩
def lmin_s08_582 : LagrangeMinCert := ⟨(810000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 2011948818⟩
def lmin_s08_583 : LagrangeMinCert := ⟨(820000000 : ℚ), (97 : ℚ) / 1250, (777 : ℚ) / 10000, 4, (1 : ℚ) / 2037036750⟩
def lmin_s08_584 : LagrangeMinCert := ⟨(830000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 2062048098⟩
def lmin_s08_585 : LagrangeMinCert := ⟨(840000000 : ℚ), (387 : ℚ) / 5000, (31 : ℚ) / 400, 4, (1 : ℚ) / 2087069644⟩
def lmin_s08_586 : LagrangeMinCert := ⟨(850000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 2112099908⟩
def lmin_s08_587 : LagrangeMinCert := ⟨(870000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 2162181244⟩
def lmin_s08_588 : LagrangeMinCert := ⟨(880000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 2187304638⟩
def lmin_s08_589 : LagrangeMinCert := ⟨(900000000 : ℚ), (767 : ℚ) / 10000, (48 : ℚ) / 625, 4, (1 : ℚ) / 2237371583⟩
def lmin_s08_590 : LagrangeMinCert := ⟨(910000000 : ℚ), (383 : ℚ) / 5000, (767 : ℚ) / 10000, 4, (1 : ℚ) / 2262412867⟩
def lmin_s08_591 : LagrangeMinCert := ⟨(920000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 2287458500⟩
def lmin_s08_592 : LagrangeMinCert := ⟨(930000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 2312507976⟩
def lmin_s08_593 : LagrangeMinCert := ⟨(960000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 2387676074⟩
def lmin_s08_594 : LagrangeMinCert := ⟨(970000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 2412738079⟩
def lmin_s08_595 : LagrangeMinCert := ⟨(990000000 : ℚ), (379 : ℚ) / 5000, (759 : ℚ) / 10000, 4, (1 : ℚ) / 2462871132⟩
def lmin_s08_596 : LagrangeMinCert := ⟨(1000000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 2487942582⟩
def lmin_s08_597 : LagrangeMinCert := ⟨(1100000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 2738683982⟩
def lmin_s08_598 : LagrangeMinCert := ⟨(1200000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 2989554589⟩
def lmin_s08_599 : LagrangeMinCert := ⟨(1300000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 3240686651⟩
def lmin_s08_600 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s08_601 : LagrangeMinCert := ⟨(1500000000 : ℚ), (719 : ℚ) / 10000, (9 : ℚ) / 125, 4, (1 : ℚ) / 3743046009⟩
def lmin_s08_602 : LagrangeMinCert := ⟨(1600000000 : ℚ), (713 : ℚ) / 10000, (357 : ℚ) / 5000, 4, (1 : ℚ) / 3994457653⟩
def lmin_s08_603 : LagrangeMinCert := ⟨(1700000000 : ℚ), (177 : ℚ) / 2500, (709 : ℚ) / 10000, 4, (1 : ℚ) / 4245752877⟩
def lmin_s08_604 : LagrangeMinCert := ⟨(1800000000 : ℚ), (703 : ℚ) / 10000, (44 : ℚ) / 625, 4, (1 : ℚ) / 4497253320⟩
def lmin_s08_605 : LagrangeMinCert := ⟨(1900000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 4748910440⟩
def lmin_s08_606 : LagrangeMinCert := ⟨(2000000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 5000489799⟩
def lmin_s08_607 : LagrangeMinCert := ⟨(2100000000 : ℚ), (689 : ℚ) / 10000, (69 : ℚ) / 1000, 4, (1 : ℚ) / 5252443533⟩
def lmin_s08_608 : LagrangeMinCert := ⟨(2200000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 5504243356⟩
def lmin_s08_609 : LagrangeMinCert := ⟨(2300000000 : ℚ), (341 : ℚ) / 5000, (683 : ℚ) / 10000, 4, (1 : ℚ) / 5755911234⟩
def lmin_s08_610 : LagrangeMinCert := ⟨(2400000000 : ℚ), (339 : ℚ) / 5000, (679 : ℚ) / 10000, 4, (1 : ℚ) / 6007865731⟩
def lmin_s08_611 : LagrangeMinCert := ⟨(2500000000 : ℚ), (337 : ℚ) / 5000, (27 : ℚ) / 400, 4, (1 : ℚ) / 6260085807⟩
def lmin_s08_612 : LagrangeMinCert := ⟨(2600000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 6511955379⟩
def lmin_s08_613 : LagrangeMinCert := ⟨(2700000000 : ℚ), (167 : ℚ) / 2500, (669 : ℚ) / 10000, 4, (1 : ℚ) / 6763987960⟩
def lmin_s08_614 : LagrangeMinCert := ⟨(2800000000 : ℚ), (133 : ℚ) / 2000, (333 : ℚ) / 5000, 4, (1 : ℚ) / 7016116983⟩
def lmin_s08_615 : LagrangeMinCert := ⟨(2900000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 7268320930⟩
def lmin_s08_616 : LagrangeMinCert := ⟨(3000000000 : ℚ), (659 : ℚ) / 10000, (33 : ℚ) / 500, 4, (1 : ℚ) / 7520622189⟩
def lmin_s08_617 : LagrangeMinCert := ⟨(3100000000 : ℚ), (41 : ℚ) / 625, (657 : ℚ) / 10000, 4, (1 : ℚ) / 7773085698⟩
def lmin_s08_618 : LagrangeMinCert := ⟨(3200000000 : ℚ), (327 : ℚ) / 5000, (131 : ℚ) / 2000, 4, (1 : ℚ) / 8025117572⟩
def lmin_s08_619 : LagrangeMinCert := ⟨(3300000000 : ℚ), (651 : ℚ) / 10000, (163 : ℚ) / 2500, 4, (1 : ℚ) / 8277662617⟩
def lmin_s08_620 : LagrangeMinCert := ⟨(3400000000 : ℚ), (649 : ℚ) / 10000, (13 : ℚ) / 200, 4, (1 : ℚ) / 8529875516⟩
def lmin_s08_621 : LagrangeMinCert := ⟨(3500000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 8782666564⟩
def lmin_s08_622 : LagrangeMinCert := ⟨(3600000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 9034910363⟩
def lmin_s08_623 : LagrangeMinCert := ⟨(3700000000 : ℚ), (321 : ℚ) / 5000, (643 : ℚ) / 10000, 4, (1 : ℚ) / 9287313615⟩
def lmin_s08_624 : LagrangeMinCert := ⟨(3800000000 : ℚ), (8 : ℚ) / 125, (641 : ℚ) / 10000, 4, (1 : ℚ) / 9539819784⟩
def lmin_s08_625 : LagrangeMinCert := ⟨(3900000000 : ℚ), (319 : ℚ) / 5000, (639 : ℚ) / 10000, 4, (1 : ℚ) / 9792388075⟩
def lmin_s08_626 : LagrangeMinCert := ⟨(4000000000 : ℚ), (159 : ℚ) / 2500, (637 : ℚ) / 10000, 4, (1 : ℚ) / 10044993250⟩
def lmin_s08_627 : LagrangeMinCert := ⟨(4100000000 : ℚ), (317 : ℚ) / 5000, (127 : ℚ) / 2000, 4, (1 : ℚ) / 10297625393⟩
def lmin_s08_628 : LagrangeMinCert := ⟨(4200000000 : ℚ), (79 : ℚ) / 1250, (633 : ℚ) / 10000, 4, (1 : ℚ) / 10550289630⟩
def lmin_s08_629 : LagrangeMinCert := ⟨(4300000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 10803005814⟩
def lmin_s08_630 : LagrangeMinCert := ⟨(4400000000 : ℚ), (157 : ℚ) / 2500, (629 : ℚ) / 10000, 4, (1 : ℚ) / 11055808183⟩
def lmin_s08_631 : LagrangeMinCert := ⟨(4500000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 11308744993⟩
def lmin_s08_632 : LagrangeMinCert := ⟨(4600000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 11561878133⟩
def lmin_s08_633 : LagrangeMinCert := ⟨(4700000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 11814044246⟩
def lmin_s08_634 : LagrangeMinCert := ⟨(4800000000 : ℚ), (621 : ℚ) / 10000, (311 : ℚ) / 5000, 4, (1 : ℚ) / 12067090038⟩
def lmin_s08_635 : LagrangeMinCert := ⟨(4900000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 12320484276⟩
def lmin_s08_636 : LagrangeMinCert := ⟨(5000000000 : ℚ), (309 : ℚ) / 5000, (619 : ℚ) / 10000, 4, (1 : ℚ) / 12572670195⟩
def lmin_s08_637 : LagrangeMinCert := ⟨(5200000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 13078463504⟩
def lmin_s08_638 : LagrangeMinCert := ⟨(5300000000 : ℚ), (613 : ℚ) / 10000, (307 : ℚ) / 5000, 4, (1 : ℚ) / 13332013945⟩
def lmin_s08_639 : LagrangeMinCert := ⟨(5500000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 13837294462⟩
def lmin_s08_640 : LagrangeMinCert := ⟨(5600000000 : ℚ), (609 : ℚ) / 10000, (61 : ℚ) / 1000, 4, (1 : ℚ) / 14090635738⟩
def lmin_s08_641 : LagrangeMinCert := ⟨(5800000000 : ℚ), (303 : ℚ) / 5000, (607 : ℚ) / 10000, 4, (1 : ℚ) / 14597260888⟩
def lmin_s08_642 : LagrangeMinCert := ⟨(6100000000 : ℚ), (603 : ℚ) / 10000, (151 : ℚ) / 2500, 4, (1 : ℚ) / 15355626763⟩
def lmin_s08_643 : LagrangeMinCert := ⟨(6200000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 15609546809⟩
def lmin_s08_644 : LagrangeMinCert := ⟨(6300000000 : ℚ), (3 : ℚ) / 50, (601 : ℚ) / 10000, 4, (1 : ℚ) / 15862316001⟩
def lmin_s08_645 : LagrangeMinCert := ⟨(7100000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 17888162599⟩
def lmin_s08_646 : LagrangeMinCert := ⟨(7200000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 18141385575⟩
def lmin_s08_647 : LagrangeMinCert := ⟨(7300000000 : ℚ), (589 : ℚ) / 10000, (59 : ℚ) / 1000, 4, (1 : ℚ) / 18394653703⟩
def lmin_s08_648 : LagrangeMinCert := ⟨(7400000000 : ℚ), (147 : ℚ) / 2500, (589 : ℚ) / 10000, 4, (1 : ℚ) / 18647963420⟩
def lmin_s08_649 : LagrangeMinCert := ⟨(8000000000 : ℚ), (291 : ℚ) / 5000, (583 : ℚ) / 10000, 4, (1 : ℚ) / 20168792845⟩
def lmin_s08_650 : LagrangeMinCert := ⟨(8100000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 20422490985⟩
def lmin_s08_651 : LagrangeMinCert := ⟨(8200000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 20674608487⟩
def lmin_s08_652 : LagrangeMinCert := ⟨(8300000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 20928045852⟩
def lmin_s08_653 : LagrangeMinCert := ⟨(8400000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 21181555120⟩
def lmin_s08_654 : LagrangeMinCert := ⟨(8500000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 21435156581⟩
def lmin_s08_655 : LagrangeMinCert := ⟨(8600000000 : ℚ), (577 : ℚ) / 10000, (289 : ℚ) / 5000, 4, (1 : ℚ) / 21688872612⟩
def lmin_s08_656 : LagrangeMinCert := ⟨(9100000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 22956301940⟩
def lmin_s08_657 : LagrangeMinCert := ⟨(10000000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 25239204787⟩
def lmin_s08_658 : LagrangeMinCert := ⟨(11000000000 : ℚ), (559 : ℚ) / 10000, (7 : ℚ) / 125, 4, (1 : ℚ) / 27777128150⟩
def lmin_s08_659 : LagrangeMinCert := ⟨(12000000000 : ℚ), (553 : ℚ) / 10000, (277 : ℚ) / 5000, 4, (1 : ℚ) / 30314615115⟩
def lmin_s08_660 : LagrangeMinCert := ⟨(13000000000 : ℚ), (137 : ℚ) / 2500, (549 : ℚ) / 10000, 4, (1 : ℚ) / 32851631410⟩
def lmin_s08_661 : LagrangeMinCert := ⟨(14000000000 : ℚ), (543 : ℚ) / 10000, (34 : ℚ) / 625, 4, (1 : ℚ) / 35390835618⟩
def lmin_s08_662 : LagrangeMinCert := ⟨(15000000000 : ℚ), (269 : ℚ) / 5000, (539 : ℚ) / 10000, 4, (1 : ℚ) / 37931352379⟩
def lmin_s08_663 : LagrangeMinCert := ⟨(16000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 40471298618⟩
def lmin_s08_664 : LagrangeMinCert := ⟨(17000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 43012403291⟩
def lmin_s08_665 : LagrangeMinCert := ⟨(18000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 45554146525⟩
def lmin_s08_666 : LagrangeMinCert := ⟨(19000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 48098054384⟩
def lmin_s08_667 : LagrangeMinCert := ⟨(22000000000 : ℚ), (513 : ℚ) / 10000, (257 : ℚ) / 5000, 4, (1 : ℚ) / 55724963402⟩
def lmin_s08_668 : LagrangeMinCert := ⟨(23000000000 : ℚ), (51 : ℚ) / 1000, (511 : ℚ) / 10000, 4, (1 : ℚ) / 58268886328⟩
def lmin_s08_669 : LagrangeMinCert := ⟨(24000000000 : ℚ), (507 : ℚ) / 10000, (127 : ℚ) / 2500, 4, (1 : ℚ) / 60814233701⟩
def lmin_s08_670 : LagrangeMinCert := ⟨(25000000000 : ℚ), (63 : ℚ) / 1250, (101 : ℚ) / 2000, 4, (1 : ℚ) / 63362759535⟩
def lmin_s08_671 : LagrangeMinCert := ⟨(27000000000 : ℚ), (1 : ℚ) / 20, (501 : ℚ) / 10000, 4, (1 : ℚ) / 68446885944⟩
def lmin_s08_672 : LagrangeMinCert := ⟨(28000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 70996549907⟩
def lmin_s08_673 : LagrangeMinCert := ⟨(30000000000 : ℚ), (493 : ℚ) / 10000, (247 : ℚ) / 5000, 4, (1 : ℚ) / 76085090758⟩
def lmin_s08_674 : LagrangeMinCert := ⟨(31000000000 : ℚ), (491 : ℚ) / 10000, (123 : ℚ) / 2500, 4, (1 : ℚ) / 78630982057⟩
def lmin_s08_675 : LagrangeMinCert := ⟨(32000000000 : ℚ), (489 : ℚ) / 10000, (49 : ℚ) / 1000, 4, (1 : ℚ) / 81177678234⟩
def lmin_s08_676 : LagrangeMinCert := ⟨(33000000000 : ℚ), (487 : ℚ) / 10000, (61 : ℚ) / 1250, 4, (1 : ℚ) / 83725381244⟩
def lmin_s08_677 : LagrangeMinCert := ⟨(34000000000 : ℚ), (97 : ℚ) / 2000, (243 : ℚ) / 5000, 4, (1 : ℚ) / 86274609299⟩
def lmin_s08_678 : LagrangeMinCert := ⟨(35000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 88816320468⟩
def lmin_s08_679 : LagrangeMinCert := ⟨(36000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 91363888120⟩
def lmin_s08_680 : LagrangeMinCert := ⟨(37000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 93914501320⟩
def lmin_s08_681 : LagrangeMinCert := ⟨(38000000000 : ℚ), (479 : ℚ) / 10000, (6 : ℚ) / 125, 4, (1 : ℚ) / 96458375507⟩
def lmin_s08_682 : LagrangeMinCert := ⟨(39000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 99007887799⟩
def lmin_s08_683 : LagrangeMinCert := ⟨(40000000000 : ℚ), (19 : ℚ) / 400, (119 : ℚ) / 2500, 4, (1 : ℚ) / 101564144010⟩
def lmin_s08_684 : LagrangeMinCert := ⟨(41000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 104104047201⟩
def lmin_s08_685 : LagrangeMinCert := ⟨(42000000000 : ℚ), (473 : ℚ) / 10000, (237 : ℚ) / 5000, 4, (1 : ℚ) / 106650323451⟩
def lmin_s08_686 : LagrangeMinCert := ⟨(43000000000 : ℚ), (471 : ℚ) / 10000, (59 : ℚ) / 1250, 4, (1 : ℚ) / 109203146628⟩
def lmin_s08_687 : LagrangeMinCert := ⟨(44000000000 : ℚ), (47 : ℚ) / 1000, (471 : ℚ) / 10000, 4, (1 : ℚ) / 111747700477⟩
def lmin_s08_688 : LagrangeMinCert := ⟨(46000000000 : ℚ), (467 : ℚ) / 10000, (117 : ℚ) / 2500, 4, (1 : ℚ) / 116849922665⟩
def lmin_s08_689 : LagrangeMinCert := ⟨(47000000000 : ℚ), (233 : ℚ) / 5000, (467 : ℚ) / 10000, 4, (1 : ℚ) / 119395190909⟩
def lmin_s08_690 : LagrangeMinCert := ⟨(49000000000 : ℚ), (463 : ℚ) / 10000, (29 : ℚ) / 625, 4, (1 : ℚ) / 124505354677⟩
def lmin_s08_691 : LagrangeMinCert := ⟨(53000000000 : ℚ), (459 : ℚ) / 10000, (23 : ℚ) / 500, 4, (1 : ℚ) / 134692106944⟩
def lmin_s08_692 : LagrangeMinCert := ⟨(56000000000 : ℚ), (57 : ℚ) / 1250, (457 : ℚ) / 10000, 4, (1 : ℚ) / 142340601301⟩
def lmin_s08_693 : LagrangeMinCert := ⟨(57000000000 : ℚ), (91 : ℚ) / 2000, (57 : ℚ) / 1250, 4, (1 : ℚ) / 144890722462⟩
def lmin_s08_694 : LagrangeMinCert := ⟨(59000000000 : ℚ), (453 : ℚ) / 10000, (227 : ℚ) / 5000, 4, (1 : ℚ) / 149991593723⟩
def lmin_s08_695 : LagrangeMinCert := ⟨(63000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 160198029317⟩
def lmin_s08_696 : LagrangeMinCert := ⟨(68000000000 : ℚ), (89 : ℚ) / 2000, (223 : ℚ) / 5000, 4, (1 : ℚ) / 172949306870⟩
def lmin_s08_697 : LagrangeMinCert := ⟨(70000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 178058710787⟩
def lmin_s08_698 : LagrangeMinCert := ⟨(71000000000 : ℚ), (221 : ℚ) / 5000, (443 : ℚ) / 10000, 4, (1 : ℚ) / 180617651726⟩
def lmin_s08_699 : LagrangeMinCert := ⟨(80000000000 : ℚ), (109 : ℚ) / 2500, (437 : ℚ) / 10000, 4, (1 : ℚ) / 203569843803⟩
def lmin_s08_700 : LagrangeMinCert := ⟨(84000000000 : ℚ), (433 : ℚ) / 10000, (217 : ℚ) / 5000, 4, (1 : ℚ) / 213785539205⟩
def lmin_s08_701 : LagrangeMinCert := ⟨(85000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 216354180599⟩
def lmin_s08_702 : LagrangeMinCert := ⟨(86000000000 : ℚ), (27 : ℚ) / 625, (433 : ℚ) / 10000, 4, (1 : ℚ) / 218884299475⟩
def lmin_s08_703 : LagrangeMinCert := ⟨(87000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 221446622128⟩
def lmin_s08_704 : LagrangeMinCert := ⟨(90000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 229112950436⟩
def lmin_s08_705 : LagrangeMinCert := ⟨(91000000000 : ℚ), (429 : ℚ) / 10000, (43 : ℚ) / 1000, 4, (1 : ℚ) / 231646922376⟩
def lmin_s08_706 : LagrangeMinCert := ⟨(94000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 239310326757⟩
def lmin_s08_707 : LagrangeMinCert := ⟨(96000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 244413215667⟩
def lmin_s08_708 : LagrangeMinCert := ⟨(98000000000 : ℚ), (17 : ℚ) / 400, (213 : ℚ) / 5000, 4, (1 : ℚ) / 249517861451⟩
def lmin_s08_709 : LagrangeMinCert := ⟨(100000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 254623655002⟩
def lmin_s08_710 : LagrangeMinCert := ⟨(110000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 280158087159⟩
def lmin_s08_711 : LagrangeMinCert := ⟨(120000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 305707203626⟩
def lmin_s08_712 : LagrangeMinCert := ⟨(130000000000 : ℚ), (41 : ℚ) / 1000, (411 : ℚ) / 10000, 4, (1 : ℚ) / 331243793960⟩
def lmin_s08_713 : LagrangeMinCert := ⟨(140000000000 : ℚ), (203 : ℚ) / 5000, (407 : ℚ) / 10000, 4, (1 : ℚ) / 356799708315⟩
def lmin_s08_714 : LagrangeMinCert := ⟨(150000000000 : ℚ), (403 : ℚ) / 10000, (101 : ℚ) / 2500, 4, (1 : ℚ) / 382332345033⟩
def lmin_s08_715 : LagrangeMinCert := ⟨(160000000000 : ℚ), (399 : ℚ) / 10000, (1 : ℚ) / 25, 4, (1 : ℚ) / 407923658904⟩
def lmin_s08_716 : LagrangeMinCert := ⟨(170000000000 : ℚ), (99 : ℚ) / 2500, (397 : ℚ) / 10000, 4, (1 : ℚ) / 433475607170⟩
def lmin_s08_717 : LagrangeMinCert := ⟨(180000000000 : ℚ), (393 : ℚ) / 10000, (197 : ℚ) / 5000, 4, (1 : ℚ) / 459056133751⟩
def lmin_s08_718 : LagrangeMinCert := ⟨(190000000000 : ℚ), (391 : ℚ) / 10000, (49 : ℚ) / 1250, 4, (1 : ℚ) / 484550505968⟩
def lmin_s08_719 : LagrangeMinCert := ⟨(200000000000 : ℚ), (97 : ℚ) / 2500, (389 : ℚ) / 10000, 4, (1 : ℚ) / 510151939248⟩
def lmin_s08_720 : LagrangeMinCert := ⟨(210000000000 : ℚ), (193 : ℚ) / 5000, (387 : ℚ) / 10000, 4, (1 : ℚ) / 535675167952⟩
def lmin_s08_721 : LagrangeMinCert := ⟨(220000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 561228066600⟩
def lmin_s08_722 : LagrangeMinCert := ⟨(230000000000 : ℚ), (191 : ℚ) / 5000, (383 : ℚ) / 10000, 4, (1 : ℚ) / 586792572747⟩
def lmin_s08_723 : LagrangeMinCert := ⟨(250000000000 : ℚ), (189 : ℚ) / 5000, (379 : ℚ) / 10000, 4, (1 : ℚ) / 637921654037⟩
def lmin_s08_724 : LagrangeMinCert := ⟨(260000000000 : ℚ), (47 : ℚ) / 1250, (377 : ℚ) / 10000, 4, (1 : ℚ) / 663487048355⟩
def lmin_s08_725 : LagrangeMinCert := ⟨(270000000000 : ℚ), (187 : ℚ) / 5000, (3 : ℚ) / 80, 4, (1 : ℚ) / 689065192150⟩
def lmin_s08_726 : LagrangeMinCert := ⟨(280000000000 : ℚ), (93 : ℚ) / 2500, (373 : ℚ) / 10000, 4, (1 : ℚ) / 714673508787⟩
def lmin_s08_727 : LagrangeMinCert := ⟨(290000000000 : ℚ), (371 : ℚ) / 10000, (93 : ℚ) / 2500, 4, (1 : ℚ) / 740192519376⟩
def lmin_s08_728 : LagrangeMinCert := ⟨(300000000000 : ℚ), (369 : ℚ) / 10000, (37 : ℚ) / 1000, 4, (1 : ℚ) / 765782429287⟩
def lmin_s08_729 : LagrangeMinCert := ⟨(320000000000 : ℚ), (183 : ℚ) / 5000, (367 : ℚ) / 10000, 4, (1 : ℚ) / 816928497445⟩
def lmin_s08_730 : LagrangeMinCert := ⟨(330000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 842476016838⟩
def lmin_s08_731 : LagrangeMinCert := ⟨(340000000000 : ℚ), (363 : ℚ) / 10000, (91 : ℚ) / 2500, 4, (1 : ℚ) / 868118061762⟩
def lmin_s08_732 : LagrangeMinCert := ⟨(360000000000 : ℚ), (361 : ℚ) / 10000, (181 : ℚ) / 5000, 4, (1 : ℚ) / 919195201814⟩
def lmin_s08_733 : LagrangeMinCert := ⟨(370000000000 : ℚ), (359 : ℚ) / 10000, (9 : ℚ) / 250, 4, (1 : ℚ) / 944894970024⟩
def lmin_s08_734 : LagrangeMinCert := ⟨(390000000000 : ℚ), (357 : ℚ) / 10000, (179 : ℚ) / 5000, 4, (1 : ℚ) / 995952423414⟩
def lmin_s08_735 : LagrangeMinCert := ⟨(400000000000 : ℚ), (89 : ℚ) / 2500, (357 : ℚ) / 10000, 4, (1 : ℚ) / 1021508607817⟩
def lmin_s08_736 : LagrangeMinCert := ⟨(410000000000 : ℚ), (71 : ℚ) / 2000, (89 : ℚ) / 2500, 4, (1 : ℚ) / 1047075340165⟩
def lmin_s08_737 : LagrangeMinCert := ⟨(420000000000 : ℚ), (177 : ℚ) / 5000, (71 : ℚ) / 2000, 4, (1 : ℚ) / 1072648295286⟩
def lmin_s08_738 : LagrangeMinCert := ⟨(430000000000 : ℚ), (353 : ℚ) / 10000, (177 : ℚ) / 5000, 4, (1 : ℚ) / 1098224330624⟩
def lmin_s08_739 : LagrangeMinCert := ⟨(450000000000 : ℚ), (351 : ℚ) / 10000, (22 : ℚ) / 625, 4, (1 : ℚ) / 1149378899276⟩
def lmin_s08_740 : LagrangeMinCert := ⟨(460000000000 : ℚ), (7 : ℚ) / 200, (351 : ℚ) / 10000, 4, (1 : ℚ) / 1174956922050⟩
def lmin_s08_741 : LagrangeMinCert := ⟨(470000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 1200536962903⟩
def lmin_s08_742 : LagrangeMinCert := ⟨(480000000000 : ℚ), (87 : ℚ) / 2500, (349 : ℚ) / 10000, 4, (1 : ℚ) / 1226121531467⟩
def lmin_s08_743 : LagrangeMinCert := ⟨(490000000000 : ℚ), (347 : ℚ) / 10000, (87 : ℚ) / 2500, 4, (1 : ℚ) / 1251714199938⟩
def lmin_s08_744 : LagrangeMinCert := ⟨(500000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 1277319576968⟩
def lmin_s08_745 : LagrangeMinCert := ⟨(510000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 1302943280736⟩
def lmin_s08_746 : LagrangeMinCert := ⟨(520000000000 : ℚ), (43 : ℚ) / 1250, (69 : ℚ) / 2000, 4, (1 : ℚ) / 1328591911523⟩
def lmin_s08_747 : LagrangeMinCert := ⟨(560000000000 : ℚ), (341 : ℚ) / 10000, (171 : ℚ) / 5000, 4, (1 : ℚ) / 1430838943794⟩
def lmin_s08_748 : LagrangeMinCert := ⟨(570000000000 : ℚ), (17 : ℚ) / 500, (341 : ℚ) / 10000, 4, (1 : ℚ) / 1456537163760⟩
def lmin_s08_749 : LagrangeMinCert := ⟨(610000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 1558951233083⟩
def lmin_s08_750 : LagrangeMinCert := ⟨(630000000000 : ℚ), (21 : ℚ) / 625, (337 : ℚ) / 10000, 4, (1 : ℚ) / 1609910461389⟩
def lmin_s08_751 : LagrangeMinCert := ⟨(670000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1712509651441⟩
def lmin_s08_752 : LagrangeMinCert := ⟨(680000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 1737749623154⟩
def lmin_s08_753 : LagrangeMinCert := ⟨(710000000000 : ℚ), (331 : ℚ) / 10000, (83 : ℚ) / 2500, 4, (1 : ℚ) / 1814569285246⟩
def lmin_s08_754 : LagrangeMinCert := ⟨(730000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 1865673060971⟩
def lmin_s08_755 : LagrangeMinCert := ⟨(740000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1891503985171⟩
def lmin_s08_756 : LagrangeMinCert := ⟨(750000000000 : ℚ), (329 : ℚ) / 10000, (33 : ℚ) / 1000, 4, (1 : ℚ) / 1916805804763⟩
def lmin_s08_757 : LagrangeMinCert := ⟨(760000000000 : ℚ), (41 : ℚ) / 1250, (329 : ℚ) / 10000, 4, (1 : ℚ) / 1942597561560⟩
def lmin_s08_758 : LagrangeMinCert := ⟨(770000000000 : ℚ), (41 : ℚ) / 1250, (329 : ℚ) / 10000, 4, (1 : ℚ) / 1967956040448⟩
def lmin_s08_759 : LagrangeMinCert := ⟨(780000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 1993719043837⟩
def lmin_s08_760 : LagrangeMinCert := ⟨(790000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 2019115288503⟩
def lmin_s08_761 : LagrangeMinCert := ⟨(800000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 2044862227092⟩
def lmin_s08_762 : LagrangeMinCert := ⟨(850000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 2172606488756⟩
def lmin_s08_763 : LagrangeMinCert := ⟨(870000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 2223775555483⟩
def lmin_s08_764 : LagrangeMinCert := ⟨(880000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 2249628276391⟩
def lmin_s08_765 : LagrangeMinCert := ⟨(890000000000 : ℚ), (161 : ℚ) / 5000, (323 : ℚ) / 10000, 4, (1 : ℚ) / 2274954704603⟩
def lmin_s08_766 : LagrangeMinCert := ⟨(900000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 2300886553482⟩
def lmin_s08_767 : LagrangeMinCert := ⟨(930000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2377379890097⟩
def lmin_s08_768 : LagrangeMinCert := ⟨(940000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 2402841140942⟩
def lmin_s08_769 : LagrangeMinCert := ⟨(980000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 2505240151730⟩
def lmin_s08_770 : LagrangeMinCert := ⟨(1000000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 2556529776710⟩
def lmin_s08_771 : LagrangeMinCert := ⟨(1100000000000 : ℚ), (313 : ℚ) / 10000, (157 : ℚ) / 5000, 4, (1 : ℚ) / 2812611921649⟩
def lmin_s08_772 : LagrangeMinCert := ⟨(1200000000000 : ℚ), (31 : ℚ) / 1000, (311 : ℚ) / 10000, 4, (1 : ℚ) / 3068046887602⟩
def lmin_s08_773 : LagrangeMinCert := ⟨(1300000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 3323797260735⟩
def lmin_s08_774 : LagrangeMinCert := ⟨(1400000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 3579702365804⟩
def lmin_s08_775 : LagrangeMinCert := ⟨(1500000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 3836049565714⟩
def lmin_s08_776 : LagrangeMinCert := ⟨(1600000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 4091233693415⟩
def lmin_s08_777 : LagrangeMinCert := ⟨(1700000000000 : ℚ), (297 : ℚ) / 10000, (149 : ℚ) / 5000, 4, (1 : ℚ) / 4346870503496⟩
def lmin_s08_778 : LagrangeMinCert := ⟨(1800000000000 : ℚ), (59 : ℚ) / 2000, (37 : ℚ) / 1250, 4, (1 : ℚ) / 4602640912277⟩
def lmin_s08_779 : LagrangeMinCert := ⟨(1900000000000 : ℚ), (293 : ℚ) / 10000, (147 : ℚ) / 5000, 4, (1 : ℚ) / 4858388788192⟩
def lmin_s08_780 : LagrangeMinCert := ⟨(2000000000000 : ℚ), (291 : ℚ) / 10000, (73 : ℚ) / 2500, 4, (1 : ℚ) / 5114116071507⟩
def lmin_s08_781 : LagrangeMinCert := ⟨(2100000000000 : ℚ), (289 : ℚ) / 10000, (29 : ℚ) / 1000, 4, (1 : ℚ) / 5369975834848⟩
def lmin_s08_782 : LagrangeMinCert := ⟨(2300000000000 : ℚ), (143 : ℚ) / 5000, (287 : ℚ) / 10000, 4, (1 : ℚ) / 5881274944237⟩
def lmin_s08_783 : LagrangeMinCert := ⟨(2400000000000 : ℚ), (71 : ℚ) / 2500, (57 : ℚ) / 2000, 4, (1 : ℚ) / 6137451840847⟩
def lmin_s08_784 : LagrangeMinCert := ⟨(2500000000000 : ℚ), (283 : ℚ) / 10000, (71 : ℚ) / 2500, 4, (1 : ℚ) / 6392663894915⟩
def lmin_s08_785 : LagrangeMinCert := ⟨(2600000000000 : ℚ), (281 : ℚ) / 10000, (141 : ℚ) / 5000, 4, (1 : ℚ) / 6649307233445⟩
def lmin_s08_786 : LagrangeMinCert := ⟨(2900000000000 : ℚ), (277 : ℚ) / 10000, (139 : ℚ) / 5000, 4, (1 : ℚ) / 7417123435115⟩
def lmin_s08_787 : LagrangeMinCert := ⟨(3000000000000 : ℚ), (69 : ℚ) / 2500, (277 : ℚ) / 10000, 4, (1 : ℚ) / 7672072554917⟩
def lmin_s08_788 : LagrangeMinCert := ⟨(3100000000000 : ℚ), (11 : ℚ) / 400, (69 : ℚ) / 2500, 4, (1 : ℚ) / 7927283855254⟩
def lmin_s08_789 : LagrangeMinCert := ⟨(3600000000000 : ℚ), (27 : ℚ) / 1000, (271 : ℚ) / 10000, 4, (1 : ℚ) / 9205070269275⟩
def lmin_s08_790 : LagrangeMinCert := ⟨(4200000000000 : ℚ), (53 : ℚ) / 2000, (133 : ℚ) / 5000, 4, (1 : ℚ) / 10738081971550⟩
def lmin_s08_791 : LagrangeMinCert := ⟨(4300000000000 : ℚ), (33 : ℚ) / 1250, (53 : ℚ) / 2000, 4, (1 : ℚ) / 10994175196669⟩
def lmin_s08_792 : LagrangeMinCert := ⟨(5000000000000 : ℚ), (259 : ℚ) / 10000, (13 : ℚ) / 500, 4, (1 : ℚ) / 12782967003622⟩
def lmin_s08_793 : LagrangeMinCert := ⟨(5100000000000 : ℚ), (129 : ℚ) / 5000, (259 : ℚ) / 10000, 4, (1 : ℚ) / 13041031972578⟩
def lmin_s08_794 : LagrangeMinCert := ⟨(7200000000000 : ℚ), (247 : ℚ) / 10000, (31 : ℚ) / 1250, 4, (1 : ℚ) / 18406539918424⟩
def lmin_s08_795 : LagrangeMinCert := ⟨(13000000000000 : ℚ), (23 : ℚ) / 1000, (231 : ℚ) / 10000, 4, (1 : ℚ) / 33198379238290⟩
def lmin_s08_796 : LagrangeMinCert := ⟨(14000000000000 : ℚ), (57 : ℚ) / 2500, (229 : ℚ) / 10000, 4, (1 : ℚ) / 35747792651251⟩
def lmin_s08_797 : LagrangeMinCert := ⟨(16000000000000 : ℚ), (14 : ℚ) / 625, (9 : ℚ) / 400, 4, (1 : ℚ) / 40846487404757⟩
def lmin_s08_798 : LagrangeMinCert := ⟨(19000000000000 : ℚ), (219 : ℚ) / 10000, (11 : ℚ) / 500, 4, (1 : ℚ) / 48494471047553⟩
def lmin_s08_799 : LagrangeMinCert := ⟨(21000000000000 : ℚ), (27 : ℚ) / 1250, (217 : ℚ) / 10000, 4, (1 : ℚ) / 53599160308980⟩
def lmin_s08_800 : LagrangeMinCert := ⟨(28000000000000 : ℚ), (209 : ℚ) / 10000, (21 : ℚ) / 1000, 4, (1 : ℚ) / 71401653499104⟩
def lmout_s08_0 : LagrangeMoutCert := ⟨(0 : ℚ), (51 : ℚ) / 64, (103 : ℚ) / 128, 1, (57050252665013607584529809145856 : ℚ) / 12375453605252259389115787506103515625⟩
def lmout_s08_1 : LagrangeMoutCert := ⟨(1 : ℚ) / 4, (99 : ℚ) / 128, (25 : ℚ) / 32, 2, (1 : ℚ) / 219807⟩
def lmout_s08_2 : LagrangeMoutCert := ⟨(1 : ℚ) / 2, (97 : ℚ) / 128, (49 : ℚ) / 64, 2, (1 : ℚ) / 223176⟩
def lmout_s08_3 : LagrangeMoutCert := ⟨(1 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 2, (1 : ℚ) / 228814⟩
def lmout_s08_4 : LagrangeMoutCert := ⟨(3 : ℚ) / 2, (23 : ℚ) / 32, (93 : ℚ) / 128, 2, (1 : ℚ) / 233601⟩
def lmout_s08_5 : LagrangeMoutCert := ⟨(2 : ℚ), (45 : ℚ) / 64, (91 : ℚ) / 128, 2, (1 : ℚ) / 237732⟩
def lmout_s08_6 : LagrangeMoutCert := ⟨(5 : ℚ) / 2, (89 : ℚ) / 128, (45 : ℚ) / 64, 2, (1 : ℚ) / 241578⟩
def lmout_s08_7 : LagrangeMoutCert := ⟨(3 : ℚ), (87 : ℚ) / 128, (11 : ℚ) / 16, 2, (1 : ℚ) / 244961⟩
def lmout_s08_8 : LagrangeMoutCert := ⟨(13 : ℚ) / 4, (87 : ℚ) / 128, (11 : ℚ) / 16, 2, (1 : ℚ) / 246627⟩
def lmout_s08_9 : LagrangeMoutCert := ⟨(4 : ℚ), (43 : ℚ) / 64, (87 : ℚ) / 128, 2, (1 : ℚ) / 251290⟩
def lmout_s08_10 : LagrangeMoutCert := ⟨(5 : ℚ), (21 : ℚ) / 32, (85 : ℚ) / 128, 2, (1 : ℚ) / 256761⟩
def lmout_s08_11 : LagrangeMoutCert := ⟨(21 : ℚ) / 4, (21 : ℚ) / 32, (85 : ℚ) / 128, 2, (1 : ℚ) / 258098⟩
def lmout_s08_12 : LagrangeMoutCert := ⟨(25 : ℚ) / 4, (83 : ℚ) / 128, (21 : ℚ) / 32, 2, (1 : ℚ) / 263059⟩
def lmout_s08_13 : LagrangeMoutCert := ⟨(13 : ℚ) / 2, (41 : ℚ) / 64, (83 : ℚ) / 128, 2, (1 : ℚ) / 264161⟩
def lmout_s08_14 : LagrangeMoutCert := ⟨(8 : ℚ), (81 : ℚ) / 128, (41 : ℚ) / 64, 2, (1 : ℚ) / 270755⟩
def lmout_s08_15 : LagrangeMoutCert := ⟨(45 : ℚ) / 4, (79 : ℚ) / 128, (5 : ℚ) / 8, 2, (1 : ℚ) / 283198⟩
def lmout_s08_16 : LagrangeMoutCert := ⟨(19 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 2, (1 : ℚ) / 306508⟩
def lmout_s08_17 : LagrangeMoutCert := ⟨(22 : ℚ), (37 : ℚ) / 64, (75 : ℚ) / 128, 2, (1 : ℚ) / 314138⟩
def lmout_s08_18 : LagrangeMoutCert := ⟨(28 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 2, (1 : ℚ) / 327864⟩
def lmout_s08_19 : LagrangeMoutCert := ⟨(34 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 2, (1 : ℚ) / 340052⟩
def lmout_s08_20 : LagrangeMoutCert := ⟨(35 : ℚ), (71 : ℚ) / 128, (9 : ℚ) / 16, 2, (1 : ℚ) / 342018⟩
def lmout_s08_21 : LagrangeMoutCert := ⟨(40 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 351145⟩
def lmout_s08_22 : LagrangeMoutCert := ⟨(41 : ℚ), (35 : ℚ) / 64, (71 : ℚ) / 128, 2, (1 : ℚ) / 352966⟩
def lmout_s08_23 : LagrangeMoutCert := ⟨(42 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 354690⟩
def lmout_s08_24 : LagrangeMoutCert := ⟨(43 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 356337⟩
def lmout_s08_25 : LagrangeMoutCert := ⟨(45 : ℚ), (69 : ℚ) / 128, (35 : ℚ) / 64, 2, (1 : ℚ) / 359654⟩
def lmout_s08_26 : LagrangeMoutCert := ⟨(56 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 376921⟩
def lmout_s08_27 : LagrangeMoutCert := ⟨(58 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 379720⟩
def lmout_s08_28 : LagrangeMoutCert := ⟨(62 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 2, (1 : ℚ) / 385380⟩
def lmout_s08_29 : LagrangeMoutCert := ⟨(67 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 2, (1 : ℚ) / 392188⟩
def lmout_s08_30 : LagrangeMoutCert := ⟨(78 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 406221⟩
def lmout_s08_31 : LagrangeMoutCert := ⟨(80 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 408611⟩
def lmout_s08_32 : LagrangeMoutCert := ⟨(81 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 409811⟩
def lmout_s08_33 : LagrangeMoutCert := ⟨(85 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 2, (1 : ℚ) / 414647⟩
def lmout_s08_34 : LagrangeMoutCert := ⟨(89 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 419282⟩
def lmout_s08_35 : LagrangeMoutCert := ⟨(90 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 420376⟩
def lmout_s08_36 : LagrangeMoutCert := ⟨(92 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 422571⟩
def lmout_s08_37 : LagrangeMoutCert := ⟨(93 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 423673⟩
def lmout_s08_38 : LagrangeMoutCert := ⟨(94 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 424778⟩
def lmout_s08_39 : LagrangeMoutCert := ⟨(99 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 430345⟩
def lmout_s08_40 : LagrangeMoutCert := ⟨(100 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 431467⟩
def lmout_s08_41 : LagrangeMoutCert := ⟨(102 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 433643⟩
def lmout_s08_42 : LagrangeMoutCert := ⟨(104 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 435649⟩
def lmout_s08_43 : LagrangeMoutCert := ⟨(105 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 436655⟩
def lmout_s08_44 : LagrangeMoutCert := ⟨(106 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 437664⟩
def lmout_s08_45 : LagrangeMoutCert := ⟨(108 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 439689⟩
def lmout_s08_46 : LagrangeMoutCert := ⟨(112 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 443767⟩
def lmout_s08_47 : LagrangeMoutCert := ⟨(115 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 2, (1 : ℚ) / 446850⟩
def lmout_s08_48 : LagrangeMoutCert := ⟨(121 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 452736⟩
def lmout_s08_49 : LagrangeMoutCert := ⟨(122 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 453661⟩
def lmout_s08_50 : LagrangeMoutCert := ⟨(127 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 458315⟩
def lmout_s08_51 : LagrangeMoutCert := ⟨(130 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 2, (1 : ℚ) / 461131⟩
def lmout_s08_52 : LagrangeMoutCert := ⟨(136 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 467020⟩
def lmout_s08_53 : LagrangeMoutCert := ⟨(138 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 468706⟩
def lmout_s08_54 : LagrangeMoutCert := ⟨(145 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 474655⟩
def lmout_s08_55 : LagrangeMoutCert := ⟨(147 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 476368⟩
def lmout_s08_56 : LagrangeMoutCert := ⟨(148 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 477227⟩
def lmout_s08_57 : LagrangeMoutCert := ⟨(149 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 478088⟩
def lmout_s08_58 : LagrangeMoutCert := ⟨(151 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 479814⟩
def lmout_s08_59 : LagrangeMoutCert := ⟨(158 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 485904⟩
def lmout_s08_60 : LagrangeMoutCert := ⟨(171 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 496359⟩
def lmout_s08_61 : LagrangeMoutCert := ⟨(176 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 2, (1 : ℚ) / 500313⟩
def lmout_s08_62 : LagrangeMoutCert := ⟨(188 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 509980⟩
def lmout_s08_63 : LagrangeMoutCert := ⟨(190 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 511405⟩
def lmout_s08_64 : LagrangeMoutCert := ⟨(195 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 514984⟩
def lmout_s08_65 : LagrangeMoutCert := ⟨(200 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 518587⟩
def lmout_s08_66 : LagrangeMoutCert := ⟨(210 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 2, (1 : ℚ) / 525871⟩
def lmout_s08_67 : LagrangeMoutCert := ⟨(220 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 533343⟩
def lmout_s08_68 : LagrangeMoutCert := ⟨(230 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 539906⟩
def lmout_s08_69 : LagrangeMoutCert := ⟨(240 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 546550⟩
def lmout_s08_70 : LagrangeMoutCert := ⟨(260 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 560035⟩
def lmout_s08_71 : LagrangeMoutCert := ⟨(270 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 566059⟩
def lmout_s08_72 : LagrangeMoutCert := ⟨(280 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 572148⟩
def lmout_s08_73 : LagrangeMoutCert := ⟨(300 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 584937⟩
def lmout_s08_74 : LagrangeMoutCert := ⟨(320 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 595963⟩
def lmout_s08_75 : LagrangeMoutCert := ⟨(330 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 601553⟩
def lmout_s08_76 : LagrangeMoutCert := ⟨(370 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 623672⟩
def lmout_s08_77 : LagrangeMoutCert := ⟨(380 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 628762⟩
def lmout_s08_78 : LagrangeMoutCert := ⟨(390 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 633893⟩
def lmout_s08_79 : LagrangeMoutCert := ⟨(420 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 649885⟩
def lmout_s08_80 : LagrangeMoutCert := ⟨(440 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 659122⟩
def lmout_s08_81 : LagrangeMoutCert := ⟨(450 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 663790⟩
def lmout_s08_82 : LagrangeMoutCert := ⟨(460 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 668490⟩
def lmout_s08_83 : LagrangeMoutCert := ⟨(470 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 673224⟩
def lmout_s08_84 : LagrangeMoutCert := ⟨(490 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 683639⟩
def lmout_s08_85 : LagrangeMoutCert := ⟨(500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 687829⟩
def lmout_s08_86 : LagrangeMoutCert := ⟨(510 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 692045⟩
def lmout_s08_87 : LagrangeMoutCert := ⟨(570 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 717886⟩
def lmout_s08_88 : LagrangeMoutCert := ⟨(580 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 723308⟩
def lmout_s08_89 : LagrangeMoutCert := ⟨(600 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 730981⟩
def lmout_s08_90 : LagrangeMoutCert := ⟨(640 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 746570⟩
def lmout_s08_91 : LagrangeMoutCert := ⟨(650 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 750519⟩
def lmout_s08_92 : LagrangeMoutCert := ⟨(660 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 754489⟩
def lmout_s08_93 : LagrangeMoutCert := ⟨(690 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 767655⟩
def lmout_s08_94 : LagrangeMoutCert := ⟨(700 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 771149⟩
def lmout_s08_95 : LagrangeMoutCert := ⟨(710 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 774660⟩
def lmout_s08_96 : LagrangeMoutCert := ⟨(730 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 781729⟩
def lmout_s08_97 : LagrangeMoutCert := ⟨(750 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 788862⟩
def lmout_s08_98 : LagrangeMoutCert := ⟨(800 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 806981⟩
def lmout_s08_99 : LagrangeMoutCert := ⟨(830 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 818937⟩
def lmout_s08_100 : LagrangeMoutCert := ⟨(880 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 835056⟩
def lmout_s08_101 : LagrangeMoutCert := ⟨(900 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 841591⟩
def lmout_s08_102 : LagrangeMoutCert := ⟨(920 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 848178⟩
def lmout_s08_103 : LagrangeMoutCert := ⟨(980 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 869847⟩
def lmout_s08_104 : LagrangeMoutCert := ⟨(1000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 875668⟩
def lmout_s08_105 : LagrangeMoutCert := ⟨(1100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 905365⟩
def lmout_s08_106 : LagrangeMoutCert := ⟨(1200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 936731⟩
def lmout_s08_107 : LagrangeMoutCert := ⟨(1300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 963755⟩
def lmout_s08_108 : LagrangeMoutCert := ⟨(1400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 991557⟩
def lmout_s08_109 : LagrangeMoutCert := ⟨(1500 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1018453⟩
def lmout_s08_110 : LagrangeMoutCert := ⟨(1600 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 1043368⟩
def lmout_s08_111 : LagrangeMoutCert := ⟨(1700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1071375⟩
def lmout_s08_112 : LagrangeMoutCert := ⟨(1800 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1093527⟩
def lmout_s08_113 : LagrangeMoutCert := ⟨(1900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1116137⟩
def lmout_s08_114 : LagrangeMoutCert := ⟨(2000 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 1139215⟩
def lmout_s08_115 : LagrangeMoutCert := ⟨(2100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1164037⟩
def lmout_s08_116 : LagrangeMoutCert := ⟨(2200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1184309⟩
def lmout_s08_117 : LagrangeMoutCert := ⟨(2300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1204933⟩
def lmout_s08_118 : LagrangeMoutCert := ⟨(2400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 1225916⟩
def lmout_s08_119 : LagrangeMoutCert := ⟨(2500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1250459⟩
def lmout_s08_120 : LagrangeMoutCert := ⟨(2600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1268733⟩
def lmout_s08_121 : LagrangeMoutCert := ⟨(2700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1287273⟩
def lmout_s08_122 : LagrangeMoutCert := ⟨(2800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1306085⟩
def lmout_s08_123 : LagrangeMoutCert := ⟨(2900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1325171⟩
def lmout_s08_124 : LagrangeMoutCert := ⟨(3000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1344536⟩
def lmout_s08_125 : LagrangeMoutCert := ⟨(3100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1366179⟩
def lmout_s08_126 : LagrangeMoutCert := ⟨(3200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1382867⟩
def lmout_s08_127 : LagrangeMoutCert := ⟨(3300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1399759⟩
def lmout_s08_128 : LagrangeMoutCert := ⟨(3400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1416857⟩
def lmout_s08_129 : LagrangeMoutCert := ⟨(3500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1434164⟩
def lmout_s08_130 : LagrangeMoutCert := ⟨(3600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1451682⟩
def lmout_s08_131 : LagrangeMoutCert := ⟨(3700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1474497⟩
def lmout_s08_132 : LagrangeMoutCert := ⟨(3800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1489490⟩
def lmout_s08_133 : LagrangeMoutCert := ⟨(3900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1504636⟩
def lmout_s08_134 : LagrangeMoutCert := ⟨(4000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1519936⟩
def lmout_s08_135 : LagrangeMoutCert := ⟨(4100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1535391⟩
def lmout_s08_136 : LagrangeMoutCert := ⟨(4200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1551003⟩
def lmout_s08_137 : LagrangeMoutCert := ⟨(4300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1566774⟩
def lmout_s08_138 : LagrangeMoutCert := ⟨(4400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1582705⟩
def lmout_s08_139 : LagrangeMoutCert := ⟨(4500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1598798⟩
def lmout_s08_140 : LagrangeMoutCert := ⟨(4600 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1619457⟩
def lmout_s08_141 : LagrangeMoutCert := ⟨(4700 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1633106⟩
def lmout_s08_142 : LagrangeMoutCert := ⟨(4800 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1646869⟩
def lmout_s08_143 : LagrangeMoutCert := ⟨(4900 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1660749⟩
def lmout_s08_144 : LagrangeMoutCert := ⟨(5000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1674745⟩
def lmout_s08_145 : LagrangeMoutCert := ⟨(5100 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1688859⟩
def lmout_s08_146 : LagrangeMoutCert := ⟨(5200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1703093⟩
def lmout_s08_147 : LagrangeMoutCert := ⟨(5300 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1717445⟩
def lmout_s08_148 : LagrangeMoutCert := ⟨(5400 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1731919⟩
def lmout_s08_149 : LagrangeMoutCert := ⟨(5700 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1780601⟩
def lmout_s08_150 : LagrangeMoutCert := ⟨(5800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1792982⟩
def lmout_s08_151 : LagrangeMoutCert := ⟨(5900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1805449⟩
def lmout_s08_152 : LagrangeMoutCert := ⟨(6000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1818002⟩
def lmout_s08_153 : LagrangeMoutCert := ⟨(6100 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1830643⟩
def lmout_s08_154 : LagrangeMoutCert := ⟨(6200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1843371⟩
def lmout_s08_155 : LagrangeMoutCert := ⟨(6300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1856189⟩
def lmout_s08_156 : LagrangeMoutCert := ⟨(6400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1869095⟩
def lmout_s08_157 : LagrangeMoutCert := ⟨(6500 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1882090⟩
def lmout_s08_158 : LagrangeMoutCert := ⟨(6600 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1895176⟩
def lmout_s08_159 : LagrangeMoutCert := ⟨(6700 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1908353⟩
def lmout_s08_160 : LagrangeMoutCert := ⟨(6800 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1921622⟩
def lmout_s08_161 : LagrangeMoutCert := ⟨(6900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1934983⟩
def lmout_s08_162 : LagrangeMoutCert := ⟨(7000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1955309⟩
def lmout_s08_163 : LagrangeMoutCert := ⟨(7100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1966472⟩
def lmout_s08_164 : LagrangeMoutCert := ⟨(7200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1977698⟩
def lmout_s08_165 : LagrangeMoutCert := ⟨(7300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1988988⟩
def lmout_s08_166 : LagrangeMoutCert := ⟨(7400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2000343⟩
def lmout_s08_167 : LagrangeMoutCert := ⟨(7500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2011762⟩
def lmout_s08_168 : LagrangeMoutCert := ⟨(7600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2023246⟩
def lmout_s08_169 : LagrangeMoutCert := ⟨(7700 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2034796⟩
def lmout_s08_170 : LagrangeMoutCert := ⟨(7800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2046412⟩
def lmout_s08_171 : LagrangeMoutCert := ⟨(7900 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2058095⟩
def lmout_s08_172 : LagrangeMoutCert := ⟨(8000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2069843⟩
def lmout_s08_173 : LagrangeMoutCert := ⟨(8100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2081659⟩
def lmout_s08_174 : LagrangeMoutCert := ⟨(8200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2093542⟩
def lmout_s08_175 : LagrangeMoutCert := ⟨(8400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2117513⟩
def lmout_s08_176 : LagrangeMoutCert := ⟨(8500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 2129600⟩
def lmout_s08_177 : LagrangeMoutCert := ⟨(8700 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2162475⟩
def lmout_s08_178 : LagrangeMoutCert := ⟨(8800 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2172559⟩
def lmout_s08_179 : LagrangeMoutCert := ⟨(8900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2182690⟩
def lmout_s08_180 : LagrangeMoutCert := ⟨(9000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2192868⟩
def lmout_s08_181 : LagrangeMoutCert := ⟨(9100 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2203093⟩
def lmout_s08_182 : LagrangeMoutCert := ⟨(9200 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2213367⟩
def lmout_s08_183 : LagrangeMoutCert := ⟨(9300 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2223688⟩
def lmout_s08_184 : LagrangeMoutCert := ⟨(9400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2234057⟩
def lmout_s08_185 : LagrangeMoutCert := ⟨(9600 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2254940⟩
def lmout_s08_186 : LagrangeMoutCert := ⟨(9900 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2286632⟩
def lmout_s08_187 : LagrangeMoutCert := ⟨(10000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 2297294⟩
def lmout_s08_188 : LagrangeMoutCert := ⟨(11000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2414481⟩
def lmout_s08_189 : LagrangeMoutCert := ⟨(12000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2507525⟩
def lmout_s08_190 : LagrangeMoutCert := ⟨(13000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2604152⟩
def lmout_s08_191 : LagrangeMoutCert := ⟨(14000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2710788⟩
def lmout_s08_192 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2794892⟩
def lmout_s08_193 : LagrangeMoutCert := ⟨(16000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2881604⟩
def lmout_s08_194 : LagrangeMoutCert := ⟨(17000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2971003⟩
def lmout_s08_195 : LagrangeMoutCert := ⟨(18000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3065703⟩
def lmout_s08_196 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3141861⟩
def lmout_s08_197 : LagrangeMoutCert := ⟨(20000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3219910⟩
def lmout_s08_198 : LagrangeMoutCert := ⟨(21000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 3299896⟩
def lmout_s08_199 : LagrangeMoutCert := ⟨(22000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3400546⟩
def lmout_s08_200 : LagrangeMoutCert := ⟨(23000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3467785⟩
def lmout_s08_201 : LagrangeMoutCert := ⟨(24000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3536352⟩
def lmout_s08_202 : LagrangeMoutCert := ⟨(25000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3606274⟩
def lmout_s08_203 : LagrangeMoutCert := ⟨(26000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3677577⟩
def lmout_s08_204 : LagrangeMoutCert := ⟨(27000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3750289⟩
def lmout_s08_205 : LagrangeMoutCert := ⟨(28000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3849992⟩
def lmout_s08_206 : LagrangeMoutCert := ⟨(29000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3910195⟩
def lmout_s08_207 : LagrangeMoutCert := ⟨(30000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3971338⟩
def lmout_s08_208 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4033436⟩
def lmout_s08_209 : LagrangeMoutCert := ⟨(32000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4096505⟩
def lmout_s08_210 : LagrangeMoutCert := ⟨(33000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4160559⟩
def lmout_s08_211 : LagrangeMoutCert := ⟨(34000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4225614⟩
def lmout_s08_212 : LagrangeMoutCert := ⟨(35000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 4291684⟩
def lmout_s08_213 : LagrangeMoutCert := ⟨(36000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4391688⟩
def lmout_s08_214 : LagrangeMoutCert := ⟨(37000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4445621⟩
def lmout_s08_215 : LagrangeMoutCert := ⟨(38000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4500217⟩
def lmout_s08_216 : LagrangeMoutCert := ⟨(39000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4555482⟩
def lmout_s08_217 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4611425⟩
def lmout_s08_218 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4668055⟩
def lmout_s08_219 : LagrangeMoutCert := ⟨(42000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4725380⟩
def lmout_s08_220 : LagrangeMoutCert := ⟨(43000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4783408⟩
def lmout_s08_221 : LagrangeMoutCert := ⟨(44000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4842147⟩
def lmout_s08_222 : LagrangeMoutCert := ⟨(45000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4901608⟩
def lmout_s08_223 : LagrangeMoutCert := ⟨(46000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4961797⟩
def lmout_s08_224 : LagrangeMoutCert := ⟨(47000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5060279⟩
def lmout_s08_225 : LagrangeMoutCert := ⟨(48000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5108722⟩
def lmout_s08_226 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5157629⟩
def lmout_s08_227 : LagrangeMoutCert := ⟨(50000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5207004⟩
def lmout_s08_228 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5256851⟩
def lmout_s08_229 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5307174⟩
def lmout_s08_230 : LagrangeMoutCert := ⟨(53000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5357979⟩
def lmout_s08_231 : LagrangeMoutCert := ⟨(54000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5409270⟩
def lmout_s08_232 : LagrangeMoutCert := ⟨(55000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5461051⟩
def lmout_s08_233 : LagrangeMoutCert := ⟨(56000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5513327⟩
def lmout_s08_234 : LagrangeMoutCert := ⟨(57000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5566103⟩
def lmout_s08_235 : LagrangeMoutCert := ⟨(58000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5619384⟩
def lmout_s08_236 : LagrangeMoutCert := ⟨(59000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5673174⟩
def lmout_s08_237 : LagrangeMoutCert := ⟨(60000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 5727479⟩
def lmout_s08_238 : LagrangeMoutCert := ⟨(61000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5835520⟩
def lmout_s08_239 : LagrangeMoutCert := ⟨(62000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5878720⟩
def lmout_s08_240 : LagrangeMoutCert := ⟨(63000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5922240⟩
def lmout_s08_241 : LagrangeMoutCert := ⟨(64000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5966082⟩
def lmout_s08_242 : LagrangeMoutCert := ⟨(65000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6010248⟩
def lmout_s08_243 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6054741⟩
def lmout_s08_244 : LagrangeMoutCert := ⟨(67000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6099563⟩
def lmout_s08_245 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6144716⟩
def lmout_s08_246 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6190204⟩
def lmout_s08_247 : LagrangeMoutCert := ⟨(71000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6282190⟩
def lmout_s08_248 : LagrangeMoutCert := ⟨(72000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6328694⟩
def lmout_s08_249 : LagrangeMoutCert := ⟨(73000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6375542⟩
def lmout_s08_250 : LagrangeMoutCert := ⟨(74000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6422736⟩
def lmout_s08_251 : LagrangeMoutCert := ⟨(75000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6470279⟩
def lmout_s08_252 : LagrangeMoutCert := ⟨(76000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6518173⟩
def lmout_s08_253 : LagrangeMoutCert := ⟨(77000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6566422⟩
def lmout_s08_254 : LagrangeMoutCert := ⟨(78000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 6615027⟩
def lmout_s08_255 : LagrangeMoutCert := ⟨(80000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6785816⟩
def lmout_s08_256 : LagrangeMoutCert := ⟨(81000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6824329⟩
def lmout_s08_257 : LagrangeMoutCert := ⟨(83000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6902012⟩
def lmout_s08_258 : LagrangeMoutCert := ⟨(84000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6941184⟩
def lmout_s08_259 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6980578⟩
def lmout_s08_260 : LagrangeMoutCert := ⟨(86000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7020195⟩
def lmout_s08_261 : LagrangeMoutCert := ⟨(87000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7060037⟩
def lmout_s08_262 : LagrangeMoutCert := ⟨(88000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7100105⟩
def lmout_s08_263 : LagrangeMoutCert := ⟨(90000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7180924⟩
def lmout_s08_264 : LagrangeMoutCert := ⟨(91000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7221678⟩
def lmout_s08_265 : LagrangeMoutCert := ⟨(92000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7262662⟩
def lmout_s08_266 : LagrangeMoutCert := ⟨(94000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7345329⟩
def lmout_s08_267 : LagrangeMoutCert := ⟨(95000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7387015⟩
def lmout_s08_268 : LagrangeMoutCert := ⟨(96000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7428937⟩
def lmout_s08_269 : LagrangeMoutCert := ⟨(97000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7471096⟩
def lmout_s08_270 : LagrangeMoutCert := ⟨(99000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7556133⟩
def lmout_s08_271 : LagrangeMoutCert := ⟨(100000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 7599013⟩
def lmout_s08_272 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 9200713⟩
def lmout_s08_273 : LagrangeMoutCert := ⟨(120000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 9666596⟩
def lmout_s08_274 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 10141252⟩
def lmout_s08_275 : LagrangeMoutCert := ⟨(140000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 10587263⟩
def lmout_s08_276 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 11041202⟩
def lmout_s08_277 : LagrangeMoutCert := ⟨(160000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 11461463⟩
def lmout_s08_278 : LagrangeMoutCert := ⟨(170000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 11912512⟩
def lmout_s08_279 : LagrangeMoutCert := ⟨(180000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 12304317⟩
def lmout_s08_280 : LagrangeMoutCert := ⟨(190000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 12709409⟩
def lmout_s08_281 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 13134156⟩
def lmout_s08_282 : LagrangeMoutCert := ⟨(210000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 13506516⟩
def lmout_s08_283 : LagrangeMoutCert := ⟨(220000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 13889877⟩
def lmout_s08_284 : LagrangeMoutCert := ⟨(230000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 14313240⟩
def lmout_s08_285 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 14662128⟩
def lmout_s08_286 : LagrangeMoutCert := ⟨(250000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 15019957⟩
def lmout_s08_287 : LagrangeMoutCert := ⟨(260000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 15386140⟩
def lmout_s08_288 : LagrangeMoutCert := ⟨(270000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 15793881⟩
def lmout_s08_289 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 16123979⟩
def lmout_s08_290 : LagrangeMoutCert := ⟨(290000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 16460965⟩
def lmout_s08_291 : LagrangeMoutCert := ⟨(300000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 16805563⟩
def lmout_s08_292 : LagrangeMoutCert := ⟨(310000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17232910⟩
def lmout_s08_293 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17540864⟩
def lmout_s08_294 : LagrangeMoutCert := ⟨(330000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 17854314⟩
def lmout_s08_295 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18173900⟩
def lmout_s08_296 : LagrangeMoutCert := ⟨(350000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18498727⟩
def lmout_s08_297 : LagrangeMoutCert := ⟨(360000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 18829358⟩
def lmout_s08_298 : LagrangeMoutCert := ⟨(370000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19232870⟩
def lmout_s08_299 : LagrangeMoutCert := ⟨(380000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19525846⟩
def lmout_s08_300 : LagrangeMoutCert := ⟨(390000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 19823278⟩
def lmout_s08_301 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20125848⟩
def lmout_s08_302 : LagrangeMoutCert := ⟨(410000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20432484⟩
def lmout_s08_303 : LagrangeMoutCert := ⟨(420000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 20743790⟩
def lmout_s08_304 : LagrangeMoutCert := ⟨(430000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 21059839⟩
def lmout_s08_305 : LagrangeMoutCert := ⟨(440000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 21448538⟩
def lmout_s08_306 : LagrangeMoutCert := ⟨(450000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 21726176⟩
def lmout_s08_307 : LagrangeMoutCert := ⟨(460000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 22007403⟩
def lmout_s08_308 : LagrangeMoutCert := ⟨(470000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22292942⟩
def lmout_s08_309 : LagrangeMoutCert := ⟨(480000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22581566⟩
def lmout_s08_310 : LagrangeMoutCert := ⟨(490000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 22873926⟩
def lmout_s08_311 : LagrangeMoutCert := ⟨(500000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 23170070⟩
def lmout_s08_312 : LagrangeMoutCert := ⟨(510000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 23470048⟩
def lmout_s08_313 : LagrangeMoutCert := ⟨(520000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 23864481⟩
def lmout_s08_314 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24126113⟩
def lmout_s08_315 : LagrangeMoutCert := ⟨(540000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24390609⟩
def lmout_s08_316 : LagrangeMoutCert := ⟨(550000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 24658001⟩
def lmout_s08_317 : LagrangeMoutCert := ⟨(560000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 24929115⟩
def lmout_s08_318 : LagrangeMoutCert := ⟨(570000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25202471⟩
def lmout_s08_319 : LagrangeMoutCert := ⟨(580000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25478824⟩
def lmout_s08_320 : LagrangeMoutCert := ⟨(590000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 25758208⟩
def lmout_s08_321 : LagrangeMoutCert := ⟨(600000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 26040654⟩
def lmout_s08_322 : LagrangeMoutCert := ⟨(610000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26474192⟩
def lmout_s08_323 : LagrangeMoutCert := ⟨(620000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26719161⟩
def lmout_s08_324 : LagrangeMoutCert := ⟨(630000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 26966395⟩
def lmout_s08_325 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 27215912⟩
def lmout_s08_326 : LagrangeMoutCert := ⟨(650000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 27467736⟩
def lmout_s08_327 : LagrangeMoutCert := ⟨(660000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 27722751⟩
def lmout_s08_328 : LagrangeMoutCert := ⟨(670000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 27979321⟩
def lmout_s08_329 : LagrangeMoutCert := ⟨(680000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28238265⟩
def lmout_s08_330 : LagrangeMoutCert := ⟨(690000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28499606⟩
def lmout_s08_331 : LagrangeMoutCert := ⟨(700000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 28763364⟩
def lmout_s08_332 : LagrangeMoutCert := ⟨(710000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 29029563⟩
def lmout_s08_333 : LagrangeMoutCert := ⟨(720000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 29298226⟩
def lmout_s08_334 : LagrangeMoutCert := ⟨(740000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 29971787⟩
def lmout_s08_335 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 30205002⟩
def lmout_s08_336 : LagrangeMoutCert := ⟨(760000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 30440029⟩
def lmout_s08_337 : LagrangeMoutCert := ⟨(770000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 30676882⟩
def lmout_s08_338 : LagrangeMoutCert := ⟨(780000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 30916517⟩
def lmout_s08_339 : LagrangeMoutCert := ⟨(800000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31399617⟩
def lmout_s08_340 : LagrangeMoutCert := ⟨(810000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31643990⟩
def lmout_s08_341 : LagrangeMoutCert := ⟨(820000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 31890265⟩
def lmout_s08_342 : LagrangeMoutCert := ⟨(830000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 32138456⟩
def lmout_s08_343 : LagrangeMoutCert := ⟨(840000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 32388579⟩
def lmout_s08_344 : LagrangeMoutCert := ⟨(850000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 32640648⟩
def lmout_s08_345 : LagrangeMoutCert := ⟨(860000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 32894678⟩
def lmout_s08_346 : LagrangeMoutCert := ⟨(870000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 33150685⟩
def lmout_s08_347 : LagrangeMoutCert := ⟨(880000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 33594574⟩
def lmout_s08_348 : LagrangeMoutCert := ⟨(890000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 33813556⟩
def lmout_s08_349 : LagrangeMoutCert := ⟨(900000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 34033963⟩
def lmout_s08_350 : LagrangeMoutCert := ⟨(910000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 34255805⟩
def lmout_s08_351 : LagrangeMoutCert := ⟨(920000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 34479091⟩
def lmout_s08_352 : LagrangeMoutCert := ⟨(930000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 34704883⟩
def lmout_s08_353 : LagrangeMoutCert := ⟨(940000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 34931147⟩
def lmout_s08_354 : LagrangeMoutCert := ⟨(950000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 35158885⟩
def lmout_s08_355 : LagrangeMoutCert := ⟨(960000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 35388109⟩
def lmout_s08_356 : LagrangeMoutCert := ⟨(970000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 35618826⟩
def lmout_s08_357 : LagrangeMoutCert := ⟨(990000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 36084782⟩
def lmout_s08_358 : LagrangeMoutCert := ⟨(1000000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 36320041⟩
def lmout_s08_359 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 38818998⟩
def lmout_s08_360 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 40984208⟩
def lmout_s08_361 : LagrangeMoutCert := ⟨(1300000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 2, (1 : ℚ) / 43465843⟩
def lmout_s08_362 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 45471816⟩
def lmout_s08_363 : LagrangeMoutCert := ⟨(1500000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 47569102⟩
def lmout_s08_364 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 49923464⟩
def lmout_s08_365 : LagrangeMoutCert := ⟨(1700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 51822780⟩
def lmout_s08_366 : LagrangeMoutCert := ⟨(1800000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 53792803⟩
def lmout_s08_367 : LagrangeMoutCert := ⟨(1900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 2, (1 : ℚ) / 56226640⟩
def lmout_s08_368 : LagrangeMoutCert := ⟨(2000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 57982547⟩
def lmout_s08_369 : LagrangeMoutCert := ⟨(2100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 59791741⟩
def lmout_s08_370 : LagrangeMoutCert := ⟨(2200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 61657379⟩
def lmout_s08_371 : LagrangeMoutCert := ⟨(2300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 63581218⟩
def lmout_s08_372 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 65792732⟩
def lmout_s08_373 : LagrangeMoutCert := ⟨(2500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 67470233⟩
def lmout_s08_374 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 69190500⟩
def lmout_s08_375 : LagrangeMoutCert := ⟨(2700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 70954620⟩
def lmout_s08_376 : LagrangeMoutCert := ⟨(2800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 72763712⟩
def lmout_s08_377 : LagrangeMoutCert := ⟨(2900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 2, (1 : ℚ) / 75099048⟩
def lmout_s08_378 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 76658367⟩
def lmout_s08_379 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 78247851⟩
def lmout_s08_380 : LagrangeMoutCert := ⟨(3200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 79870287⟩
def lmout_s08_381 : LagrangeMoutCert := ⟨(3300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 81526359⟩
def lmout_s08_382 : LagrangeMoutCert := ⟨(3400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 83216762⟩
def lmout_s08_383 : LagrangeMoutCert := ⟨(3500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 84942209⟩
def lmout_s08_384 : LagrangeMoutCert := ⟨(3600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 87272376⟩
def lmout_s08_385 : LagrangeMoutCert := ⟨(3700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 88738995⟩
def lmout_s08_386 : LagrangeMoutCert := ⟨(3800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 90227634⟩
def lmout_s08_387 : LagrangeMoutCert := ⟨(3900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 91741242⟩
def lmout_s08_388 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 93280237⟩
def lmout_s08_389 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 94845046⟩
def lmout_s08_390 : LagrangeMoutCert := ⟨(4200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 96436100⟩
def lmout_s08_391 : LagrangeMoutCert := ⟨(4300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 98053840⟩
def lmout_s08_392 : LagrangeMoutCert := ⟨(4400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 2, (1 : ℚ) / 100671878⟩
def lmout_s08_393 : LagrangeMoutCert := ⟨(4500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 102033494⟩
def lmout_s08_394 : LagrangeMoutCert := ⟨(4600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 103410724⟩
def lmout_s08_395 : LagrangeMoutCert := ⟨(4700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 104806541⟩
def lmout_s08_396 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 106221196⟩
def lmout_s08_397 : LagrangeMoutCert := ⟨(4900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 107654942⟩
def lmout_s08_398 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 109108039⟩
def lmout_s08_399 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 110580745⟩
def lmout_s08_400 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 112073327⟩
def lmout_s08_401 : LagrangeMoutCert := ⟨(5300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 113586051⟩
def lmout_s08_402 : LagrangeMoutCert := ⟨(5400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 115119189⟩
def lmout_s08_403 : LagrangeMoutCert := ⟨(5500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 2, (1 : ℚ) / 117921721⟩
def lmout_s08_404 : LagrangeMoutCert := ⟨(5700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 120485118⟩
def lmout_s08_405 : LagrangeMoutCert := ⟨(5800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 121785977⟩
def lmout_s08_406 : LagrangeMoutCert := ⟨(5900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 123100879⟩
def lmout_s08_407 : LagrangeMoutCert := ⟨(6000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 124429977⟩
def lmout_s08_408 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 125773422⟩
def lmout_s08_409 : LagrangeMoutCert := ⟨(6200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 127131370⟩
def lmout_s08_410 : LagrangeMoutCert := ⟨(6300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 128503977⟩
def lmout_s08_411 : LagrangeMoutCert := ⟨(6400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 129891401⟩
def lmout_s08_412 : LagrangeMoutCert := ⟨(6500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 131293802⟩
def lmout_s08_413 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 132711342⟩
def lmout_s08_414 : LagrangeMoutCert := ⟨(6700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 134144184⟩
def lmout_s08_415 : LagrangeMoutCert := ⟨(6800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 135592493⟩
def lmout_s08_416 : LagrangeMoutCert := ⟨(6900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 138716444⟩
def lmout_s08_417 : LagrangeMoutCert := ⟨(7000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 2, (1 : ℚ) / 139906681⟩
def lmout_s08_418 : LagrangeMoutCert := ⟨(7100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 141111480⟩
def lmout_s08_419 : LagrangeMoutCert := ⟨(7300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 143543986⟩
def lmout_s08_420 : LagrangeMoutCert := ⟨(7500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 146018418⟩
def lmout_s08_421 : LagrangeMoutCert := ⟨(7600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 147271581⟩
def lmout_s08_422 : LagrangeMoutCert := ⟨(7700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 148535498⟩
def lmout_s08_423 : LagrangeMoutCert := ⟨(7800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 149810261⟩
def lmout_s08_424 : LagrangeMoutCert := ⟨(7900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 151095962⟩
def lmout_s08_425 : LagrangeMoutCert := ⟨(8000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 152392695⟩
def lmout_s08_426 : LagrangeMoutCert := ⟨(8200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 155019638⟩
def lmout_s08_427 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 156350040⟩
def lmout_s08_428 : LagrangeMoutCert := ⟨(8400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 157691856⟩
def lmout_s08_429 : LagrangeMoutCert := ⟨(8500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 159045186⟩
def lmout_s08_430 : LagrangeMoutCert := ⟨(8600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 160410129⟩
def lmout_s08_431 : LagrangeMoutCert := ⟨(8700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 161786782⟩
def lmout_s08_432 : LagrangeMoutCert := ⟨(8800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 2, (1 : ℚ) / 165142434⟩
def lmout_s08_433 : LagrangeMoutCert := ⟨(8900000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 166266153⟩
def lmout_s08_434 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 167392823⟩
def lmout_s08_435 : LagrangeMoutCert := ⟨(9100000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 168527128⟩
def lmout_s08_436 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 169669118⟩
def lmout_s08_437 : LagrangeMoutCert := ⟨(9300000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 170818845⟩
def lmout_s08_438 : LagrangeMoutCert := ⟨(9500000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 173141722⟩
def lmout_s08_439 : LagrangeMoutCert := ⟨(9600000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 174314977⟩
def lmout_s08_440 : LagrangeMoutCert := ⟨(9800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 176685389⟩
def lmout_s08_441 : LagrangeMoutCert := ⟨(9900000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 177882654⟩
def lmout_s08_442 : LagrangeMoutCert := ⟨(10000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 179088030⟩
def lmout_s08_443 : LagrangeMoutCert := ⟨(11000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 191600201⟩
def lmout_s08_444 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 205354042⟩
def lmout_s08_445 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 216527167⟩
def lmout_s08_446 : LagrangeMoutCert := ⟨(14000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 228308100⟩
def lmout_s08_447 : LagrangeMoutCert := ⟨(15000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 242532661⟩
def lmout_s08_448 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 252743890⟩
def lmout_s08_449 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 263384970⟩
def lmout_s08_450 : LagrangeMoutCert := ⟨(18000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 274473979⟩
def lmout_s08_451 : LagrangeMoutCert := ⟨(19000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 289620690⟩
def lmout_s08_452 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 298989323⟩
def lmout_s08_453 : LagrangeMoutCert := ⟨(21000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 308660969⟩
def lmout_s08_454 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 318645420⟩
def lmout_s08_455 : LagrangeMoutCert := ⟨(23000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 328952785⟩
def lmout_s08_456 : LagrangeMoutCert := ⟨(24000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 339593496⟩
def lmout_s08_457 : LagrangeMoutCert := ⟨(25000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 354931964⟩
def lmout_s08_458 : LagrangeMoutCert := ⟨(26000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 363683728⟩
def lmout_s08_459 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 372651259⟩
def lmout_s08_460 : LagrangeMoutCert := ⟨(28000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 381839872⟩
def lmout_s08_461 : LagrangeMoutCert := ⟨(29000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 391255015⟩
def lmout_s08_462 : LagrangeMoutCert := ⟨(30000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 400902265⟩
def lmout_s08_463 : LagrangeMoutCert := ⟨(31000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 410787341⟩
def lmout_s08_464 : LagrangeMoutCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 420916098⟩
def lmout_s08_465 : LagrangeMoutCert := ⟨(34000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 445226935⟩
def lmout_s08_466 : LagrangeMoutCert := ⟨(35000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 453522627⟩
def lmout_s08_467 : LagrangeMoutCert := ⟨(36000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 461972865⟩
def lmout_s08_468 : LagrangeMoutCert := ⟨(37000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 470580527⟩
def lmout_s08_469 : LagrangeMoutCert := ⟨(38000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 479348543⟩
def lmout_s08_470 : LagrangeMoutCert := ⟨(39000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 488279898⟩
def lmout_s08_471 : LagrangeMoutCert := ⟨(40000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 497377631⟩
def lmout_s08_472 : LagrangeMoutCert := ⟨(41000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 506644840⟩
def lmout_s08_473 : LagrangeMoutCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 516084677⟩
def lmout_s08_474 : LagrangeMoutCert := ⟨(43000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 2, (1 : ℚ) / 535738965⟩
def lmout_s08_475 : LagrangeMoutCert := ⟨(44000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 543225712⟩
def lmout_s08_476 : LagrangeMoutCert := ⟨(45000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 550801475⟩
def lmout_s08_477 : LagrangeMoutCert := ⟨(46000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 558482874⟩
def lmout_s08_478 : LagrangeMoutCert := ⟨(47000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 566271382⟩
def lmout_s08_479 : LagrangeMoutCert := ⟨(48000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 574168492⟩
def lmout_s08_480 : LagrangeMoutCert := ⟨(49000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 582175715⟩
def lmout_s08_481 : LagrangeMoutCert := ⟨(50000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 590294587⟩
def lmout_s08_482 : LagrangeMoutCert := ⟨(51000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 598526662⟩
def lmout_s08_483 : LagrangeMoutCert := ⟨(52000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 606873518⟩
def lmout_s08_484 : LagrangeMoutCert := ⟨(53000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 615336754⟩
def lmout_s08_485 : LagrangeMoutCert := ⟨(54000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 623917990⟩
def lmout_s08_486 : LagrangeMoutCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 632618871⟩
def lmout_s08_487 : LagrangeMoutCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 641441062⟩
def lmout_s08_488 : LagrangeMoutCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 650386254⟩
def lmout_s08_489 : LagrangeMoutCert := ⟨(58000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 2, (1 : ℚ) / 672756619⟩
def lmout_s08_490 : LagrangeMoutCert := ⟨(59000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 679725250⟩
def lmout_s08_491 : LagrangeMoutCert := ⟨(61000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 693840328⟩
def lmout_s08_492 : LagrangeMoutCert := ⟨(62000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 701007391⟩
def lmout_s08_493 : LagrangeMoutCert := ⟨(63000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 708248477⟩
def lmout_s08_494 : LagrangeMoutCert := ⟨(64000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 715564350⟩
def lmout_s08_495 : LagrangeMoutCert := ⟨(65000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 722955780⟩
def lmout_s08_496 : LagrangeMoutCert := ⟨(66000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 730423548⟩
def lmout_s08_497 : LagrangeMoutCert := ⟨(67000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 737968441⟩
def lmout_s08_498 : LagrangeMoutCert := ⟨(69000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 753292796⟩
def lmout_s08_499 : LagrangeMoutCert := ⟨(70000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 761073874⟩
def lmout_s08_500 : LagrangeMoutCert := ⟨(71000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 768935310⟩
def lmout_s08_501 : LagrangeMoutCert := ⟨(73000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 784902582⟩
def lmout_s08_502 : LagrangeMoutCert := ⟨(74000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 793010101⟩
def lmout_s08_503 : LagrangeMoutCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 801201347⟩
def lmout_s08_504 : LagrangeMoutCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 809477183⟩
def lmout_s08_505 : LagrangeMoutCert := ⟨(77000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 817838481⟩
def lmout_s08_506 : LagrangeMoutCert := ⟨(79000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 2, (1 : ℚ) / 852900867⟩
def lmout_s08_507 : LagrangeMoutCert := ⟨(80000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 859376682⟩
def lmout_s08_508 : LagrangeMoutCert := ⟨(81000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 865877182⟩
def lmout_s08_509 : LagrangeMoutCert := ⟨(84000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 885675159⟩
def lmout_s08_510 : LagrangeMoutCert := ⟨(85000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 892374560⟩
def lmout_s08_511 : LagrangeMoutCert := ⟨(87000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 905925748⟩
def lmout_s08_512 : LagrangeMoutCert := ⟨(88000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 912778305⟩
def lmout_s08_513 : LagrangeMoutCert := ⟨(89000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 919682687⟩
def lmout_s08_514 : LagrangeMoutCert := ⟨(90000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 926639287⟩
def lmout_s08_515 : LagrangeMoutCert := ⟨(91000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 933648499⟩
def lmout_s08_516 : LagrangeMoutCert := ⟨(92000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 940710720⟩
def lmout_s08_517 : LagrangeMoutCert := ⟨(95000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 962219461⟩
def lmout_s08_518 : LagrangeMoutCert := ⟨(96000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 969497756⟩
def lmout_s08_519 : LagrangeMoutCert := ⟨(97000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 976831094⟩
def lmout_s08_520 : LagrangeMoutCert := ⟨(98000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 984219890⟩
def lmout_s08_521 : LagrangeMoutCert := ⟨(99000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 991664563⟩
def lmout_s08_522 : LagrangeMoutCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 999165537⟩
def lmout_s08_523 : LagrangeMoutCert := ⟨(110000000 : ℚ), (973 : ℚ) / 10000, (487 : ℚ) / 5000, 4, (1 : ℚ) / 1462050364⟩
def lmout_s08_524 : LagrangeMoutCert := ⟨(120000000 : ℚ), (963 : ℚ) / 10000, (241 : ℚ) / 2500, 4, (1 : ℚ) / 1568703992⟩
def lmout_s08_525 : LagrangeMoutCert := ⟨(130000000 : ℚ), (953 : ℚ) / 10000, (477 : ℚ) / 5000, 4, (1 : ℚ) / 1673940595⟩
def lmout_s08_526 : LagrangeMoutCert := ⟨(140000000 : ℚ), (189 : ℚ) / 2000, (473 : ℚ) / 5000, 4, (1 : ℚ) / 1777830732⟩
def lmout_s08_527 : LagrangeMoutCert := ⟨(150000000 : ℚ), (937 : ℚ) / 10000, (469 : ℚ) / 5000, 4, (1 : ℚ) / 1880553876⟩
def lmout_s08_528 : LagrangeMoutCert := ⟨(160000000 : ℚ), (929 : ℚ) / 10000, (93 : ℚ) / 1000, 4, (1 : ℚ) / 1982209848⟩
def lmout_s08_529 : LagrangeMoutCert := ⟨(170000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 2082851081⟩
def lmout_s08_530 : LagrangeMoutCert := ⟨(180000000 : ℚ), (229 : ℚ) / 2500, (917 : ℚ) / 10000, 4, (1 : ℚ) / 2182529553⟩
def lmout_s08_531 : LagrangeMoutCert := ⟨(190000000 : ℚ), (91 : ℚ) / 1000, (911 : ℚ) / 10000, 4, (1 : ℚ) / 2281369530⟩
def lmout_s08_532 : LagrangeMoutCert := ⟨(200000000 : ℚ), (113 : ℚ) / 1250, (181 : ℚ) / 2000, 4, (1 : ℚ) / 2379415667⟩
def lmout_s08_533 : LagrangeMoutCert := ⟨(210000000 : ℚ), (899 : ℚ) / 10000, (9 : ℚ) / 100, 4, (1 : ℚ) / 2476684757⟩
def lmout_s08_534 : LagrangeMoutCert := ⟨(220000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 2573313280⟩
def lmout_s08_535 : LagrangeMoutCert := ⟨(230000000 : ℚ), (889 : ℚ) / 10000, (89 : ℚ) / 1000, 4, (1 : ℚ) / 2669156175⟩
def lmout_s08_536 : LagrangeMoutCert := ⟨(240000000 : ℚ), (221 : ℚ) / 2500, (177 : ℚ) / 2000, 4, (1 : ℚ) / 2764431966⟩
def lmout_s08_537 : LagrangeMoutCert := ⟨(250000000 : ℚ), (11 : ℚ) / 125, (881 : ℚ) / 10000, 4, (1 : ℚ) / 2859094004⟩
def lmout_s08_538 : LagrangeMoutCert := ⟨(260000000 : ℚ), (7 : ℚ) / 80, (219 : ℚ) / 2500, 4, (1 : ℚ) / 2953228827⟩
def lmout_s08_539 : LagrangeMoutCert := ⟨(270000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 3046778804⟩
def lmout_s08_540 : LagrangeMoutCert := ⟨(280000000 : ℚ), (867 : ℚ) / 10000, (217 : ℚ) / 2500, 4, (1 : ℚ) / 3139832847⟩
def lmout_s08_541 : LagrangeMoutCert := ⟨(290000000 : ℚ), (54 : ℚ) / 625, (173 : ℚ) / 2000, 4, (1 : ℚ) / 3232332574⟩
def lmout_s08_542 : LagrangeMoutCert := ⟨(300000000 : ℚ), (43 : ℚ) / 500, (861 : ℚ) / 10000, 4, (1 : ℚ) / 3324415374⟩
def lmout_s08_543 : LagrangeMoutCert := ⟨(310000000 : ℚ), (107 : ℚ) / 1250, (857 : ℚ) / 10000, 4, (1 : ℚ) / 3416110036⟩
def lmout_s08_544 : LagrangeMoutCert := ⟨(320000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 3507240491⟩
def lmout_s08_545 : LagrangeMoutCert := ⟨(330000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 3597987445⟩
def lmout_s08_546 : LagrangeMoutCert := ⟨(340000000 : ℚ), (847 : ℚ) / 10000, (53 : ℚ) / 625, 4, (1 : ℚ) / 3688348251⟩
def lmout_s08_547 : LagrangeMoutCert := ⟨(350000000 : ℚ), (211 : ℚ) / 2500, (169 : ℚ) / 2000, 4, (1 : ℚ) / 3778327720⟩
def lmout_s08_548 : LagrangeMoutCert := ⟨(360000000 : ℚ), (841 : ℚ) / 10000, (421 : ℚ) / 5000, 4, (1 : ℚ) / 3867937864⟩
def lmout_s08_549 : LagrangeMoutCert := ⟨(370000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 3957197630⟩
def lmout_s08_550 : LagrangeMoutCert := ⟨(390000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 4134644557⟩
def lmout_s08_551 : LagrangeMoutCert := ⟨(400000000 : ℚ), (83 : ℚ) / 1000, (831 : ℚ) / 10000, 4, (1 : ℚ) / 4222896673⟩
def lmout_s08_552 : LagrangeMoutCert := ⟨(410000000 : ℚ), (827 : ℚ) / 10000, (207 : ℚ) / 2500, 4, (1 : ℚ) / 4310906886⟩
def lmout_s08_553 : LagrangeMoutCert := ⟨(420000000 : ℚ), (33 : ℚ) / 400, (413 : ℚ) / 5000, 4, (1 : ℚ) / 4398437967⟩
def lmout_s08_554 : LagrangeMoutCert := ⟨(430000000 : ℚ), (823 : ℚ) / 10000, (103 : ℚ) / 1250, 4, (1 : ℚ) / 4485739755⟩
def lmout_s08_555 : LagrangeMoutCert := ⟨(440000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 4572837269⟩
def lmout_s08_556 : LagrangeMoutCert := ⟨(450000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 4659543132⟩
def lmout_s08_557 : LagrangeMoutCert := ⟨(460000000 : ℚ), (51 : ℚ) / 625, (817 : ℚ) / 10000, 4, (1 : ℚ) / 4746004797⟩
def lmout_s08_558 : LagrangeMoutCert := ⟨(470000000 : ℚ), (407 : ℚ) / 5000, (163 : ℚ) / 2000, 4, (1 : ℚ) / 4832217672⟩
def lmout_s08_559 : LagrangeMoutCert := ⟨(480000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 4918316177⟩
def lmout_s08_560 : LagrangeMoutCert := ⟨(490000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 5004004833⟩
def lmout_s08_561 : LagrangeMoutCert := ⟨(510000000 : ℚ), (161 : ℚ) / 2000, (403 : ℚ) / 5000, 4, (1 : ℚ) / 5174699404⟩
def lmout_s08_562 : LagrangeMoutCert := ⟨(520000000 : ℚ), (201 : ℚ) / 2500, (161 : ℚ) / 2000, 4, (1 : ℚ) / 5259560927⟩
def lmout_s08_563 : LagrangeMoutCert := ⟨(530000000 : ℚ), (401 : ℚ) / 5000, (803 : ℚ) / 10000, 4, (1 : ℚ) / 5344320399⟩
def lmout_s08_564 : LagrangeMoutCert := ⟨(540000000 : ℚ), (2 : ℚ) / 25, (801 : ℚ) / 10000, 4, (1 : ℚ) / 5428865622⟩
def lmout_s08_565 : LagrangeMoutCert := ⟨(550000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 5513210348⟩
def lmout_s08_566 : LagrangeMoutCert := ⟨(560000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 5597370342⟩
def lmout_s08_567 : LagrangeMoutCert := ⟨(570000000 : ℚ), (397 : ℚ) / 5000, (159 : ℚ) / 2000, 4, (1 : ℚ) / 5681363321⟩
def lmout_s08_568 : LagrangeMoutCert := ⟨(590000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 5848463282⟩
def lmout_s08_569 : LagrangeMoutCert := ⟨(610000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 6014860065⟩
def lmout_s08_570 : LagrangeMoutCert := ⟨(620000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 6097882150⟩
def lmout_s08_571 : LagrangeMoutCert := ⟨(630000000 : ℚ), (157 : ℚ) / 2000, (393 : ℚ) / 5000, 4, (1 : ℚ) / 6180542709⟩
def lmout_s08_572 : LagrangeMoutCert := ⟨(640000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 6263191024⟩
def lmout_s08_573 : LagrangeMoutCert := ⟨(650000000 : ℚ), (391 : ℚ) / 5000, (783 : ℚ) / 10000, 4, (1 : ℚ) / 6345517651⟩
def lmout_s08_574 : LagrangeMoutCert := ⟨(680000000 : ℚ), (777 : ℚ) / 10000, (389 : ℚ) / 5000, 4, (1 : ℚ) / 6591833008⟩
def lmout_s08_575 : LagrangeMoutCert := ⟨(690000000 : ℚ), (97 : ℚ) / 1250, (777 : ℚ) / 10000, 4, (1 : ℚ) / 6673453415⟩
def lmout_s08_576 : LagrangeMoutCert := ⟨(710000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 6836508350⟩
def lmout_s08_577 : LagrangeMoutCert := ⟨(720000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 6917693335⟩
def lmout_s08_578 : LagrangeMoutCert := ⟨(730000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 6998794616⟩
def lmout_s08_579 : LagrangeMoutCert := ⟨(740000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 7079866629⟩
def lmout_s08_580 : LagrangeMoutCert := ⟨(760000000 : ℚ), (767 : ℚ) / 10000, (48 : ℚ) / 625, 4, (1 : ℚ) / 7241240492⟩
def lmout_s08_581 : LagrangeMoutCert := ⟨(780000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 7402286658⟩
def lmout_s08_582 : LagrangeMoutCert := ⟨(810000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 7642521127⟩
def lmout_s08_583 : LagrangeMoutCert := ⟨(820000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 7722379943⟩
def lmout_s08_584 : LagrangeMoutCert := ⟨(830000000 : ℚ), (379 : ℚ) / 5000, (759 : ℚ) / 10000, 4, (1 : ℚ) / 7802316497⟩
def lmout_s08_585 : LagrangeMoutCert := ⟨(840000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 7881856381⟩
def lmout_s08_586 : LagrangeMoutCert := ⟨(850000000 : ℚ), (189 : ℚ) / 2500, (757 : ℚ) / 10000, 4, (1 : ℚ) / 7961286778⟩
def lmout_s08_587 : LagrangeMoutCert := ⟨(870000000 : ℚ), (377 : ℚ) / 5000, (151 : ℚ) / 2000, 4, (1 : ℚ) / 8119814393⟩
def lmout_s08_588 : LagrangeMoutCert := ⟨(880000000 : ℚ), (753 : ℚ) / 10000, (377 : ℚ) / 5000, 4, (1 : ℚ) / 8198910152⟩
def lmout_s08_589 : LagrangeMoutCert := ⟨(900000000 : ℚ), (751 : ℚ) / 10000, (47 : ℚ) / 625, 4, (1 : ℚ) / 8356764589⟩
def lmout_s08_590 : LagrangeMoutCert := ⟨(910000000 : ℚ), (3 : ℚ) / 40, (751 : ℚ) / 10000, 4, (1 : ℚ) / 8435523919⟩
def lmout_s08_591 : LagrangeMoutCert := ⟨(920000000 : ℚ), (749 : ℚ) / 10000, (3 : ℚ) / 40, 4, (1 : ℚ) / 8514172331⟩
def lmout_s08_592 : LagrangeMoutCert := ⟨(930000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 8592711002⟩
def lmout_s08_593 : LagrangeMoutCert := ⟨(960000000 : ℚ), (149 : ℚ) / 2000, (373 : ℚ) / 5000, 4, (1 : ℚ) / 8827685301⟩
def lmout_s08_594 : LagrangeMoutCert := ⟨(970000000 : ℚ), (93 : ℚ) / 1250, (149 : ℚ) / 2000, 4, (1 : ℚ) / 8905803360⟩
def lmout_s08_595 : LagrangeMoutCert := ⟨(990000000 : ℚ), (371 : ℚ) / 5000, (743 : ℚ) / 10000, 4, (1 : ℚ) / 9061745690⟩
def lmout_s08_596 : LagrangeMoutCert := ⟨(1000000000 : ℚ), (741 : ℚ) / 10000, (371 : ℚ) / 5000, 4, (1 : ℚ) / 9139576467⟩
def lmout_s08_597 : LagrangeMoutCert := ⟨(1100000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 9912437768⟩
def lmout_s08_598 : LagrangeMoutCert := ⟨(1200000000 : ℚ), (29 : ℚ) / 400, (363 : ℚ) / 5000, 4, (1 : ℚ) / 10675794999⟩
def lmout_s08_599 : LagrangeMoutCert := ⟨(1300000000 : ℚ), (717 : ℚ) / 10000, (359 : ℚ) / 5000, 4, (1 : ℚ) / 11431871902⟩
def lmout_s08_600 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (711 : ℚ) / 10000, (89 : ℚ) / 1250, 4, (1 : ℚ) / 12179882426⟩
def lmout_s08_601 : LagrangeMoutCert := ⟨(1500000000 : ℚ), (141 : ℚ) / 2000, (353 : ℚ) / 5000, 4, (1 : ℚ) / 12921613514⟩
def lmout_s08_602 : LagrangeMoutCert := ⟨(1600000000 : ℚ), (699 : ℚ) / 10000, (7 : ℚ) / 100, 4, (1 : ℚ) / 13657534741⟩
def lmout_s08_603 : LagrangeMoutCert := ⟨(1700000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 14387385125⟩
def lmout_s08_604 : LagrangeMoutCert := ⟨(1800000000 : ℚ), (689 : ℚ) / 10000, (69 : ℚ) / 1000, 4, (1 : ℚ) / 15112288015⟩
def lmout_s08_605 : LagrangeMoutCert := ⟨(1900000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 15831992973⟩
def lmout_s08_606 : LagrangeMoutCert := ⟨(2000000000 : ℚ), (17 : ℚ) / 250, (681 : ℚ) / 10000, 4, (1 : ℚ) / 16547729184⟩
def lmout_s08_607 : LagrangeMoutCert := ⟨(2100000000 : ℚ), (169 : ℚ) / 2500, (677 : ℚ) / 10000, 4, (1 : ℚ) / 17258759502⟩
def lmout_s08_608 : LagrangeMoutCert := ⟨(2200000000 : ℚ), (42 : ℚ) / 625, (673 : ℚ) / 10000, 4, (1 : ℚ) / 17966015994⟩
def lmout_s08_609 : LagrangeMoutCert := ⟨(2300000000 : ℚ), (669 : ℚ) / 10000, (67 : ℚ) / 1000, 4, (1 : ℚ) / 18668901432⟩
def lmout_s08_610 : LagrangeMoutCert := ⟨(2400000000 : ℚ), (133 : ℚ) / 2000, (333 : ℚ) / 5000, 4, (1 : ℚ) / 19368809954⟩
def lmout_s08_611 : LagrangeMoutCert := ⟨(2500000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 20064897063⟩
def lmout_s08_612 : LagrangeMoutCert := ⟨(2600000000 : ℚ), (329 : ℚ) / 5000, (659 : ℚ) / 10000, 4, (1 : ℚ) / 20758914973⟩
def lmout_s08_613 : LagrangeMoutCert := ⟨(2700000000 : ℚ), (131 : ℚ) / 2000, (41 : ℚ) / 625, 4, (1 : ℚ) / 21448752888⟩
def lmout_s08_614 : LagrangeMoutCert := ⟨(2800000000 : ℚ), (163 : ℚ) / 2500, (653 : ℚ) / 10000, 4, (1 : ℚ) / 22135920653⟩
def lmout_s08_615 : LagrangeMoutCert := ⟨(2900000000 : ℚ), (13 : ℚ) / 200, (651 : ℚ) / 10000, 4, (1 : ℚ) / 22819074759⟩
def lmout_s08_616 : LagrangeMoutCert := ⟨(3000000000 : ℚ), (647 : ℚ) / 10000, (81 : ℚ) / 1250, 4, (1 : ℚ) / 23500682588⟩
def lmout_s08_617 : LagrangeMoutCert := ⟨(3100000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 24180157544⟩
def lmout_s08_618 : LagrangeMoutCert := ⟨(3200000000 : ℚ), (321 : ℚ) / 5000, (643 : ℚ) / 10000, 4, (1 : ℚ) / 24855852398⟩
def lmout_s08_619 : LagrangeMoutCert := ⟨(3300000000 : ℚ), (639 : ℚ) / 10000, (8 : ℚ) / 125, 4, (1 : ℚ) / 25530663653⟩
def lmout_s08_620 : LagrangeMoutCert := ⟨(3400000000 : ℚ), (637 : ℚ) / 10000, (319 : ℚ) / 5000, 4, (1 : ℚ) / 26201704048⟩
def lmout_s08_621 : LagrangeMoutCert := ⟨(3500000000 : ℚ), (127 : ℚ) / 2000, (159 : ℚ) / 2500, 4, (1 : ℚ) / 26870960121⟩
def lmout_s08_622 : LagrangeMoutCert := ⟨(3600000000 : ℚ), (79 : ℚ) / 1250, (633 : ℚ) / 10000, 4, (1 : ℚ) / 27539640932⟩
def lmout_s08_623 : LagrangeMoutCert := ⟨(3700000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 28204483145⟩
def lmout_s08_624 : LagrangeMoutCert := ⟨(3800000000 : ℚ), (157 : ℚ) / 2500, (629 : ℚ) / 10000, 4, (1 : ℚ) / 28867530356⟩
def lmout_s08_625 : LagrangeMoutCert := ⟨(3900000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 29528795687⟩
def lmout_s08_626 : LagrangeMoutCert := ⟨(4000000000 : ℚ), (39 : ℚ) / 625, (1 : ℚ) / 16, 4, (1 : ℚ) / 30188331370⟩
def lmout_s08_627 : LagrangeMoutCert := ⟨(4100000000 : ℚ), (311 : ℚ) / 5000, (623 : ℚ) / 10000, 4, (1 : ℚ) / 30846227567⟩
def lmout_s08_628 : LagrangeMoutCert := ⟨(4200000000 : ℚ), (621 : ℚ) / 10000, (311 : ℚ) / 5000, 4, (1 : ℚ) / 31500862625⟩
def lmout_s08_629 : LagrangeMoutCert := ⟨(4300000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 32154942448⟩
def lmout_s08_630 : LagrangeMoutCert := ⟨(4400000000 : ℚ), (617 : ℚ) / 10000, (309 : ℚ) / 5000, 4, (1 : ℚ) / 32807598324⟩
def lmout_s08_631 : LagrangeMoutCert := ⟨(4500000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 33459054140⟩
def lmout_s08_632 : LagrangeMoutCert := ⟨(4600000000 : ℚ), (307 : ℚ) / 5000, (123 : ℚ) / 2000, 4, (1 : ℚ) / 34107400972⟩
def lmout_s08_633 : LagrangeMoutCert := ⟨(4700000000 : ℚ), (153 : ℚ) / 2500, (613 : ℚ) / 10000, 4, (1 : ℚ) / 34755302005⟩
def lmout_s08_634 : LagrangeMoutCert := ⟨(4800000000 : ℚ), (61 : ℚ) / 1000, (611 : ℚ) / 10000, 4, (1 : ℚ) / 35402571071⟩
def lmout_s08_635 : LagrangeMoutCert := ⟨(4900000000 : ℚ), (609 : ℚ) / 10000, (61 : ℚ) / 1000, 4, (1 : ℚ) / 36046055040⟩
def lmout_s08_636 : LagrangeMoutCert := ⟨(5000000000 : ℚ), (607 : ℚ) / 10000, (38 : ℚ) / 625, 4, (1 : ℚ) / 36690380191⟩
def lmout_s08_637 : LagrangeMoutCert := ⟨(5200000000 : ℚ), (151 : ℚ) / 2500, (121 : ℚ) / 2000, 4, (1 : ℚ) / 37973123388⟩
def lmout_s08_638 : LagrangeMoutCert := ⟨(5300000000 : ℚ), (603 : ℚ) / 10000, (151 : ℚ) / 2500, 4, (1 : ℚ) / 38611222341⟩
def lmout_s08_639 : LagrangeMoutCert := ⟨(5500000000 : ℚ), (3 : ℚ) / 50, (601 : ℚ) / 10000, 4, (1 : ℚ) / 39886410661⟩
def lmout_s08_640 : LagrangeMoutCert := ⟨(5600000000 : ℚ), (599 : ℚ) / 10000, (3 : ℚ) / 50, 4, (1 : ℚ) / 40521187171⟩
def lmout_s08_641 : LagrangeMoutCert := ⟨(5800000000 : ℚ), (149 : ℚ) / 2500, (597 : ℚ) / 10000, 4, (1 : ℚ) / 41789413196⟩
def lmout_s08_642 : LagrangeMoutCert := ⟨(6100000000 : ℚ), (37 : ℚ) / 625, (593 : ℚ) / 10000, 4, (1 : ℚ) / 43683160134⟩
def lmout_s08_643 : LagrangeMoutCert := ⟨(6200000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 44310751446⟩
def lmout_s08_644 : LagrangeMoutCert := ⟨(6300000000 : ℚ), (59 : ℚ) / 1000, (591 : ℚ) / 10000, 4, (1 : ℚ) / 44937578067⟩
def lmout_s08_645 : LagrangeMoutCert := ⟨(7100000000 : ℚ), (581 : ℚ) / 10000, (291 : ℚ) / 5000, 4, (1 : ℚ) / 49923179647⟩
def lmout_s08_646 : LagrangeMoutCert := ⟨(7200000000 : ℚ), (29 : ℚ) / 500, (581 : ℚ) / 10000, 4, (1 : ℚ) / 50541899422⟩
def lmout_s08_647 : LagrangeMoutCert := ⟨(7300000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 51159832212⟩
def lmout_s08_648 : LagrangeMoutCert := ⟨(7400000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 51776997886⟩
def lmout_s08_649 : LagrangeMoutCert := ⟨(8000000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 55458560349⟩
def lmout_s08_650 : LagrangeMoutCert := ⟨(8100000000 : ℚ), (143 : ℚ) / 2500, (573 : ℚ) / 10000, 4, (1 : ℚ) / 56070126746⟩
def lmout_s08_651 : LagrangeMoutCert := ⟨(8200000000 : ℚ), (571 : ℚ) / 10000, (143 : ℚ) / 2500, 4, (1 : ℚ) / 56681126348⟩
def lmout_s08_652 : LagrangeMoutCert := ⟨(8300000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 57291623667⟩
def lmout_s08_653 : LagrangeMoutCert := ⟨(8400000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 57901687920⟩
def lmout_s08_654 : LagrangeMoutCert := ⟨(8500000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 58506723469⟩
def lmout_s08_655 : LagrangeMoutCert := ⟨(8600000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 59114269827⟩
def lmout_s08_656 : LagrangeMoutCert := ⟨(9100000000 : ℚ), (141 : ℚ) / 2500, (113 : ℚ) / 2000, 4, (1 : ℚ) / 62141081242⟩
def lmout_s08_657 : LagrangeMoutCert := ⟨(10000000000 : ℚ), (557 : ℚ) / 10000, (279 : ℚ) / 5000, 4, (1 : ℚ) / 67549839686⟩
def lmout_s08_658 : LagrangeMoutCert := ⟨(11000000000 : ℚ), (551 : ℚ) / 10000, (69 : ℚ) / 1250, 4, (1 : ℚ) / 73498261955⟩
def lmout_s08_659 : LagrangeMoutCert := ⟨(12000000000 : ℚ), (109 : ℚ) / 2000, (273 : ℚ) / 5000, 4, (1 : ℚ) / 79395752050⟩
def lmout_s08_660 : LagrangeMoutCert := ⟨(13000000000 : ℚ), (539 : ℚ) / 10000, (27 : ℚ) / 500, 4, (1 : ℚ) / 85249795095⟩
def lmout_s08_661 : LagrangeMoutCert := ⟨(14000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 91056918008⟩
def lmout_s08_662 : LagrangeMoutCert := ⟨(15000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 96817420801⟩
def lmout_s08_663 : LagrangeMoutCert := ⟨(16000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 102546067268⟩
def lmout_s08_664 : LagrangeMoutCert := ⟨(17000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 108241630112⟩
def lmout_s08_665 : LagrangeMoutCert := ⟨(18000000000 : ℚ), (259 : ℚ) / 5000, (519 : ℚ) / 10000, 4, (1 : ℚ) / 113907557285⟩
def lmout_s08_666 : LagrangeMoutCert := ⟨(19000000000 : ℚ), (103 : ℚ) / 2000, (129 : ℚ) / 2500, 4, (1 : ℚ) / 119540112192⟩
def lmout_s08_667 : LagrangeMoutCert := ⟨(22000000000 : ℚ), (101 : ℚ) / 2000, (253 : ℚ) / 5000, 4, (1 : ℚ) / 136291862333⟩
def lmout_s08_668 : LagrangeMoutCert := ⟨(23000000000 : ℚ), (503 : ℚ) / 10000, (63 : ℚ) / 1250, 4, (1 : ℚ) / 141818992974⟩
def lmout_s08_669 : LagrangeMoutCert := ⟨(24000000000 : ℚ), (1 : ℚ) / 20, (501 : ℚ) / 10000, 4, (1 : ℚ) / 147331557937⟩
def lmout_s08_670 : LagrangeMoutCert := ⟨(25000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 152830555285⟩
def lmout_s08_671 : LagrangeMoutCert := ⟨(27000000000 : ℚ), (493 : ℚ) / 10000, (247 : ℚ) / 5000, 4, (1 : ℚ) / 163745332214⟩
def lmout_s08_672 : LagrangeMoutCert := ⟨(28000000000 : ℚ), (49 : ℚ) / 1000, (491 : ℚ) / 10000, 4, (1 : ℚ) / 169191283945⟩
def lmout_s08_673 : LagrangeMoutCert := ⟨(30000000000 : ℚ), (243 : ℚ) / 5000, (487 : ℚ) / 10000, 4, (1 : ℚ) / 180004534506⟩
def lmout_s08_674 : LagrangeMoutCert := ⟨(31000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 185390101559⟩
def lmout_s08_675 : LagrangeMoutCert := ⟨(32000000000 : ℚ), (241 : ℚ) / 5000, (483 : ℚ) / 10000, 4, (1 : ℚ) / 190762640157⟩
def lmout_s08_676 : LagrangeMoutCert := ⟨(33000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 196123735123⟩
def lmout_s08_677 : LagrangeMoutCert := ⟨(34000000000 : ℚ), (479 : ℚ) / 10000, (6 : ℚ) / 125, 4, (1 : ℚ) / 201446663216⟩
def lmout_s08_678 : LagrangeMoutCert := ⟨(35000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 206776605483⟩
def lmout_s08_679 : LagrangeMoutCert := ⟨(36000000000 : ℚ), (19 : ℚ) / 400, (119 : ℚ) / 2500, 4, (1 : ℚ) / 212099683227⟩
def lmout_s08_680 : LagrangeMoutCert := ⟨(37000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 217387948212⟩
def lmout_s08_681 : LagrangeMoutCert := ⟨(38000000000 : ℚ), (59 : ℚ) / 1250, (473 : ℚ) / 10000, 4, (1 : ℚ) / 222683613220⟩
def lmout_s08_682 : LagrangeMoutCert := ⟨(39000000000 : ℚ), (471 : ℚ) / 10000, (59 : ℚ) / 1250, 4, (1 : ℚ) / 227952819921⟩
def lmout_s08_683 : LagrangeMoutCert := ⟨(40000000000 : ℚ), (469 : ℚ) / 10000, (47 : ℚ) / 1000, 4, (1 : ℚ) / 233225521334⟩
def lmout_s08_684 : LagrangeMoutCert := ⟨(41000000000 : ℚ), (117 : ℚ) / 2500, (469 : ℚ) / 10000, 4, (1 : ℚ) / 238471536837⟩
def lmout_s08_685 : LagrangeMoutCert := ⟨(42000000000 : ℚ), (233 : ℚ) / 5000, (467 : ℚ) / 10000, 4, (1 : ℚ) / 243728612613⟩
def lmout_s08_686 : LagrangeMoutCert := ⟨(43000000000 : ℚ), (93 : ℚ) / 2000, (233 : ℚ) / 5000, 4, (1 : ℚ) / 248949405130⟩
def lmout_s08_687 : LagrangeMoutCert := ⟨(44000000000 : ℚ), (29 : ℚ) / 625, (93 : ℚ) / 2000, 4, (1 : ℚ) / 254168047422⟩
def lmout_s08_688 : LagrangeMoutCert := ⟨(46000000000 : ℚ), (461 : ℚ) / 10000, (231 : ℚ) / 5000, 4, (1 : ℚ) / 264588363392⟩
def lmout_s08_689 : LagrangeMoutCert := ⟨(47000000000 : ℚ), (23 : ℚ) / 500, (461 : ℚ) / 10000, 4, (1 : ℚ) / 269775668192⟩
def lmout_s08_690 : LagrangeMoutCert := ⟨(49000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 280157659509⟩
def lmout_s08_691 : LagrangeMoutCert := ⟨(53000000000 : ℚ), (453 : ℚ) / 10000, (227 : ℚ) / 5000, 4, (1 : ℚ) / 300748016738⟩
def lmout_s08_692 : LagrangeMoutCert := ⟨(56000000000 : ℚ), (9 : ℚ) / 200, (451 : ℚ) / 10000, 4, (1 : ℚ) / 316118268237⟩
def lmout_s08_693 : LagrangeMoutCert := ⟨(57000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 321227577148⟩
def lmout_s08_694 : LagrangeMoutCert := ⟨(59000000000 : ℚ), (447 : ℚ) / 10000, (28 : ℚ) / 625, 4, (1 : ℚ) / 331426266179⟩
def lmout_s08_695 : LagrangeMoutCert := ⟨(63000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 351756591994⟩
def lmout_s08_696 : LagrangeMoutCert := ⟨(68000000000 : ℚ), (439 : ℚ) / 10000, (11 : ℚ) / 250, 4, (1 : ℚ) / 376983740038⟩
def lmout_s08_697 : LagrangeMoutCert := ⟨(70000000000 : ℚ), (219 : ℚ) / 5000, (439 : ℚ) / 10000, 4, (1 : ℚ) / 387018508206⟩
def lmout_s08_698 : LagrangeMoutCert := ⟨(71000000000 : ℚ), (437 : ℚ) / 10000, (219 : ℚ) / 5000, 4, (1 : ℚ) / 392038957495⟩
def lmout_s08_699 : LagrangeMoutCert := ⟨(80000000000 : ℚ), (43 : ℚ) / 1000, (431 : ℚ) / 10000, 4, (1 : ℚ) / 436992770048⟩
def lmout_s08_700 : LagrangeMoutCert := ⟨(84000000000 : ℚ), (107 : ℚ) / 2500, (429 : ℚ) / 10000, 4, (1 : ℚ) / 456784202720⟩
def lmout_s08_701 : LagrangeMoutCert := ⟨(85000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 461749915805⟩
def lmout_s08_702 : LagrangeMoutCert := ⟨(86000000000 : ℚ), (427 : ℚ) / 10000, (107 : ℚ) / 2500, 4, (1 : ℚ) / 466669583951⟩
def lmout_s08_703 : LagrangeMoutCert := ⟨(87000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 471613493021⟩
def lmout_s08_704 : LagrangeMoutCert := ⟨(90000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 486411481977⟩
def lmout_s08_705 : LagrangeMoutCert := ⟨(91000000000 : ℚ), (53 : ℚ) / 1250, (17 : ℚ) / 400, 4, (1 : ℚ) / 491309673018⟩
def lmout_s08_706 : LagrangeMoutCert := ⟨(94000000000 : ℚ), (211 : ℚ) / 5000, (423 : ℚ) / 10000, 4, (1 : ℚ) / 506046964540⟩
def lmout_s08_707 : LagrangeMoutCert := ⟨(96000000000 : ℚ), (421 : ℚ) / 10000, (211 : ℚ) / 5000, 4, (1 : ℚ) / 515845464826⟩
def lmout_s08_708 : LagrangeMoutCert := ⟨(98000000000 : ℚ), (21 : ℚ) / 500, (421 : ℚ) / 10000, 4, (1 : ℚ) / 525629991262⟩
def lmout_s08_709 : LagrangeMoutCert := ⟨(100000000000 : ℚ), (419 : ℚ) / 10000, (21 : ℚ) / 500, 4, (1 : ℚ) / 535400017239⟩
def lmout_s08_710 : LagrangeMoutCert := ⟨(110000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 584032261232⟩
def lmout_s08_711 : LagrangeMoutCert := ⟨(120000000000 : ℚ), (409 : ℚ) / 10000, (41 : ℚ) / 1000, 4, (1 : ℚ) / 632367607831⟩
def lmout_s08_712 : LagrangeMoutCert := ⟨(130000000000 : ℚ), (81 : ℚ) / 2000, (203 : ℚ) / 5000, 4, (1 : ℚ) / 680353714081⟩
def lmout_s08_713 : LagrangeMoutCert := ⟨(140000000000 : ℚ), (401 : ℚ) / 10000, (201 : ℚ) / 5000, 4, (1 : ℚ) / 728122131090⟩
def lmout_s08_714 : LagrangeMoutCert := ⟨(150000000000 : ℚ), (199 : ℚ) / 5000, (399 : ℚ) / 10000, 4, (1 : ℚ) / 775512310359⟩
def lmout_s08_715 : LagrangeMoutCert := ⟨(160000000000 : ℚ), (79 : ℚ) / 2000, (99 : ℚ) / 2500, 4, (1 : ℚ) / 822722031851⟩
def lmout_s08_716 : LagrangeMoutCert := ⟨(170000000000 : ℚ), (49 : ℚ) / 1250, (393 : ℚ) / 10000, 4, (1 : ℚ) / 869734827571⟩
def lmout_s08_717 : LagrangeMoutCert := ⟨(180000000000 : ℚ), (389 : ℚ) / 10000, (39 : ℚ) / 1000, 4, (1 : ℚ) / 916573158152⟩
def lmout_s08_718 : LagrangeMoutCert := ⟨(190000000000 : ℚ), (387 : ℚ) / 10000, (97 : ℚ) / 2500, 4, (1 : ℚ) / 963154675056⟩
def lmout_s08_719 : LagrangeMoutCert := ⟨(200000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 1009629773092⟩
def lmout_s08_720 : LagrangeMoutCert := ⟨(210000000000 : ℚ), (191 : ℚ) / 5000, (383 : ℚ) / 10000, 4, (1 : ℚ) / 1055874240014⟩
def lmout_s08_721 : LagrangeMoutCert := ⟨(220000000000 : ℚ), (19 : ℚ) / 500, (381 : ℚ) / 10000, 4, (1 : ℚ) / 1101995858000⟩
def lmout_s08_722 : LagrangeMoutCert := ⟨(230000000000 : ℚ), (377 : ℚ) / 10000, (189 : ℚ) / 5000, 4, (1 : ℚ) / 1148113533696⟩
def lmout_s08_723 : LagrangeMoutCert := ⟨(250000000000 : ℚ), (187 : ℚ) / 5000, (3 : ℚ) / 80, 4, (1 : ℚ) / 1239496303307⟩
def lmout_s08_724 : LagrangeMoutCert := ⟨(260000000000 : ℚ), (93 : ℚ) / 2500, (373 : ℚ) / 10000, 4, (1 : ℚ) / 1285064752108⟩
def lmout_s08_725 : LagrangeMoutCert := ⟨(270000000000 : ℚ), (37 : ℚ) / 1000, (371 : ℚ) / 10000, 4, (1 : ℚ) / 1330542960419⟩
def lmout_s08_726 : LagrangeMoutCert := ⟨(280000000000 : ℚ), (23 : ℚ) / 625, (369 : ℚ) / 10000, 4, (1 : ℚ) / 1375973366493⟩
def lmout_s08_727 : LagrangeMoutCert := ⟨(290000000000 : ℚ), (367 : ℚ) / 10000, (23 : ℚ) / 625, 4, (1 : ℚ) / 1421062537223⟩
def lmout_s08_728 : LagrangeMoutCert := ⟨(300000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 1466259370048⟩
def lmout_s08_729 : LagrangeMoutCert := ⟨(320000000000 : ℚ), (181 : ℚ) / 5000, (363 : ℚ) / 10000, 4, (1 : ℚ) / 1556215829445⟩
def lmout_s08_730 : LagrangeMoutCert := ⟨(330000000000 : ℚ), (361 : ℚ) / 10000, (181 : ℚ) / 5000, 4, (1 : ℚ) / 1600923847550⟩
def lmout_s08_731 : LagrangeMoutCert := ⟨(340000000000 : ℚ), (359 : ℚ) / 10000, (9 : ℚ) / 250, 4, (1 : ℚ) / 1645913473746⟩
def lmout_s08_732 : LagrangeMoutCert := ⟨(360000000000 : ℚ), (357 : ℚ) / 10000, (179 : ℚ) / 5000, 4, (1 : ℚ) / 1734854068103⟩
def lmout_s08_733 : LagrangeMoutCert := ⟨(370000000000 : ℚ), (89 : ℚ) / 2500, (357 : ℚ) / 10000, 4, (1 : ℚ) / 1779282572653⟩
def lmout_s08_734 : LagrangeMoutCert := ⟨(390000000000 : ℚ), (353 : ℚ) / 10000, (177 : ℚ) / 5000, 4, (1 : ℚ) / 1868236757573⟩
def lmout_s08_735 : LagrangeMoutCert := ⟨(400000000000 : ℚ), (22 : ℚ) / 625, (353 : ℚ) / 10000, 4, (1 : ℚ) / 1912402213191⟩
def lmout_s08_736 : LagrangeMoutCert := ⟨(410000000000 : ℚ), (351 : ℚ) / 10000, (22 : ℚ) / 625, 4, (1 : ℚ) / 1956518077905⟩
def lmout_s08_737 : LagrangeMoutCert := ⟨(420000000000 : ℚ), (7 : ℚ) / 200, (351 : ℚ) / 10000, 4, (1 : ℚ) / 2000580848686⟩
def lmout_s08_738 : LagrangeMoutCert := ⟨(430000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 2044589020058⟩
def lmout_s08_739 : LagrangeMoutCert := ⟨(450000000000 : ℚ), (347 : ℚ) / 10000, (87 : ℚ) / 2500, 4, (1 : ℚ) / 2132445288267⟩
def lmout_s08_740 : LagrangeMoutCert := ⟨(460000000000 : ℚ), (173 : ℚ) / 5000, (347 : ℚ) / 10000, 4, (1 : ℚ) / 2176299986512⟩
def lmout_s08_741 : LagrangeMoutCert := ⟨(470000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 2220113192954⟩
def lmout_s08_742 : LagrangeMoutCert := ⟨(480000000000 : ℚ), (43 : ℚ) / 1250, (69 : ℚ) / 2000, 4, (1 : ℚ) / 2263892730076⟩
def lmout_s08_743 : LagrangeMoutCert := ⟨(490000000000 : ℚ), (43 : ℚ) / 1250, (69 : ℚ) / 2000, 4, (1 : ℚ) / 2307215617492⟩
def lmout_s08_744 : LagrangeMoutCert := ⟨(500000000000 : ℚ), (343 : ℚ) / 10000, (43 : ℚ) / 1250, 4, (1 : ℚ) / 2350786564378⟩
def lmout_s08_745 : LagrangeMoutCert := ⟨(510000000000 : ℚ), (171 : ℚ) / 5000, (343 : ℚ) / 10000, 4, (1 : ℚ) / 2394326967071⟩
def lmout_s08_746 : LagrangeMoutCert := ⟨(520000000000 : ℚ), (341 : ℚ) / 10000, (171 : ℚ) / 5000, 4, (1 : ℚ) / 2437850683209⟩
def lmout_s08_747 : LagrangeMoutCert := ⟨(560000000000 : ℚ), (169 : ℚ) / 5000, (339 : ℚ) / 10000, 4, (1 : ℚ) / 2611152552231⟩
def lmout_s08_748 : LagrangeMoutCert := ⟨(570000000000 : ℚ), (337 : ℚ) / 10000, (169 : ℚ) / 5000, 4, (1 : ℚ) / 2654482378795⟩
def lmout_s08_749 : LagrangeMoutCert := ⟨(610000000000 : ℚ), (167 : ℚ) / 5000, (67 : ℚ) / 2000, 4, (1 : ℚ) / 2826993777879⟩
def lmout_s08_750 : LagrangeMoutCert := ⟨(630000000000 : ℚ), (333 : ℚ) / 10000, (167 : ℚ) / 5000, 4, (1 : ℚ) / 2912672485059⟩
def lmout_s08_751 : LagrangeMoutCert := ⟨(670000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 3084381601784⟩
def lmout_s08_752 : LagrangeMoutCert := ⟨(680000000000 : ℚ), (33 : ℚ) / 1000, (331 : ℚ) / 10000, 4, (1 : ℚ) / 3126658072303⟩
def lmout_s08_753 : LagrangeMoutCert := ⟨(710000000000 : ℚ), (41 : ℚ) / 1250, (329 : ℚ) / 10000, 4, (1 : ℚ) / 3254705654438⟩
def lmout_s08_754 : LagrangeMoutCert := ⟨(730000000000 : ℚ), (327 : ℚ) / 10000, (41 : ℚ) / 1250, 4, (1 : ℚ) / 3339741747818⟩
def lmout_s08_755 : LagrangeMoutCert := ⟨(740000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 3382625293834⟩
def lmout_s08_756 : LagrangeMoutCert := ⟨(750000000000 : ℚ), (163 : ℚ) / 5000, (327 : ℚ) / 10000, 4, (1 : ℚ) / 3424669622903⟩
def lmout_s08_757 : LagrangeMoutCert := ⟨(760000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 3467427620788⟩
def lmout_s08_758 : LagrangeMoutCert := ⟨(770000000000 : ℚ), (13 : ℚ) / 400, (163 : ℚ) / 5000, 4, (1 : ℚ) / 3509477405487⟩
def lmout_s08_759 : LagrangeMoutCert := ⟨(780000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 3552132289466⟩
def lmout_s08_760 : LagrangeMoutCert := ⟨(790000000000 : ℚ), (81 : ℚ) / 2500, (13 : ℚ) / 400, 4, (1 : ℚ) / 3594158182283⟩
def lmout_s08_761 : LagrangeMoutCert := ⟨(800000000000 : ℚ), (323 : ℚ) / 10000, (81 : ℚ) / 2500, 4, (1 : ℚ) / 3636735994225⟩
def lmout_s08_762 : LagrangeMoutCert := ⟨(850000000000 : ℚ), (321 : ℚ) / 10000, (161 : ℚ) / 5000, 4, (1 : ℚ) / 3847441616231⟩
def lmout_s08_763 : LagrangeMoutCert := ⟨(870000000000 : ℚ), (4 : ℚ) / 125, (321 : ℚ) / 10000, 4, (1 : ℚ) / 3931640784249⟩
def lmout_s08_764 : LagrangeMoutCert := ⟨(880000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 3974238304287⟩
def lmout_s08_765 : LagrangeMoutCert := ⟨(890000000000 : ℚ), (319 : ℚ) / 10000, (4 : ℚ) / 125, 4, (1 : ℚ) / 4015748984830⟩
def lmout_s08_766 : LagrangeMoutCert := ⟨(900000000000 : ℚ), (159 : ℚ) / 5000, (319 : ℚ) / 10000, 4, (1 : ℚ) / 4058449164506⟩
def lmout_s08_767 : LagrangeMoutCert := ⟨(930000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4183778360074⟩
def lmout_s08_768 : LagrangeMoutCert := ⟨(940000000000 : ℚ), (317 : ℚ) / 10000, (159 : ℚ) / 5000, 4, (1 : ℚ) / 4225330768599⟩
def lmout_s08_769 : LagrangeMoutCert := ⟨(980000000000 : ℚ), (63 : ℚ) / 2000, (79 : ℚ) / 2500, 4, (1 : ℚ) / 4392826346639⟩
def lmout_s08_770 : LagrangeMoutCert := ⟨(1000000000000 : ℚ), (157 : ℚ) / 5000, (63 : ℚ) / 2000, 4, (1 : ℚ) / 4476606972538⟩
def lmout_s08_771 : LagrangeMoutCert := ⟨(1100000000000 : ℚ), (311 : ℚ) / 10000, (39 : ℚ) / 1250, 4, (1 : ℚ) / 4891855774491⟩
def lmout_s08_772 : LagrangeMoutCert := ⟨(1200000000000 : ℚ), (307 : ℚ) / 10000, (77 : ℚ) / 2500, 4, (1 : ℚ) / 5306052869644⟩
def lmout_s08_773 : LagrangeMoutCert := ⟨(1300000000000 : ℚ), (19 : ℚ) / 625, (61 : ℚ) / 2000, 4, (1 : ℚ) / 5717564009933⟩
def lmout_s08_774 : LagrangeMoutCert := ⟨(1400000000000 : ℚ), (301 : ℚ) / 10000, (151 : ℚ) / 5000, 4, (1 : ℚ) / 6127853635271⟩
def lmout_s08_775 : LagrangeMoutCert := ⟨(1500000000000 : ℚ), (299 : ℚ) / 10000, (3 : ℚ) / 100, 4, (1 : ℚ) / 6534775817910⟩
def lmout_s08_776 : LagrangeMoutCert := ⟨(1600000000000 : ℚ), (37 : ℚ) / 1250, (297 : ℚ) / 10000, 4, (1 : ℚ) / 6942583570751⟩
def lmout_s08_777 : LagrangeMoutCert := ⟨(1700000000000 : ℚ), (147 : ℚ) / 5000, (59 : ℚ) / 2000, 4, (1 : ℚ) / 7346894742274⟩
def lmout_s08_778 : LagrangeMoutCert := ⟨(1800000000000 : ℚ), (73 : ℚ) / 2500, (293 : ℚ) / 10000, 4, (1 : ℚ) / 7750333032639⟩
def lmout_s08_779 : LagrangeMoutCert := ⟨(1900000000000 : ℚ), (29 : ℚ) / 1000, (291 : ℚ) / 10000, 4, (1 : ℚ) / 8152835347523⟩
def lmout_s08_780 : LagrangeMoutCert := ⟨(2000000000000 : ℚ), (18 : ℚ) / 625, (289 : ℚ) / 10000, 4, (1 : ℚ) / 8554579122381⟩
def lmout_s08_781 : LagrangeMoutCert := ⟨(2100000000000 : ℚ), (287 : ℚ) / 10000, (18 : ℚ) / 625, 4, (1 : ℚ) / 8953360456834⟩
def lmout_s08_782 : LagrangeMoutCert := ⟨(2300000000000 : ℚ), (283 : ℚ) / 10000, (71 : ℚ) / 2500, 4, (1 : ℚ) / 9751921964279⟩
def lmout_s08_783 : LagrangeMoutCert := ⟨(2400000000000 : ℚ), (141 : ℚ) / 5000, (283 : ℚ) / 10000, 4, (1 : ℚ) / 10147434685846⟩
def lmout_s08_784 : LagrangeMoutCert := ⟨(2500000000000 : ℚ), (7 : ℚ) / 250, (281 : ℚ) / 10000, 4, (1 : ℚ) / 10545629830814⟩
def lmout_s08_785 : LagrangeMoutCert := ⟨(2600000000000 : ℚ), (279 : ℚ) / 10000, (7 : ℚ) / 250, 4, (1 : ℚ) / 10939275312358⟩
def lmout_s08_786 : LagrangeMoutCert := ⟨(2900000000000 : ℚ), (11 : ℚ) / 400, (69 : ℚ) / 2500, 4, (1 : ℚ) / 12121333033690⟩
def lmout_s08_787 : LagrangeMoutCert := ⟨(3000000000000 : ℚ), (137 : ℚ) / 5000, (11 : ℚ) / 400, 4, (1 : ℚ) / 12512718037778⟩
def lmout_s08_788 : LagrangeMoutCert := ⟨(3100000000000 : ℚ), (273 : ℚ) / 10000, (137 : ℚ) / 5000, 4, (1 : ℚ) / 12903735072285⟩
def lmout_s08_789 : LagrangeMoutCert := ⟨(3600000000000 : ℚ), (67 : ℚ) / 2500, (269 : ℚ) / 10000, 4, (1 : ℚ) / 14851220628501⟩
def lmout_s08_790 : LagrangeMoutCert := ⟨(4200000000000 : ℚ), (263 : ℚ) / 10000, (33 : ℚ) / 1250, 4, (1 : ℚ) / 17169388492165⟩
def lmout_s08_791 : LagrangeMoutCert := ⟨(4300000000000 : ℚ), (131 : ℚ) / 5000, (263 : ℚ) / 10000, 4, (1 : ℚ) / 17555058071623⟩
def lmout_s08_792 : LagrangeMoutCert := ⟨(5000000000000 : ℚ), (257 : ℚ) / 10000, (129 : ℚ) / 5000, 4, (1 : ℚ) / 20236538889105⟩
def lmout_s08_793 : LagrangeMoutCert := ⟨(5100000000000 : ℚ), (257 : ℚ) / 10000, (129 : ℚ) / 5000, 4, (1 : ℚ) / 20615480759910⟩
def lmout_s08_794 : LagrangeMoutCert := ⟨(7200000000000 : ℚ), (123 : ℚ) / 5000, (247 : ℚ) / 10000, 4, (1 : ℚ) / 28544962426460⟩
def lmout_s08_795 : LagrangeMoutCert := ⟨(13000000000000 : ℚ), (57 : ℚ) / 2500, (229 : ℚ) / 10000, 4, (1 : ℚ) / 49943354516279⟩
def lmout_s08_796 : LagrangeMoutCert := ⟨(14000000000000 : ℚ), (113 : ℚ) / 5000, (227 : ℚ) / 10000, 4, (1 : ℚ) / 53575717071412⟩
def lmout_s08_797 : LagrangeMoutCert := ⟨(16000000000000 : ℚ), (111 : ℚ) / 5000, (223 : ℚ) / 10000, 4, (1 : ℚ) / 60824304593022⟩
def lmout_s08_798 : LagrangeMoutCert := ⟨(19000000000000 : ℚ), (109 : ℚ) / 5000, (219 : ℚ) / 10000, 4, (1 : ℚ) / 71579521439621⟩
def lmout_s08_799 : LagrangeMoutCert := ⟨(21000000000000 : ℚ), (43 : ℚ) / 2000, (27 : ℚ) / 1250, 4, (1 : ℚ) / 78726780466043⟩
def lmout_s08_800 : LagrangeMoutCert := ⟨(28000000000000 : ℚ), (207 : ℚ) / 10000, (13 : ℚ) / 625, 4, (1 : ℚ) / 103537511437456⟩

def hw_r1_s08_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (28099 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 18517 20000 20137 10000 114103 100000 calc_s08_3)⟩, ⟨6, (160381 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 1763 2000 100793 50000 1151 1000 calc_s08_4)⟩, ⟨7, (23087 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 16469 20000 201859 100000 116289 100000 calc_s08_5)⟩, ⟨8, (53473 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 967 1250 202083 100000 117231 100000 calc_s08_6)⟩, ⟨9, (31101 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 202331 100000 59117 50000 calc_s08_7)⟩, ⟨10, (9087 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 202331 100000 59117 50000 calc_s08_7)⟩, ⟨11, 531, QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 202331 100000 59117 50000 calc_s08_7)⟩, ⟨12, (3103 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 10 14331 20000 202331 100000 59117 50000 calc_s08_7)⟩, ⟨13, (3627 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 10 1643 2500 101269 50000 744 625 calc_s08_8)⟩]
theorem hw_r1_s08_0_l0_i0_ok : hw_r1_s08_0_l0_i0.all (QuarticHWEntryIgnition.check 18 (63 / 50) (29 / 20) none) = true := by native_decide
def rpp_r1_s08_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (467 / 50000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e0 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (1919 / 100000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e1 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (1481 / 50000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e2 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (357 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (1 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ)⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e3 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (461 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (13 : ℚ) / 250⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (1 : ℚ) / 2048, (53 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (4 : ℚ) / 5⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e4 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (573 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (17 : ℚ) / 400⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (7 : ℚ) / 32768, (21 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e5 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (723 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e6 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (213 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e7 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (497 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e8 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e9 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (269 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e10 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (783 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e11 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (173 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (7 : ℚ) / 200⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2048, (1 : ℚ) / 512, (7 : ℚ) / 50⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (1 : ℚ)⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e12 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (103 / 1250), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (13 : ℚ) / 524288, (3 : ℚ) / 125⟩, ⟨(13 : ℚ) / 524288, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (27 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (5 : ℚ) / 131072, (29 : ℚ) / 1000⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (71 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(5 : ℚ) / 65536, (3 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (101 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (29 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (31 : ℚ) / 500⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (73 : ℚ) / 1000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (19 : ℚ) / 250⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (7 : ℚ) / 8192, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e13 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (483 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (21 : ℚ) / 500⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (6 : ℚ) / 125⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (107 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (29 : ℚ) / 500⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (119 : ℚ) / 2000⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (123 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (8 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 16384, (1 : ℚ) / 2048, (39 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (13 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e14 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e15 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (269 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e16 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (783 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e17 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (9 / 80), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (7 : ℚ) / 250⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (1 : ℚ) / 25⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (11 : ℚ) / 250⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (19 : ℚ) / 400⟩, ⟨(11 : ℚ) / 65536, (47 : ℚ) / 262144, (49 : ℚ) / 1000⟩, ⟨(47 : ℚ) / 262144, (25 : ℚ) / 131072, (1 : ℚ) / 20⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (13 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (111 : ℚ) / 2000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (33 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (41 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (83 : ℚ) / 500⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e18 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (653 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (71 : ℚ) / 2000⟩, ⟨(19 : ℚ) / 131072, (79 : ℚ) / 524288, (19 : ℚ) / 500⟩, ⟨(79 : ℚ) / 524288, (41 : ℚ) / 262144, (79 : ℚ) / 2000⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (83 : ℚ) / 2000⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (11 : ℚ) / 250⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (47 : ℚ) / 1000⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (23 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(23 : ℚ) / 65536, (13 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (8 : ℚ) / 125⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (77 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 16384, (25 : ℚ) / 32768, (83 : ℚ) / 1000⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (11 : ℚ) / 125⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (187 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (19 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e19 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (783 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e20 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (779 / 25000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e21 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (403 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e22 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (501 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e23 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (607 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e24 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (723 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e25 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (213 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e26 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (497 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e27 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e28 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (269 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e29 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (607 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e30 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (723 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e31 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (213 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e32 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (497 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e33 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e34 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (269 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e35 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (497 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e36 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e37 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (269 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e38 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (269 / 2000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e39 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (501 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e40 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (607 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e41 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (723 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e42 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (213 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e43 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (497 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e44 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e45 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (213 / 2500), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e46 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (497 / 5000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e47 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (1157 / 10000), ⟨[([⟨(19 : ℚ) / 25, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(19 : ℚ) / 25, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 50, (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (29 : ℚ) / 20, (0 : ℚ)⟩], [⟨(0 : ℚ), (19 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e48 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (2287 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e49 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (779 / 25000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e50 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (403 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e51 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (501 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e52 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (607 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e53 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (723 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e54 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (213 / 2500), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e55 = true := by native_decide
def rpp_r1_s08_0_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (497 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_0_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none rpp_r1_s08_0_l0_i0_e56 = true := by native_decide
def rpp_r1_s08_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s08_0_l0_i0_e0, rpp_r1_s08_0_l0_i0_e1, rpp_r1_s08_0_l0_i0_e2, rpp_r1_s08_0_l0_i0_e3, rpp_r1_s08_0_l0_i0_e4, rpp_r1_s08_0_l0_i0_e5, rpp_r1_s08_0_l0_i0_e6, rpp_r1_s08_0_l0_i0_e7, rpp_r1_s08_0_l0_i0_e8, rpp_r1_s08_0_l0_i0_e9, rpp_r1_s08_0_l0_i0_e10, rpp_r1_s08_0_l0_i0_e11, rpp_r1_s08_0_l0_i0_e12, rpp_r1_s08_0_l0_i0_e13, rpp_r1_s08_0_l0_i0_e14, rpp_r1_s08_0_l0_i0_e15, rpp_r1_s08_0_l0_i0_e16, rpp_r1_s08_0_l0_i0_e17, rpp_r1_s08_0_l0_i0_e18, rpp_r1_s08_0_l0_i0_e19, rpp_r1_s08_0_l0_i0_e20, rpp_r1_s08_0_l0_i0_e21, rpp_r1_s08_0_l0_i0_e22, rpp_r1_s08_0_l0_i0_e23, rpp_r1_s08_0_l0_i0_e24, rpp_r1_s08_0_l0_i0_e25, rpp_r1_s08_0_l0_i0_e26, rpp_r1_s08_0_l0_i0_e27, rpp_r1_s08_0_l0_i0_e28, rpp_r1_s08_0_l0_i0_e29, rpp_r1_s08_0_l0_i0_e30, rpp_r1_s08_0_l0_i0_e31, rpp_r1_s08_0_l0_i0_e32, rpp_r1_s08_0_l0_i0_e33, rpp_r1_s08_0_l0_i0_e34, rpp_r1_s08_0_l0_i0_e35, rpp_r1_s08_0_l0_i0_e36, rpp_r1_s08_0_l0_i0_e37, rpp_r1_s08_0_l0_i0_e38, rpp_r1_s08_0_l0_i0_e39, rpp_r1_s08_0_l0_i0_e40, rpp_r1_s08_0_l0_i0_e41, rpp_r1_s08_0_l0_i0_e42, rpp_r1_s08_0_l0_i0_e43, rpp_r1_s08_0_l0_i0_e44, rpp_r1_s08_0_l0_i0_e45, rpp_r1_s08_0_l0_i0_e46, rpp_r1_s08_0_l0_i0_e47, rpp_r1_s08_0_l0_i0_e48, rpp_r1_s08_0_l0_i0_e49, rpp_r1_s08_0_l0_i0_e50, rpp_r1_s08_0_l0_i0_e51, rpp_r1_s08_0_l0_i0_e52, rpp_r1_s08_0_l0_i0_e53, rpp_r1_s08_0_l0_i0_e54, rpp_r1_s08_0_l0_i0_e55, rpp_r1_s08_0_l0_i0_e56]
theorem rpp_r1_s08_0_l0_i0_ok : rpp_r1_s08_0_l0_i0.all (QuarticRppEntryIgnition.check 18 (63 / 50) (29 / 20) none) = true := by
  simp only [rpp_r1_s08_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s08_0_l0_i0_e0_ok, rpp_r1_s08_0_l0_i0_e1_ok, rpp_r1_s08_0_l0_i0_e2_ok, rpp_r1_s08_0_l0_i0_e3_ok, rpp_r1_s08_0_l0_i0_e4_ok, rpp_r1_s08_0_l0_i0_e5_ok, rpp_r1_s08_0_l0_i0_e6_ok, rpp_r1_s08_0_l0_i0_e7_ok, rpp_r1_s08_0_l0_i0_e8_ok, rpp_r1_s08_0_l0_i0_e9_ok, rpp_r1_s08_0_l0_i0_e10_ok, rpp_r1_s08_0_l0_i0_e11_ok, rpp_r1_s08_0_l0_i0_e12_ok, rpp_r1_s08_0_l0_i0_e13_ok, rpp_r1_s08_0_l0_i0_e14_ok, rpp_r1_s08_0_l0_i0_e15_ok, rpp_r1_s08_0_l0_i0_e16_ok, rpp_r1_s08_0_l0_i0_e17_ok, rpp_r1_s08_0_l0_i0_e18_ok, rpp_r1_s08_0_l0_i0_e19_ok, rpp_r1_s08_0_l0_i0_e20_ok, rpp_r1_s08_0_l0_i0_e21_ok, rpp_r1_s08_0_l0_i0_e22_ok, rpp_r1_s08_0_l0_i0_e23_ok, rpp_r1_s08_0_l0_i0_e24_ok, rpp_r1_s08_0_l0_i0_e25_ok, rpp_r1_s08_0_l0_i0_e26_ok, rpp_r1_s08_0_l0_i0_e27_ok, rpp_r1_s08_0_l0_i0_e28_ok, rpp_r1_s08_0_l0_i0_e29_ok, rpp_r1_s08_0_l0_i0_e30_ok, rpp_r1_s08_0_l0_i0_e31_ok, rpp_r1_s08_0_l0_i0_e32_ok, rpp_r1_s08_0_l0_i0_e33_ok, rpp_r1_s08_0_l0_i0_e34_ok, rpp_r1_s08_0_l0_i0_e35_ok, rpp_r1_s08_0_l0_i0_e36_ok, rpp_r1_s08_0_l0_i0_e37_ok, rpp_r1_s08_0_l0_i0_e38_ok, rpp_r1_s08_0_l0_i0_e39_ok, rpp_r1_s08_0_l0_i0_e40_ok, rpp_r1_s08_0_l0_i0_e41_ok, rpp_r1_s08_0_l0_i0_e42_ok, rpp_r1_s08_0_l0_i0_e43_ok, rpp_r1_s08_0_l0_i0_e44_ok, rpp_r1_s08_0_l0_i0_e45_ok, rpp_r1_s08_0_l0_i0_e46_ok, rpp_r1_s08_0_l0_i0_e47_ok, rpp_r1_s08_0_l0_i0_e48_ok, rpp_r1_s08_0_l0_i0_e49_ok, rpp_r1_s08_0_l0_i0_e50_ok, rpp_r1_s08_0_l0_i0_e51_ok, rpp_r1_s08_0_l0_i0_e52_ok, rpp_r1_s08_0_l0_i0_e53_ok, rpp_r1_s08_0_l0_i0_e54_ok, rpp_r1_s08_0_l0_i0_e55_ok, rpp_r1_s08_0_l0_i0_e56_ok]
def hw_r1_s08_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (75232 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 4213 4000 201117 100000 56427 50000 calc_s08_2)⟩, ⟨6, (169639 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 19729 20000 20137 10000 114103 100000 calc_s08_3)⟩, ⟨7, (96377 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 3711 4000 100793 50000 1151 1000 calc_s08_4)⟩, ⟨8, (13762 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 17041 20000 201859 100000 116289 100000 calc_s08_5)⟩, ⟨9, (7928 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 17041 20000 201859 100000 116289 100000 calc_s08_5)⟩, ⟨10, (18269 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 17041 20000 201859 100000 116289 100000 calc_s08_5)⟩, ⟨11, (5293 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 1569 2000 202083 100000 117231 100000 calc_s08_6)⟩, ⟨12, (6141 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 1569 2000 202083 100000 117231 100000 calc_s08_6)⟩, ⟨13, (1781 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 19 10 1569 2000 202083 100000 117231 100000 calc_s08_6)⟩]
theorem hw_r1_s08_1_l0_i0_ok : hw_r1_s08_1_l0_i0.all (QuarticHWEntryIgnition.check 18 (29 / 20) (7 / 4) none) = true := by native_decide
def rpp_r1_s08_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (927 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e0 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (381 / 20000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e1 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (147 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e2 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (357 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (6 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e3 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (461 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (13 : ℚ) / 250⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e4 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (573 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (17 : ℚ) / 400⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (5 : ℚ) / 8192, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e5 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (719 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e6 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (53 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e7 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (989 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e8 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e9 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (669 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e10 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (1559 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e11 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (173 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (7 : ℚ) / 200⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (99 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 32768, (13 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 4096, (5 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e12 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (103 / 1250), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (13 : ℚ) / 524288, (3 : ℚ) / 125⟩, ⟨(13 : ℚ) / 524288, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (27 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (5 : ℚ) / 131072, (29 : ℚ) / 1000⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (71 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (41 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (8 : ℚ) / 125⟩, ⟨(23 : ℚ) / 131072, (13 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (37 : ℚ) / 500⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (39 : ℚ) / 500⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (41 : ℚ) / 250⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e13 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (483 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 32768, (43 : ℚ) / 262144, (27 : ℚ) / 500⟩, ⟨(43 : ℚ) / 262144, (23 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (59 : ℚ) / 1000⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (61 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (31 : ℚ) / 500⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (33 : ℚ) / 500⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (139 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (5 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e14 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e15 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (669 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e16 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (1559 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e17 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (9 / 80), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (59 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (43 : ℚ) / 1000⟩, ⟨(5 : ℚ) / 32768, (43 : ℚ) / 262144, (23 : ℚ) / 500⟩, ⟨(43 : ℚ) / 262144, (89 : ℚ) / 524288, (6 : ℚ) / 125⟩, ⟨(89 : ℚ) / 524288, (23 : ℚ) / 131072, (49 : ℚ) / 1000⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (1 : ℚ) / 20⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (103 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (13 : ℚ) / 250⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (7 : ℚ) / 125⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (17 : ℚ) / 250⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (39 : ℚ) / 500⟩, ⟨(5 : ℚ) / 8192, (13 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 1024, (7 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e18 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (261 / 2000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (3 : ℚ) / 125⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (73 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (79 : ℚ) / 2000⟩, ⟨(23 : ℚ) / 131072, (13 : ℚ) / 65536, (21 : ℚ) / 500⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (1 : ℚ) / 20⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (27 : ℚ) / 500⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 16384, (17 : ℚ) / 32768, (33 : ℚ) / 500⟩, ⟨(17 : ℚ) / 32768, (5 : ℚ) / 8192, (9 : ℚ) / 125⟩, ⟨(5 : ℚ) / 8192, (23 : ℚ) / 32768, (39 : ℚ) / 500⟩, ⟨(23 : ℚ) / 32768, (13 : ℚ) / 16384, (21 : ℚ) / 250⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (11 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(11 : ℚ) / 8192, (7 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 4, (5 : ℚ) / 4, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e19 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (1559 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e20 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (777 / 25000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e21 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (401 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e22 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (499 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e23 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (151 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e24 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (719 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e25 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (53 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e26 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (989 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e27 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e28 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (669 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e29 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (151 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e30 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (719 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e31 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (53 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e32 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (989 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e33 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e34 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (669 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e35 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (989 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e36 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e37 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (669 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e38 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (669 / 5000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e39 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (499 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e40 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (151 / 2500), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e41 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (719 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e42 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (53 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e43 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (989 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e44 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e45 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (53 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e46 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (989 / 10000), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e47 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (72 / 625), ⟨[([⟨(19 : ℚ) / 20, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(19 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(9 : ℚ) / 20, (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 4, (0 : ℚ)⟩], [⟨(0 : ℚ), (5 : ℚ) / 4, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e48 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (72 / 3125), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e49 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (777 / 25000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e50 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (401 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e51 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (499 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e52 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (151 / 2500), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e53 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (719 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e54 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (53 / 625), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e55 = true := by native_decide
def rpp_r1_s08_1_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (989 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_1_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none rpp_r1_s08_1_l0_i0_e56 = true := by native_decide
def rpp_r1_s08_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s08_1_l0_i0_e0, rpp_r1_s08_1_l0_i0_e1, rpp_r1_s08_1_l0_i0_e2, rpp_r1_s08_1_l0_i0_e3, rpp_r1_s08_1_l0_i0_e4, rpp_r1_s08_1_l0_i0_e5, rpp_r1_s08_1_l0_i0_e6, rpp_r1_s08_1_l0_i0_e7, rpp_r1_s08_1_l0_i0_e8, rpp_r1_s08_1_l0_i0_e9, rpp_r1_s08_1_l0_i0_e10, rpp_r1_s08_1_l0_i0_e11, rpp_r1_s08_1_l0_i0_e12, rpp_r1_s08_1_l0_i0_e13, rpp_r1_s08_1_l0_i0_e14, rpp_r1_s08_1_l0_i0_e15, rpp_r1_s08_1_l0_i0_e16, rpp_r1_s08_1_l0_i0_e17, rpp_r1_s08_1_l0_i0_e18, rpp_r1_s08_1_l0_i0_e19, rpp_r1_s08_1_l0_i0_e20, rpp_r1_s08_1_l0_i0_e21, rpp_r1_s08_1_l0_i0_e22, rpp_r1_s08_1_l0_i0_e23, rpp_r1_s08_1_l0_i0_e24, rpp_r1_s08_1_l0_i0_e25, rpp_r1_s08_1_l0_i0_e26, rpp_r1_s08_1_l0_i0_e27, rpp_r1_s08_1_l0_i0_e28, rpp_r1_s08_1_l0_i0_e29, rpp_r1_s08_1_l0_i0_e30, rpp_r1_s08_1_l0_i0_e31, rpp_r1_s08_1_l0_i0_e32, rpp_r1_s08_1_l0_i0_e33, rpp_r1_s08_1_l0_i0_e34, rpp_r1_s08_1_l0_i0_e35, rpp_r1_s08_1_l0_i0_e36, rpp_r1_s08_1_l0_i0_e37, rpp_r1_s08_1_l0_i0_e38, rpp_r1_s08_1_l0_i0_e39, rpp_r1_s08_1_l0_i0_e40, rpp_r1_s08_1_l0_i0_e41, rpp_r1_s08_1_l0_i0_e42, rpp_r1_s08_1_l0_i0_e43, rpp_r1_s08_1_l0_i0_e44, rpp_r1_s08_1_l0_i0_e45, rpp_r1_s08_1_l0_i0_e46, rpp_r1_s08_1_l0_i0_e47, rpp_r1_s08_1_l0_i0_e48, rpp_r1_s08_1_l0_i0_e49, rpp_r1_s08_1_l0_i0_e50, rpp_r1_s08_1_l0_i0_e51, rpp_r1_s08_1_l0_i0_e52, rpp_r1_s08_1_l0_i0_e53, rpp_r1_s08_1_l0_i0_e54, rpp_r1_s08_1_l0_i0_e55, rpp_r1_s08_1_l0_i0_e56]
theorem rpp_r1_s08_1_l0_i0_ok : rpp_r1_s08_1_l0_i0.all (QuarticRppEntryIgnition.check 18 (29 / 20) (7 / 4) none) = true := by
  simp only [rpp_r1_s08_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s08_1_l0_i0_e0_ok, rpp_r1_s08_1_l0_i0_e1_ok, rpp_r1_s08_1_l0_i0_e2_ok, rpp_r1_s08_1_l0_i0_e3_ok, rpp_r1_s08_1_l0_i0_e4_ok, rpp_r1_s08_1_l0_i0_e5_ok, rpp_r1_s08_1_l0_i0_e6_ok, rpp_r1_s08_1_l0_i0_e7_ok, rpp_r1_s08_1_l0_i0_e8_ok, rpp_r1_s08_1_l0_i0_e9_ok, rpp_r1_s08_1_l0_i0_e10_ok, rpp_r1_s08_1_l0_i0_e11_ok, rpp_r1_s08_1_l0_i0_e12_ok, rpp_r1_s08_1_l0_i0_e13_ok, rpp_r1_s08_1_l0_i0_e14_ok, rpp_r1_s08_1_l0_i0_e15_ok, rpp_r1_s08_1_l0_i0_e16_ok, rpp_r1_s08_1_l0_i0_e17_ok, rpp_r1_s08_1_l0_i0_e18_ok, rpp_r1_s08_1_l0_i0_e19_ok, rpp_r1_s08_1_l0_i0_e20_ok, rpp_r1_s08_1_l0_i0_e21_ok, rpp_r1_s08_1_l0_i0_e22_ok, rpp_r1_s08_1_l0_i0_e23_ok, rpp_r1_s08_1_l0_i0_e24_ok, rpp_r1_s08_1_l0_i0_e25_ok, rpp_r1_s08_1_l0_i0_e26_ok, rpp_r1_s08_1_l0_i0_e27_ok, rpp_r1_s08_1_l0_i0_e28_ok, rpp_r1_s08_1_l0_i0_e29_ok, rpp_r1_s08_1_l0_i0_e30_ok, rpp_r1_s08_1_l0_i0_e31_ok, rpp_r1_s08_1_l0_i0_e32_ok, rpp_r1_s08_1_l0_i0_e33_ok, rpp_r1_s08_1_l0_i0_e34_ok, rpp_r1_s08_1_l0_i0_e35_ok, rpp_r1_s08_1_l0_i0_e36_ok, rpp_r1_s08_1_l0_i0_e37_ok, rpp_r1_s08_1_l0_i0_e38_ok, rpp_r1_s08_1_l0_i0_e39_ok, rpp_r1_s08_1_l0_i0_e40_ok, rpp_r1_s08_1_l0_i0_e41_ok, rpp_r1_s08_1_l0_i0_e42_ok, rpp_r1_s08_1_l0_i0_e43_ok, rpp_r1_s08_1_l0_i0_e44_ok, rpp_r1_s08_1_l0_i0_e45_ok, rpp_r1_s08_1_l0_i0_e46_ok, rpp_r1_s08_1_l0_i0_e47_ok, rpp_r1_s08_1_l0_i0_e48_ok, rpp_r1_s08_1_l0_i0_e49_ok, rpp_r1_s08_1_l0_i0_e50_ok, rpp_r1_s08_1_l0_i0_e51_ok, rpp_r1_s08_1_l0_i0_e52_ok, rpp_r1_s08_1_l0_i0_e53_ok, rpp_r1_s08_1_l0_i0_e54_ok, rpp_r1_s08_1_l0_i0_e55_ok, rpp_r1_s08_1_l0_i0_e56_ok]
def hw_r1_s08_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (166411 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 13 10 25213 20000 200803 100000 11121 10000 calc_s08_0)⟩, ⟨6, (18477 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 27 20 24051 20000 200969 100000 3503 3125 calc_s08_1)⟩, ⟨7, (51691 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 5 22983 20000 201117 100000 56427 50000 calc_s08_2)⟩, ⟨8, (58207 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 5271 5000 20137 10000 114103 100000 calc_s08_3)⟩, ⟨9, (16491 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 3 2 5271 5000 20137 10000 114103 100000 calc_s08_3)⟩, ⟨10, (4701 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 100793 50000 1151 1000 calc_s08_4)⟩, ⟨11, (2684 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 100793 50000 1151 1000 calc_s08_4)⟩, ⟨12, (613 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 8 5 19449 20000 100793 50000 1151 1000 calc_s08_4)⟩, ⟨13, (879 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 7 4 8577 10000 201859 100000 116289 100000 calc_s08_5)⟩]
theorem hw_r1_s08_2_l0_i0_ok : hw_r1_s08_2_l0_i0.all (QuarticHWEntryIgnition.check 18 (7 / 4) (21 / 10) none) = true := by native_decide
def rpp_r1_s08_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 18, (921 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e0 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 18, (473 / 25000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e1 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 18, (73 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e2 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 18, (399 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e3 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 18, (461 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 524288, (0 : ℚ)⟩, ⟨(1 : ℚ) / 524288, (1 : ℚ) / 262144, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (1 : ℚ) / 32768, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (13 : ℚ) / 250⟩, ⟨(1 : ℚ) / 16384, (5 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4096, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (1 : ℚ)⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e4 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 18, (573 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 262144, (0 : ℚ)⟩, ⟨(1 : ℚ) / 262144, (1 : ℚ) / 131072, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (79 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 32768, (9 : ℚ) / 262144, (17 : ℚ) / 400⟩, ⟨(9 : ℚ) / 262144, (5 : ℚ) / 131072, (11 : ℚ) / 250⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(5 : ℚ) / 32768, (1 : ℚ) / 4096, (9 : ℚ) / 100⟩, ⟨(1 : ℚ) / 4096, (5 : ℚ) / 8192, (3 : ℚ) / 25⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e5 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (179 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e6 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (843 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e7 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (197 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e8 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e9 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1331 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e10 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 12, 5, (97 / 625), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e11 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 7, 18, (173 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (7 : ℚ) / 262144, (3 : ℚ) / 100⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (4 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (3 : ℚ) / 65536, (7 : ℚ) / 200⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (1 : ℚ) / 25⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (99 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 65536, (5 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 32768, (13 : ℚ) / 65536, (39 : ℚ) / 500⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (2 : ℚ) / 25⟩, ⟨(1 : ℚ) / 4096, (5 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e12 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 8, 18, (103 / 1250), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 131072, (0 : ℚ)⟩, ⟨(1 : ℚ) / 131072, (1 : ℚ) / 65536, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 65536, (3 : ℚ) / 131072, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 131072, (13 : ℚ) / 524288, (3 : ℚ) / 125⟩, ⟨(13 : ℚ) / 524288, (7 : ℚ) / 262144, (13 : ℚ) / 500⟩, ⟨(7 : ℚ) / 262144, (1 : ℚ) / 32768, (27 : ℚ) / 1000⟩, ⟨(1 : ℚ) / 32768, (5 : ℚ) / 131072, (29 : ℚ) / 1000⟩, ⟨(5 : ℚ) / 131072, (3 : ℚ) / 65536, (4 : ℚ) / 125⟩, ⟨(3 : ℚ) / 65536, (1 : ℚ) / 16384, (71 : ℚ) / 2000⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (41 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (27 : ℚ) / 500⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (8 : ℚ) / 125⟩, ⟨(23 : ℚ) / 131072, (13 : ℚ) / 65536, (139 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (37 : ℚ) / 500⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (39 : ℚ) / 500⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (2 : ℚ) / 25⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (1 : ℚ) / 256, (41 : ℚ) / 250⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e13 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 9, 18, (483 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (2 : ℚ) / 125⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (3 : ℚ) / 125⟩, ⟨(1 : ℚ) / 16384, (11 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(11 : ℚ) / 131072, (7 : ℚ) / 65536, (1 : ℚ) / 25⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 32768, (43 : ℚ) / 262144, (27 : ℚ) / 500⟩, ⟨(43 : ℚ) / 262144, (23 : ℚ) / 131072, (7 : ℚ) / 125⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (59 : ℚ) / 1000⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (121 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (31 : ℚ) / 500⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (33 : ℚ) / 500⟩, ⟨(1 : ℚ) / 4096, (11 : ℚ) / 32768, (139 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (2 : ℚ) / 25⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (9 : ℚ) / 100⟩, ⟨(5 : ℚ) / 8192, (1 : ℚ) / 1024, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 1024, (5 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (1 : ℚ)⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e14 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e15 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1331 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e16 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 12, 8, (97 / 625), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e17 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 10, 18, (9 / 80), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (59 : ℚ) / 2000⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (19 : ℚ) / 500⟩, ⟨(17 : ℚ) / 131072, (5 : ℚ) / 32768, (17 : ℚ) / 400⟩, ⟨(5 : ℚ) / 32768, (43 : ℚ) / 262144, (23 : ℚ) / 500⟩, ⟨(43 : ℚ) / 262144, (89 : ℚ) / 524288, (6 : ℚ) / 125⟩, ⟨(89 : ℚ) / 524288, (23 : ℚ) / 131072, (49 : ℚ) / 1000⟩, ⟨(23 : ℚ) / 131072, (49 : ℚ) / 262144, (99 : ℚ) / 2000⟩, ⟨(49 : ℚ) / 262144, (13 : ℚ) / 65536, (103 : ℚ) / 2000⟩, ⟨(13 : ℚ) / 65536, (29 : ℚ) / 131072, (13 : ℚ) / 250⟩, ⟨(29 : ℚ) / 131072, (1 : ℚ) / 4096, (7 : ℚ) / 125⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (29 : ℚ) / 500⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (3 : ℚ) / 50⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (17 : ℚ) / 250⟩, ⟨(7 : ℚ) / 16384, (5 : ℚ) / 8192, (31 : ℚ) / 400⟩, ⟨(5 : ℚ) / 8192, (13 : ℚ) / 16384, (9 : ℚ) / 100⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 1024, (7 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (9 : ℚ) / 10⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e18 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 11, 18, (261 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (7 : ℚ) / 65536, (3 : ℚ) / 125⟩, ⟨(7 : ℚ) / 65536, (17 : ℚ) / 131072, (3 : ℚ) / 100⟩, ⟨(17 : ℚ) / 131072, (37 : ℚ) / 262144, (9 : ℚ) / 250⟩, ⟨(37 : ℚ) / 262144, (5 : ℚ) / 32768, (3 : ℚ) / 80⟩, ⟨(5 : ℚ) / 32768, (23 : ℚ) / 131072, (39 : ℚ) / 1000⟩, ⟨(23 : ℚ) / 131072, (13 : ℚ) / 65536, (21 : ℚ) / 500⟩, ⟨(13 : ℚ) / 65536, (1 : ℚ) / 4096, (11 : ℚ) / 250⟩, ⟨(1 : ℚ) / 4096, (19 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(19 : ℚ) / 65536, (11 : ℚ) / 32768, (27 : ℚ) / 500⟩, ⟨(11 : ℚ) / 32768, (7 : ℚ) / 16384, (29 : ℚ) / 500⟩, ⟨(7 : ℚ) / 16384, (17 : ℚ) / 32768, (8 : ℚ) / 125⟩, ⟨(17 : ℚ) / 32768, (5 : ℚ) / 8192, (9 : ℚ) / 125⟩, ⟨(5 : ℚ) / 8192, (23 : ℚ) / 32768, (39 : ℚ) / 500⟩, ⟨(23 : ℚ) / 32768, (13 : ℚ) / 16384, (21 : ℚ) / 250⟩, ⟨(13 : ℚ) / 16384, (1 : ℚ) / 1024, (11 : ℚ) / 125⟩, ⟨(1 : ℚ) / 1024, (11 : ℚ) / 8192, (49 : ℚ) / 500⟩, ⟨(11 : ℚ) / 8192, (7 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(7 : ℚ) / 4096, (5 : ℚ) / 2048, (13 : ℚ) / 100⟩, ⟨(5 : ℚ) / 2048, (1 : ℚ) / 256, (3 : ℚ) / 20⟩, ⟨(1 : ℚ) / 256, (1 : ℚ) / 64, (19 : ℚ) / 100⟩, ⟨(1 : ℚ) / 64, (1 : ℚ) / 16, (7 : ℚ) / 20⟩, ⟨(1 : ℚ) / 16, (1 : ℚ) / 4, (3 : ℚ) / 4⟩, ⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e19 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 12, 10, (97 / 625), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e20 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (3097 / 100000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e21 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (399 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e22 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (31 / 625), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e23 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (301 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e24 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (179 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e25 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (843 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e26 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (197 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e27 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 1, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e28 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 11, 1, (1331 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e29 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (301 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e30 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 7, 4, (179 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e31 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 8, 4, (843 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e32 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 9, 4, (197 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e33 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 10, 4, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e34 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 11, 4, (1331 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e35 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (197 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e36 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e37 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 11, 7, (1331 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e38 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1331 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e39 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (31 / 625), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e40 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (301 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e41 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (179 / 2500), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e42_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e42 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (843 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e43_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e43 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (197 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e44_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e44 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 10, 3, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e45_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e45 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (843 / 10000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e46_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e46 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e47 : QuarticRppEntryIgnition := ⟨.tang, 9, 6, (197 / 2000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e47_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e47 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e48 : QuarticRppEntryIgnition := ⟨.tang, 10, 6, (573 / 5000), ⟨[([⟨(5 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(5 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(3 : ℚ) / 4, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(3 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(1 : ℚ) / 4, (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (21 : ℚ) / 10, (0 : ℚ)⟩], [⟨(0 : ℚ), (8 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e48_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e48 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e49 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (117 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e49_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e49 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e50 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (3097 / 100000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e50_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e50 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e51 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (399 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e51_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e51 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e52 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (31 / 625), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e52_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e52 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e53 : QuarticRppEntryIgnition := ⟨.tang, 6, 0, (301 / 5000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e53_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e53 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e54 : QuarticRppEntryIgnition := ⟨.tang, 7, 0, (179 / 2500), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e54_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e54 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e55 : QuarticRppEntryIgnition := ⟨.tang, 8, 0, (843 / 10000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e55_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e55 = true := by native_decide
def rpp_r1_s08_2_l0_i0_e56 : QuarticRppEntryIgnition := ⟨.tang, 9, 0, (197 / 2000), ⟨[]⟩⟩
private theorem rpp_r1_s08_2_l0_i0_e56_ok : QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none rpp_r1_s08_2_l0_i0_e56 = true := by native_decide
def rpp_r1_s08_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r1_s08_2_l0_i0_e0, rpp_r1_s08_2_l0_i0_e1, rpp_r1_s08_2_l0_i0_e2, rpp_r1_s08_2_l0_i0_e3, rpp_r1_s08_2_l0_i0_e4, rpp_r1_s08_2_l0_i0_e5, rpp_r1_s08_2_l0_i0_e6, rpp_r1_s08_2_l0_i0_e7, rpp_r1_s08_2_l0_i0_e8, rpp_r1_s08_2_l0_i0_e9, rpp_r1_s08_2_l0_i0_e10, rpp_r1_s08_2_l0_i0_e11, rpp_r1_s08_2_l0_i0_e12, rpp_r1_s08_2_l0_i0_e13, rpp_r1_s08_2_l0_i0_e14, rpp_r1_s08_2_l0_i0_e15, rpp_r1_s08_2_l0_i0_e16, rpp_r1_s08_2_l0_i0_e17, rpp_r1_s08_2_l0_i0_e18, rpp_r1_s08_2_l0_i0_e19, rpp_r1_s08_2_l0_i0_e20, rpp_r1_s08_2_l0_i0_e21, rpp_r1_s08_2_l0_i0_e22, rpp_r1_s08_2_l0_i0_e23, rpp_r1_s08_2_l0_i0_e24, rpp_r1_s08_2_l0_i0_e25, rpp_r1_s08_2_l0_i0_e26, rpp_r1_s08_2_l0_i0_e27, rpp_r1_s08_2_l0_i0_e28, rpp_r1_s08_2_l0_i0_e29, rpp_r1_s08_2_l0_i0_e30, rpp_r1_s08_2_l0_i0_e31, rpp_r1_s08_2_l0_i0_e32, rpp_r1_s08_2_l0_i0_e33, rpp_r1_s08_2_l0_i0_e34, rpp_r1_s08_2_l0_i0_e35, rpp_r1_s08_2_l0_i0_e36, rpp_r1_s08_2_l0_i0_e37, rpp_r1_s08_2_l0_i0_e38, rpp_r1_s08_2_l0_i0_e39, rpp_r1_s08_2_l0_i0_e40, rpp_r1_s08_2_l0_i0_e41, rpp_r1_s08_2_l0_i0_e42, rpp_r1_s08_2_l0_i0_e43, rpp_r1_s08_2_l0_i0_e44, rpp_r1_s08_2_l0_i0_e45, rpp_r1_s08_2_l0_i0_e46, rpp_r1_s08_2_l0_i0_e47, rpp_r1_s08_2_l0_i0_e48, rpp_r1_s08_2_l0_i0_e49, rpp_r1_s08_2_l0_i0_e50, rpp_r1_s08_2_l0_i0_e51, rpp_r1_s08_2_l0_i0_e52, rpp_r1_s08_2_l0_i0_e53, rpp_r1_s08_2_l0_i0_e54, rpp_r1_s08_2_l0_i0_e55, rpp_r1_s08_2_l0_i0_e56]
theorem rpp_r1_s08_2_l0_i0_ok : rpp_r1_s08_2_l0_i0.all (QuarticRppEntryIgnition.check 18 (7 / 4) (21 / 10) none) = true := by
  simp only [rpp_r1_s08_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r1_s08_2_l0_i0_e0_ok, rpp_r1_s08_2_l0_i0_e1_ok, rpp_r1_s08_2_l0_i0_e2_ok, rpp_r1_s08_2_l0_i0_e3_ok, rpp_r1_s08_2_l0_i0_e4_ok, rpp_r1_s08_2_l0_i0_e5_ok, rpp_r1_s08_2_l0_i0_e6_ok, rpp_r1_s08_2_l0_i0_e7_ok, rpp_r1_s08_2_l0_i0_e8_ok, rpp_r1_s08_2_l0_i0_e9_ok, rpp_r1_s08_2_l0_i0_e10_ok, rpp_r1_s08_2_l0_i0_e11_ok, rpp_r1_s08_2_l0_i0_e12_ok, rpp_r1_s08_2_l0_i0_e13_ok, rpp_r1_s08_2_l0_i0_e14_ok, rpp_r1_s08_2_l0_i0_e15_ok, rpp_r1_s08_2_l0_i0_e16_ok, rpp_r1_s08_2_l0_i0_e17_ok, rpp_r1_s08_2_l0_i0_e18_ok, rpp_r1_s08_2_l0_i0_e19_ok, rpp_r1_s08_2_l0_i0_e20_ok, rpp_r1_s08_2_l0_i0_e21_ok, rpp_r1_s08_2_l0_i0_e22_ok, rpp_r1_s08_2_l0_i0_e23_ok, rpp_r1_s08_2_l0_i0_e24_ok, rpp_r1_s08_2_l0_i0_e25_ok, rpp_r1_s08_2_l0_i0_e26_ok, rpp_r1_s08_2_l0_i0_e27_ok, rpp_r1_s08_2_l0_i0_e28_ok, rpp_r1_s08_2_l0_i0_e29_ok, rpp_r1_s08_2_l0_i0_e30_ok, rpp_r1_s08_2_l0_i0_e31_ok, rpp_r1_s08_2_l0_i0_e32_ok, rpp_r1_s08_2_l0_i0_e33_ok, rpp_r1_s08_2_l0_i0_e34_ok, rpp_r1_s08_2_l0_i0_e35_ok, rpp_r1_s08_2_l0_i0_e36_ok, rpp_r1_s08_2_l0_i0_e37_ok, rpp_r1_s08_2_l0_i0_e38_ok, rpp_r1_s08_2_l0_i0_e39_ok, rpp_r1_s08_2_l0_i0_e40_ok, rpp_r1_s08_2_l0_i0_e41_ok, rpp_r1_s08_2_l0_i0_e42_ok, rpp_r1_s08_2_l0_i0_e43_ok, rpp_r1_s08_2_l0_i0_e44_ok, rpp_r1_s08_2_l0_i0_e45_ok, rpp_r1_s08_2_l0_i0_e46_ok, rpp_r1_s08_2_l0_i0_e47_ok, rpp_r1_s08_2_l0_i0_e48_ok, rpp_r1_s08_2_l0_i0_e49_ok, rpp_r1_s08_2_l0_i0_e50_ok, rpp_r1_s08_2_l0_i0_e51_ok, rpp_r1_s08_2_l0_i0_e52_ok, rpp_r1_s08_2_l0_i0_e53_ok, rpp_r1_s08_2_l0_i0_e54_ok, rpp_r1_s08_2_l0_i0_e55_ok, rpp_r1_s08_2_l0_i0_e56_ok]
end LonelyRunner.StagedCellsN2Delta19
