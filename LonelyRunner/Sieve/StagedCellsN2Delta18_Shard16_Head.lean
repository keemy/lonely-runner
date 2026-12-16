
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

def calc_s16_0 : QuarticCalcNegCert := ⟨(2439 : ℚ) / 50000, (4881 : ℚ) / 100000, 8, (39333 : ℚ) / 50000, (7867 : ℚ) / 10000, 4, (1 : ℚ), (1 : ℚ), 4⟩
def calc_s16_1 : QuarticCalcNegCert := ⟨(559 : ℚ) / 4000, (6989 : ℚ) / 50000, 8, (7291 : ℚ) / 10000, (4557 : ℚ) / 6250, 4, (49283 : ℚ) / 50000, (9857 : ℚ) / 10000, 4⟩
def calc_s16_2 : QuarticCalcNegCert := ⟨(18231 : ℚ) / 100000, (9117 : ℚ) / 50000, 8, (17837 : ℚ) / 25000, (1427 : ℚ) / 2000, 4, (47561 : ℚ) / 50000, (47563 : ℚ) / 50000, 4⟩
def calc_s16_3 : QuarticCalcNegCert := ⟨(22313 : ℚ) / 100000, (5579 : ℚ) / 25000, 8, (2192 : ℚ) / 3125, (35073 : ℚ) / 50000, 4, (23147 : ℚ) / 25000, (5787 : ℚ) / 6250, 4⟩
def calc_s16_4 : QuarticCalcPosCert := ⟨(0 : ℚ), (0 : ℚ), 1, false, (11111 : ℚ) / 12500, (8889 : ℚ) / 10000, 4⟩
def lmin_s16_0 : LagrangeMinCert := ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), 1, (1 : ℚ)⟩
def lmin_s16_1 : LagrangeMinCert := ⟨(1 : ℚ), (1 : ℚ), (1 : ℚ), 2, (14 : ℚ) / 23⟩
def lmin_s16_2 : LagrangeMinCert := ⟨(3 : ℚ) / 2, (1 : ℚ), (1 : ℚ), 4, (9 : ℚ) / 19⟩
def lmin_s16_3 : LagrangeMinCert := ⟨(2 : ℚ), (1 : ℚ), (1 : ℚ), 4, (7 : ℚ) / 19⟩
def lmin_s16_4 : LagrangeMinCert := ⟨(5 : ℚ) / 2, (125 : ℚ) / 128, (63 : ℚ) / 64, 4, (9 : ℚ) / 29⟩
def lmin_s16_5 : LagrangeMinCert := ⟨(115 : ℚ), (75 : ℚ) / 128, (19 : ℚ) / 32, 4, (1 : ℚ) / 177⟩
def lmin_s16_6 : LagrangeMinCert := ⟨(159 : ℚ), (9 : ℚ) / 16, (73 : ℚ) / 128, 4, (1 : ℚ) / 247⟩
def lmin_s16_7 : LagrangeMinCert := ⟨(270 : ℚ), (67 : ℚ) / 128, (17 : ℚ) / 32, 4, (1 : ℚ) / 426⟩
def lmin_s16_8 : LagrangeMinCert := ⟨(290 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 460⟩
def lmin_s16_9 : LagrangeMinCert := ⟨(300 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 475⟩
def lmin_s16_10 : LagrangeMinCert := ⟨(310 : ℚ), (33 : ℚ) / 64, (67 : ℚ) / 128, 4, (1 : ℚ) / 491⟩
def lmin_s16_11 : LagrangeMinCert := ⟨(320 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 510⟩
def lmin_s16_12 : LagrangeMinCert := ⟨(330 : ℚ), (65 : ℚ) / 128, (33 : ℚ) / 64, 4, (1 : ℚ) / 525⟩
def lmin_s16_13 : LagrangeMinCert := ⟨(370 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 590⟩
def lmin_s16_14 : LagrangeMinCert := ⟨(380 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 4, (1 : ℚ) / 606⟩
def lmin_s16_15 : LagrangeMinCert := ⟨(440 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 704⟩
def lmin_s16_16 : LagrangeMinCert := ⟨(450 : ℚ), (63 : ℚ) / 128, (1 : ℚ) / 2, 4, (1 : ℚ) / 720⟩
def lmin_s16_17 : LagrangeMinCert := ⟨(500 : ℚ), (31 : ℚ) / 64, (63 : ℚ) / 128, 4, (1 : ℚ) / 802⟩
def lmin_s16_18 : LagrangeMinCert := ⟨(520 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 839⟩
def lmin_s16_19 : LagrangeMinCert := ⟨(530 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 854⟩
def lmin_s16_20 : LagrangeMinCert := ⟨(550 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 885⟩
def lmin_s16_21 : LagrangeMinCert := ⟨(560 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 4, (1 : ℚ) / 901⟩
def lmin_s16_22 : LagrangeMinCert := ⟨(580 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 939⟩
def lmin_s16_23 : LagrangeMinCert := ⟨(610 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 985⟩
def lmin_s16_24 : LagrangeMinCert := ⟨(620 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1001⟩
def lmin_s16_25 : LagrangeMinCert := ⟨(630 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1017⟩
def lmin_s16_26 : LagrangeMinCert := ⟨(650 : ℚ), (15 : ℚ) / 32, (61 : ℚ) / 128, 4, (1 : ℚ) / 1050⟩
def lmin_s16_27 : LagrangeMinCert := ⟨(670 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1087⟩
def lmin_s16_28 : LagrangeMinCert := ⟨(690 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1118⟩
def lmin_s16_29 : LagrangeMinCert := ⟨(700 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1134⟩
def lmin_s16_30 : LagrangeMinCert := ⟨(720 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1166⟩
def lmin_s16_31 : LagrangeMinCert := ⟨(730 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1182⟩
def lmin_s16_32 : LagrangeMinCert := ⟨(740 : ℚ), (59 : ℚ) / 128, (15 : ℚ) / 32, 4, (1 : ℚ) / 1199⟩
def lmin_s16_33 : LagrangeMinCert := ⟨(770 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1253⟩
def lmin_s16_34 : LagrangeMinCert := ⟨(790 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1284⟩
def lmin_s16_35 : LagrangeMinCert := ⟨(810 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1316⟩
def lmin_s16_36 : LagrangeMinCert := ⟨(820 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1332⟩
def lmin_s16_37 : LagrangeMinCert := ⟨(830 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1348⟩
def lmin_s16_38 : LagrangeMinCert := ⟨(850 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 4, (1 : ℚ) / 1381⟩
def lmin_s16_39 : LagrangeMinCert := ⟨(870 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1421⟩
def lmin_s16_40 : LagrangeMinCert := ⟨(890 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1451⟩
def lmin_s16_41 : LagrangeMinCert := ⟨(900 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1467⟩
def lmin_s16_42 : LagrangeMinCert := ⟨(910 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1483⟩
def lmin_s16_43 : LagrangeMinCert := ⟨(940 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1531⟩
def lmin_s16_44 : LagrangeMinCert := ⟨(950 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1548⟩
def lmin_s16_45 : LagrangeMinCert := ⟨(960 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 4, (1 : ℚ) / 1564⟩
def lmin_s16_46 : LagrangeMinCert := ⟨(980 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1607⟩
def lmin_s16_47 : LagrangeMinCert := ⟨(1000 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1637⟩
def lmin_s16_48 : LagrangeMinCert := ⟨(1100 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 4, (1 : ℚ) / 1798⟩
def lmin_s16_49 : LagrangeMinCert := ⟨(1200 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 4, (1 : ℚ) / 1967⟩
def lmin_s16_50 : LagrangeMinCert := ⟨(1300 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2143⟩
def lmin_s16_51 : LagrangeMinCert := ⟨(1400 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 4, (1 : ℚ) / 2300⟩
def lmin_s16_52 : LagrangeMinCert := ⟨(1500 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2480⟩
def lmin_s16_53 : LagrangeMinCert := ⟨(1600 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 4, (1 : ℚ) / 2636⟩
def lmin_s16_54 : LagrangeMinCert := ⟨(1700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2824⟩
def lmin_s16_55 : LagrangeMinCert := ⟨(1800 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 2977⟩
def lmin_s16_56 : LagrangeMinCert := ⟨(1900 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 4, (1 : ℚ) / 3138⟩
def lmin_s16_57 : LagrangeMinCert := ⟨(2100 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3482⟩
def lmin_s16_58 : LagrangeMinCert := ⟨(2200 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 4, (1 : ℚ) / 3643⟩
def lmin_s16_59 : LagrangeMinCert := ⟨(2300 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3841⟩
def lmin_s16_60 : LagrangeMinCert := ⟨(2400 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 3993⟩
def lmin_s16_61 : LagrangeMinCert := ⟨(2500 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4152⟩
def lmin_s16_62 : LagrangeMinCert := ⟨(2600 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 4, (1 : ℚ) / 4317⟩
def lmin_s16_63 : LagrangeMinCert := ⟨(2700 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4517⟩
def lmin_s16_64 : LagrangeMinCert := ⟨(2800 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4671⟩
def lmin_s16_65 : LagrangeMinCert := ⟨(3000 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 4993⟩
def lmin_s16_66 : LagrangeMinCert := ⟨(3100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 4, (1 : ℚ) / 5162⟩
def lmin_s16_67 : LagrangeMinCert := ⟨(3200 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5361⟩
def lmin_s16_68 : LagrangeMinCert := ⟨(3300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5516⟩
def lmin_s16_69 : LagrangeMinCert := ⟨(3400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5675⟩
def lmin_s16_70 : LagrangeMinCert := ⟨(3500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 5838⟩
def lmin_s16_71 : LagrangeMinCert := ⟨(3600 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 4, (1 : ℚ) / 6007⟩
def lmin_s16_72 : LagrangeMinCert := ⟨(3700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6223⟩
def lmin_s16_73 : LagrangeMinCert := ⟨(3800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6375⟩
def lmin_s16_74 : LagrangeMinCert := ⟨(4000 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6691⟩
def lmin_s16_75 : LagrangeMinCert := ⟨(4100 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 6854⟩
def lmin_s16_76 : LagrangeMinCert := ⟨(4200 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 4, (1 : ℚ) / 7022⟩
def lmin_s16_77 : LagrangeMinCert := ⟨(4300 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7260⟩
def lmin_s16_78 : LagrangeMinCert := ⟨(4400 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7410⟩
def lmin_s16_79 : LagrangeMinCert := ⟨(4600 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7720⟩
def lmin_s16_80 : LagrangeMinCert := ⟨(4700 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 7880⟩
def lmin_s16_81 : LagrangeMinCert := ⟨(4900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 4, (1 : ℚ) / 8209⟩
def lmin_s16_82 : LagrangeMinCert := ⟨(5100 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8628⟩
def lmin_s16_83 : LagrangeMinCert := ⟨(5200 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8778⟩
def lmin_s16_84 : LagrangeMinCert := ⟨(5300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 8931⟩
def lmin_s16_85 : LagrangeMinCert := ⟨(5500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9244⟩
def lmin_s16_86 : LagrangeMinCert := ⟨(5600 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9405⟩
def lmin_s16_87 : LagrangeMinCert := ⟨(5900 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 4, (1 : ℚ) / 9905⟩
def lmin_s16_88 : LagrangeMinCert := ⟨(6000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10183⟩
def lmin_s16_89 : LagrangeMinCert := ⟨(6200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10483⟩
def lmin_s16_90 : LagrangeMinCert := ⟨(6300 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10636⟩
def lmin_s16_91 : LagrangeMinCert := ⟨(6400 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10792⟩
def lmin_s16_92 : LagrangeMinCert := ⟨(6500 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 10949⟩
def lmin_s16_93 : LagrangeMinCert := ⟨(6600 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11109⟩
def lmin_s16_94 : LagrangeMinCert := ⟨(6700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11272⟩
def lmin_s16_95 : LagrangeMinCert := ⟨(6900 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11603⟩
def lmin_s16_96 : LagrangeMinCert := ⟨(7000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 4, (1 : ℚ) / 11773⟩
def lmin_s16_97 : LagrangeMinCert := ⟨(7200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12234⟩
def lmin_s16_98 : LagrangeMinCert := ⟨(7500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12688⟩
def lmin_s16_99 : LagrangeMinCert := ⟨(7600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 12843⟩
def lmin_s16_100 : LagrangeMinCert := ⟨(7800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13158⟩
def lmin_s16_101 : LagrangeMinCert := ⟨(7900 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13319⟩
def lmin_s16_102 : LagrangeMinCert := ⟨(8000 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13482⟩
def lmin_s16_103 : LagrangeMinCert := ⟨(8100 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13646⟩
def lmin_s16_104 : LagrangeMinCert := ⟨(8200 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13813⟩
def lmin_s16_105 : LagrangeMinCert := ⟨(8300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 13982⟩
def lmin_s16_106 : LagrangeMinCert := ⟨(8400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14153⟩
def lmin_s16_107 : LagrangeMinCert := ⟨(8500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 4, (1 : ℚ) / 14325⟩
def lmin_s16_108 : LagrangeMinCert := ⟨(8600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14644⟩
def lmin_s16_109 : LagrangeMinCert := ⟨(8800 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 14943⟩
def lmin_s16_110 : LagrangeMinCert := ⟨(8900 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15095⟩
def lmin_s16_111 : LagrangeMinCert := ⟨(9000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15249⟩
def lmin_s16_112 : LagrangeMinCert := ⟨(9100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15404⟩
def lmin_s16_113 : LagrangeMinCert := ⟨(9200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15560⟩
def lmin_s16_114 : LagrangeMinCert := ⟨(9400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 15878⟩
def lmin_s16_115 : LagrangeMinCert := ⟨(9500 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16040⟩
def lmin_s16_116 : LagrangeMinCert := ⟨(10000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 4, (1 : ℚ) / 16872⟩
def lmin_s16_117 : LagrangeMinCert := ⟨(11000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 18641⟩
def lmin_s16_118 : LagrangeMinCert := ⟨(12000 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 4, (1 : ℚ) / 20273⟩
def lmin_s16_119 : LagrangeMinCert := ⟨(13000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 22104⟩
def lmin_s16_120 : LagrangeMinCert := ⟨(14000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 4, (1 : ℚ) / 23690⟩
def lmin_s16_121 : LagrangeMinCert := ⟨(15000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 25698⟩
def lmin_s16_122 : LagrangeMinCert := ⟨(16000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 27203⟩
def lmin_s16_123 : LagrangeMinCert := ⟨(17000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 28796⟩
def lmin_s16_124 : LagrangeMinCert := ⟨(18000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 4, (1 : ℚ) / 30483⟩
def lmin_s16_125 : LagrangeMinCert := ⟨(19000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 32427⟩
def lmin_s16_126 : LagrangeMinCert := ⟨(20000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 33971⟩
def lmin_s16_127 : LagrangeMinCert := ⟨(21000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 35589⟩
def lmin_s16_128 : LagrangeMinCert := ⟨(22000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 4, (1 : ℚ) / 37283⟩
def lmin_s16_129 : LagrangeMinCert := ⟨(23000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 39352⟩
def lmin_s16_130 : LagrangeMinCert := ⟨(24000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 40868⟩
def lmin_s16_131 : LagrangeMinCert := ⟨(25000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 42443⟩
def lmin_s16_132 : LagrangeMinCert := ⟨(26000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 44079⟩
def lmin_s16_133 : LagrangeMinCert := ⟨(27000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 4, (1 : ℚ) / 45777⟩
def lmin_s16_134 : LagrangeMinCert := ⟨(28000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 48026⟩
def lmin_s16_135 : LagrangeMinCert := ⟨(29000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 49516⟩
def lmin_s16_136 : LagrangeMinCert := ⟨(30000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 51052⟩
def lmin_s16_137 : LagrangeMinCert := ⟨(31000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 52636⟩
def lmin_s16_138 : LagrangeMinCert := ⟨(32000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 54269⟩
def lmin_s16_139 : LagrangeMinCert := ⟨(33000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 4, (1 : ℚ) / 55953⟩
def lmin_s16_140 : LagrangeMinCert := ⟨(34000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 58541⟩
def lmin_s16_141 : LagrangeMinCert := ⟨(35000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 59995⟩
def lmin_s16_142 : LagrangeMinCert := ⟨(36000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 61486⟩
def lmin_s16_143 : LagrangeMinCert := ⟨(37000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 63013⟩
def lmin_s16_144 : LagrangeMinCert := ⟨(38000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 64579⟩
def lmin_s16_145 : LagrangeMinCert := ⟨(39000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 66183⟩
def lmin_s16_146 : LagrangeMinCert := ⟨(40000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 67827⟩
def lmin_s16_147 : LagrangeMinCert := ⟨(41000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 4, (1 : ℚ) / 69512⟩
def lmin_s16_148 : LagrangeMinCert := ⟨(42000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 72467⟩
def lmin_s16_149 : LagrangeMinCert := ⟨(43000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 73900⟩
def lmin_s16_150 : LagrangeMinCert := ⟨(44000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 75361⟩
def lmin_s16_151 : LagrangeMinCert := ⟨(45000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 76852⟩
def lmin_s16_152 : LagrangeMinCert := ⟨(46000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 78371⟩
def lmin_s16_153 : LagrangeMinCert := ⟨(47000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 79921⟩
def lmin_s16_154 : LagrangeMinCert := ⟨(48000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 81501⟩
def lmin_s16_155 : LagrangeMinCert := ⟨(49000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 83112⟩
def lmin_s16_156 : LagrangeMinCert := ⟨(51000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 86431⟩
def lmin_s16_157 : LagrangeMinCert := ⟨(52000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 4, (1 : ℚ) / 88140⟩
def lmin_s16_158 : LagrangeMinCert := ⟨(53000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 91380⟩
def lmin_s16_159 : LagrangeMinCert := ⟨(54000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 92809⟩
def lmin_s16_160 : LagrangeMinCert := ⟨(55000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 94260⟩
def lmin_s16_161 : LagrangeMinCert := ⟨(56000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 95734⟩
def lmin_s16_162 : LagrangeMinCert := ⟨(57000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 97231⟩
def lmin_s16_163 : LagrangeMinCert := ⟨(58000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 98752⟩
def lmin_s16_164 : LagrangeMinCert := ⟨(59000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 100296⟩
def lmin_s16_165 : LagrangeMinCert := ⟨(60000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 101864⟩
def lmin_s16_166 : LagrangeMinCert := ⟨(61000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 103457⟩
def lmin_s16_167 : LagrangeMinCert := ⟨(62000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 105075⟩
def lmin_s16_168 : LagrangeMinCert := ⟨(63000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 106718⟩
def lmin_s16_169 : LagrangeMinCert := ⟨(64000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 108386⟩
def lmin_s16_170 : LagrangeMinCert := ⟨(65000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 110081⟩
def lmin_s16_171 : LagrangeMinCert := ⟨(66000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 4, (1 : ℚ) / 111802⟩
def lmin_s16_172 : LagrangeMinCert := ⟨(68000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 116922⟩
def lmin_s16_173 : LagrangeMinCert := ⟨(69000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 118358⟩
def lmin_s16_174 : LagrangeMinCert := ⟨(70000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 119812⟩
def lmin_s16_175 : LagrangeMinCert := ⟨(71000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 121283⟩
def lmin_s16_176 : LagrangeMinCert := ⟨(72000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 122773⟩
def lmin_s16_177 : LagrangeMinCert := ⟨(73000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 124280⟩
def lmin_s16_178 : LagrangeMinCert := ⟨(74000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 125807⟩
def lmin_s16_179 : LagrangeMinCert := ⟨(75000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 127352⟩
def lmin_s16_180 : LagrangeMinCert := ⟨(76000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 128916⟩
def lmin_s16_181 : LagrangeMinCert := ⟨(77000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 130499⟩
def lmin_s16_182 : LagrangeMinCert := ⟨(78000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 132101⟩
def lmin_s16_183 : LagrangeMinCert := ⟨(79000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 133724⟩
def lmin_s16_184 : LagrangeMinCert := ⟨(80000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 135366⟩
def lmin_s16_185 : LagrangeMinCert := ⟨(81000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 137028⟩
def lmin_s16_186 : LagrangeMinCert := ⟨(82000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 138711⟩
def lmin_s16_187 : LagrangeMinCert := ⟨(83000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 140414⟩
def lmin_s16_188 : LagrangeMinCert := ⟨(84000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 4, (1 : ℚ) / 142139⟩
def lmin_s16_189 : LagrangeMinCert := ⟨(85000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 146574⟩
def lmin_s16_190 : LagrangeMinCert := ⟨(86000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 147978⟩
def lmin_s16_191 : LagrangeMinCert := ⟨(87000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 149394⟩
def lmin_s16_192 : LagrangeMinCert := ⟨(89000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 152268⟩
def lmin_s16_193 : LagrangeMinCert := ⟨(90000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 153726⟩
def lmin_s16_194 : LagrangeMinCert := ⟨(91000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 155198⟩
def lmin_s16_195 : LagrangeMinCert := ⟨(92000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 156683⟩
def lmin_s16_196 : LagrangeMinCert := ⟨(93000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 158183⟩
def lmin_s16_197 : LagrangeMinCert := ⟨(94000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 159698⟩
def lmin_s16_198 : LagrangeMinCert := ⟨(96000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 162770⟩
def lmin_s16_199 : LagrangeMinCert := ⟨(97000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 164328⟩
def lmin_s16_200 : LagrangeMinCert := ⟨(99000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 167490⟩
def lmin_s16_201 : LagrangeMinCert := ⟨(100000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 169093⟩
def lmin_s16_202 : LagrangeMinCert := ⟨(110000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 211617⟩
def lmin_s16_203 : LagrangeMinCert := ⟨(120000 : ℚ), (61 : ℚ) / 256, (31 : ℚ) / 128, 4, (1 : ℚ) / 230142⟩
def lmin_s16_204 : LagrangeMinCert := ⟨(130000 : ℚ), (15 : ℚ) / 64, (61 : ℚ) / 256, 4, (1 : ℚ) / 249784⟩
def lmin_s16_205 : LagrangeMinCert := ⟨(140000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 270303⟩
def lmin_s16_206 : LagrangeMinCert := ⟨(150000 : ℚ), (59 : ℚ) / 256, (15 : ℚ) / 64, 4, (1 : ℚ) / 288364⟩
def lmin_s16_207 : LagrangeMinCert := ⟨(160000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 309191⟩
def lmin_s16_208 : LagrangeMinCert := ⟨(170000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 327194⟩
def lmin_s16_209 : LagrangeMinCert := ⟨(180000 : ℚ), (29 : ℚ) / 128, (59 : ℚ) / 256, 4, (1 : ℚ) / 346245⟩
def lmin_s16_210 : LagrangeMinCert := ⟨(190000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 366434⟩
def lmin_s16_211 : LagrangeMinCert := ⟨(200000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 4, (1 : ℚ) / 384990⟩
def lmin_s16_212 : LagrangeMinCert := ⟨(210000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 406535⟩
def lmin_s16_213 : LagrangeMinCert := ⟨(220000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 424404⟩
def lmin_s16_214 : LagrangeMinCert := ⟨(230000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 443058⟩
def lmin_s16_215 : LagrangeMinCert := ⟨(240000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 465262⟩
def lmin_s16_216 : LagrangeMinCert := ⟨(250000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 482974⟩
def lmin_s16_217 : LagrangeMinCert := ⟨(260000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 501359⟩
def lmin_s16_218 : LagrangeMinCert := ⟨(270000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 520444⟩
def lmin_s16_219 : LagrangeMinCert := ⟨(280000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 542552⟩
def lmin_s16_220 : LagrangeMinCert := ⟨(290000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 560399⟩
def lmin_s16_221 : LagrangeMinCert := ⟨(300000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 578832⟩
def lmin_s16_222 : LagrangeMinCert := ⟨(310000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 597872⟩
def lmin_s16_223 : LagrangeMinCert := ⟨(320000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 621151⟩
def lmin_s16_224 : LagrangeMinCert := ⟨(330000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 638763⟩
def lmin_s16_225 : LagrangeMinCert := ⟨(340000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 656875⟩
def lmin_s16_226 : LagrangeMinCert := ⟨(350000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 675499⟩
def lmin_s16_227 : LagrangeMinCert := ⟨(360000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 694652⟩
def lmin_s16_228 : LagrangeMinCert := ⟨(370000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 718793⟩
def lmin_s16_229 : LagrangeMinCert := ⟨(380000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 736316⟩
def lmin_s16_230 : LagrangeMinCert := ⟨(390000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 754266⟩
def lmin_s16_231 : LagrangeMinCert := ⟨(400000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 772653⟩
def lmin_s16_232 : LagrangeMinCert := ⟨(410000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 791488⟩
def lmin_s16_233 : LagrangeMinCert := ⟨(420000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 810782⟩
def lmin_s16_234 : LagrangeMinCert := ⟨(430000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 835765⟩
def lmin_s16_235 : LagrangeMinCert := ⟨(440000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 853235⟩
def lmin_s16_236 : LagrangeMinCert := ⟨(450000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 871070⟩
def lmin_s16_237 : LagrangeMinCert := ⟨(460000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 889277⟩
def lmin_s16_238 : LagrangeMinCert := ⟨(470000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 907865⟩
def lmin_s16_239 : LagrangeMinCert := ⟨(480000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 926842⟩
def lmin_s16_240 : LagrangeMinCert := ⟨(490000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 946214⟩
def lmin_s16_241 : LagrangeMinCert := ⟨(500000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 972474⟩
def lmin_s16_242 : LagrangeMinCert := ⟨(510000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 989854⟩
def lmin_s16_243 : LagrangeMinCert := ⟨(520000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1007545⟩
def lmin_s16_244 : LagrangeMinCert := ⟨(530000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1025552⟩
def lmin_s16_245 : LagrangeMinCert := ⟨(540000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1043880⟩
def lmin_s16_246 : LagrangeMinCert := ⟨(560000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1081525⟩
def lmin_s16_247 : LagrangeMinCert := ⟨(570000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 1100853⟩
def lmin_s16_248 : LagrangeMinCert := ⟨(580000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1129482⟩
def lmin_s16_249 : LagrangeMinCert := ⟨(590000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1146689⟩
def lmin_s16_250 : LagrangeMinCert := ⟨(600000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1164159⟩
def lmin_s16_251 : LagrangeMinCert := ⟨(610000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1181895⟩
def lmin_s16_252 : LagrangeMinCert := ⟨(620000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1199901⟩
def lmin_s16_253 : LagrangeMinCert := ⟨(630000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1218181⟩
def lmin_s16_254 : LagrangeMinCert := ⟨(640000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1236739⟩
def lmin_s16_255 : LagrangeMinCert := ⟨(650000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1255580⟩
def lmin_s16_256 : LagrangeMinCert := ⟨(660000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1274708⟩
def lmin_s16_257 : LagrangeMinCert := ⟨(670000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 1294127⟩
def lmin_s16_258 : LagrangeMinCert := ⟨(680000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1324584⟩
def lmin_s16_259 : LagrangeMinCert := ⟨(690000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1341732⟩
def lmin_s16_260 : LagrangeMinCert := ⟨(700000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1359102⟩
def lmin_s16_261 : LagrangeMinCert := ⟨(710000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1376697⟩
def lmin_s16_262 : LagrangeMinCert := ⟨(730000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1412573⟩
def lmin_s16_263 : LagrangeMinCert := ⟨(740000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1430860⟩
def lmin_s16_264 : LagrangeMinCert := ⟨(750000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1449384⟩
def lmin_s16_265 : LagrangeMinCert := ⟨(760000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1468147⟩
def lmin_s16_266 : LagrangeMinCert := ⟨(780000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1506405⟩
def lmin_s16_267 : LagrangeMinCert := ⟨(790000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 1525906⟩
def lmin_s16_268 : LagrangeMinCert := ⟨(800000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1558572⟩
def lmin_s16_269 : LagrangeMinCert := ⟨(810000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1575661⟩
def lmin_s16_270 : LagrangeMinCert := ⟨(820000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1592938⟩
def lmin_s16_271 : LagrangeMinCert := ⟨(830000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1610404⟩
def lmin_s16_272 : LagrangeMinCert := ⟨(840000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1628061⟩
def lmin_s16_273 : LagrangeMinCert := ⟨(850000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1645912⟩
def lmin_s16_274 : LagrangeMinCert := ⟨(860000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1663958⟩
def lmin_s16_275 : LagrangeMinCert := ⟨(870000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1682203⟩
def lmin_s16_276 : LagrangeMinCert := ⟨(880000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1700647⟩
def lmin_s16_277 : LagrangeMinCert := ⟨(890000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1719294⟩
def lmin_s16_278 : LagrangeMinCert := ⟨(900000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1738144⟩
def lmin_s16_279 : LagrangeMinCert := ⟨(910000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1757202⟩
def lmin_s16_280 : LagrangeMinCert := ⟨(920000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1776468⟩
def lmin_s16_281 : LagrangeMinCert := ⟨(930000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 1795946⟩
def lmin_s16_282 : LagrangeMinCert := ⟨(940000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1832534⟩
def lmin_s16_283 : LagrangeMinCert := ⟨(950000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1849493⟩
def lmin_s16_284 : LagrangeMinCert := ⟨(960000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1866608⟩
def lmin_s16_285 : LagrangeMinCert := ⟨(970000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1883883⟩
def lmin_s16_286 : LagrangeMinCert := ⟨(980000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1901316⟩
def lmin_s16_287 : LagrangeMinCert := ⟨(990000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1918912⟩
def lmin_s16_288 : LagrangeMinCert := ⟨(1000000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 1936670⟩
def lmin_s16_289 : LagrangeMinCert := ⟨(1100000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 2123539⟩
def lmin_s16_290 : LagrangeMinCert := ⟨(1200000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2321231⟩
def lmin_s16_291 : LagrangeMinCert := ⟨(1300000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 2508327⟩
def lmin_s16_292 : LagrangeMinCert := ⟨(1400000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2711251⟩
def lmin_s16_293 : LagrangeMinCert := ⟨(1500000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 2893277⟩
def lmin_s16_294 : LagrangeMinCert := ⟨(1600000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3112372⟩
def lmin_s16_295 : LagrangeMinCert := ⟨(1700000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3285866⟩
def lmin_s16_296 : LagrangeMinCert := ⟨(1800000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 3469027⟩
def lmin_s16_297 : LagrangeMinCert := ⟨(1900000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3698968⟩
def lmin_s16_298 : LagrangeMinCert := ⟨(2000000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 3869565⟩
def lmin_s16_299 : LagrangeMinCert := ⟨(2100000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4048027⟩
def lmin_s16_300 : LagrangeMinCert := ⟨(2200000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 4234717⟩
def lmin_s16_301 : LagrangeMinCert := ⟨(2300000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4471395⟩
def lmin_s16_302 : LagrangeMinCert := ⟨(2400000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4641365⟩
def lmin_s16_303 : LagrangeMinCert := ⟨(2500000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 4817793⟩
def lmin_s16_304 : LagrangeMinCert := ⟨(2600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5000924⟩
def lmin_s16_305 : LagrangeMinCert := ⟨(2700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 5191014⟩
def lmin_s16_306 : LagrangeMinCert := ⟨(2800000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5433943⟩
def lmin_s16_307 : LagrangeMinCert := ⟨(2900000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5603486⟩
def lmin_s16_308 : LagrangeMinCert := ⟨(3000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5778316⟩
def lmin_s16_309 : LagrangeMinCert := ⟨(3100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 5958599⟩
def lmin_s16_310 : LagrangeMinCert := ⟨(3200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6144505⟩
def lmin_s16_311 : LagrangeMinCert := ⟨(3300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 6336208⟩
def lmin_s16_312 : LagrangeMinCert := ⟨(3400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6592372⟩
def lmin_s16_313 : LagrangeMinCert := ⟨(3500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6760447⟩
def lmin_s16_314 : LagrangeMinCert := ⟨(3600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 6932806⟩
def lmin_s16_315 : LagrangeMinCert := ⟨(3700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7109557⟩
def lmin_s16_316 : LagrangeMinCert := ⟨(3800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7290812⟩
def lmin_s16_317 : LagrangeMinCert := ⟨(4000000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 7667298⟩
def lmin_s16_318 : LagrangeMinCert := ⟨(4100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 7955484⟩
def lmin_s16_319 : LagrangeMinCert := ⟨(4200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8120430⟩
def lmin_s16_320 : LagrangeMinCert := ⟨(4300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8288795⟩
def lmin_s16_321 : LagrangeMinCert := ⟨(4400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8460649⟩
def lmin_s16_322 : LagrangeMinCert := ⟨(4500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8636065⟩
def lmin_s16_323 : LagrangeMinCert := ⟨(4600000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8815117⟩
def lmin_s16_324 : LagrangeMinCert := ⟨(4700000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 8997880⟩
def lmin_s16_325 : LagrangeMinCert := ⟨(4800000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9184430⟩
def lmin_s16_326 : LagrangeMinCert := ⟨(4900000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 9374846⟩
def lmin_s16_327 : LagrangeMinCert := ⟨(5000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9699311⟩
def lmin_s16_328 : LagrangeMinCert := ⟨(5100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 9862014⟩
def lmin_s16_329 : LagrangeMinCert := ⟨(5200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10027446⟩
def lmin_s16_330 : LagrangeMinCert := ⟨(5300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10195652⟩
def lmin_s16_331 : LagrangeMinCert := ⟨(5400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10366678⟩
def lmin_s16_332 : LagrangeMinCert := ⟨(5500000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10540572⟩
def lmin_s16_333 : LagrangeMinCert := ⟨(5600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10717382⟩
def lmin_s16_334 : LagrangeMinCert := ⟨(5700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 10897157⟩
def lmin_s16_335 : LagrangeMinCert := ⟨(5800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11079946⟩
def lmin_s16_336 : LagrangeMinCert := ⟨(5900000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11265800⟩
def lmin_s16_337 : LagrangeMinCert := ⟨(6000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11454770⟩
def lmin_s16_338 : LagrangeMinCert := ⟨(6100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 11646908⟩
def lmin_s16_339 : LagrangeMinCert := ⟨(6200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 11999328⟩
def lmin_s16_340 : LagrangeMinCert := ⟨(6300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12161286⟩
def lmin_s16_341 : LagrangeMinCert := ⟨(6400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12325428⟩
def lmin_s16_342 : LagrangeMinCert := ⟨(6500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12491786⟩
def lmin_s16_343 : LagrangeMinCert := ⟨(6600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12660388⟩
def lmin_s16_344 : LagrangeMinCert := ⟨(6700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 12831265⟩
def lmin_s16_345 : LagrangeMinCert := ⟨(6800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13004447⟩
def lmin_s16_346 : LagrangeMinCert := ⟨(6900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13179966⟩
def lmin_s16_347 : LagrangeMinCert := ⟨(7000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13357853⟩
def lmin_s16_348 : LagrangeMinCert := ⟨(7200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13720858⟩
def lmin_s16_349 : LagrangeMinCert := ⟨(7300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 13906042⟩
def lmin_s16_350 : LagrangeMinCert := ⟨(7400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14093725⟩
def lmin_s16_351 : LagrangeMinCert := ⟨(7500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 14283939⟩
def lmin_s16_352 : LagrangeMinCert := ⟨(7700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 14874929⟩
def lmin_s16_353 : LagrangeMinCert := ⟨(7800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15035524⟩
def lmin_s16_354 : LagrangeMinCert := ⟨(7900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15197853⟩
def lmin_s16_355 : LagrangeMinCert := ⟨(8000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15361934⟩
def lmin_s16_356 : LagrangeMinCert := ⟨(8100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15527785⟩
def lmin_s16_357 : LagrangeMinCert := ⟨(8200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15695427⟩
def lmin_s16_358 : LagrangeMinCert := ⟨(8300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 15864877⟩
def lmin_s16_359 : LagrangeMinCert := ⟨(8400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16036157⟩
def lmin_s16_360 : LagrangeMinCert := ⟨(8500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16209285⟩
def lmin_s16_361 : LagrangeMinCert := ⟨(8600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16384282⟩
def lmin_s16_362 : LagrangeMinCert := ⟨(8700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16561167⟩
def lmin_s16_363 : LagrangeMinCert := ⟨(8800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16739961⟩
def lmin_s16_364 : LagrangeMinCert := ⟨(8900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 16920684⟩
def lmin_s16_365 : LagrangeMinCert := ⟨(9000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17103358⟩
def lmin_s16_366 : LagrangeMinCert := ⟨(9100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17288003⟩
def lmin_s16_367 : LagrangeMinCert := ⟨(9200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17474640⟩
def lmin_s16_368 : LagrangeMinCert := ⟨(9300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17663291⟩
def lmin_s16_369 : LagrangeMinCert := ⟨(9400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 17853978⟩
def lmin_s16_370 : LagrangeMinCert := ⟨(9500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18356430⟩
def lmin_s16_371 : LagrangeMinCert := ⟨(9600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18513963⟩
def lmin_s16_372 : LagrangeMinCert := ⟨(9700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18672848⟩
def lmin_s16_373 : LagrangeMinCert := ⟨(9800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 18833096⟩
def lmin_s16_374 : LagrangeMinCert := ⟨(10000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 19157729⟩
def lmin_s16_375 : LagrangeMinCert := ⟨(11000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 20866754⟩
def lmin_s16_376 : LagrangeMinCert := ⟨(12000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 23114428⟩
def lmin_s16_377 : LagrangeMinCert := ⟨(13000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 24729287⟩
def lmin_s16_378 : LagrangeMinCert := ⟨(14000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 26456926⟩
def lmin_s16_379 : LagrangeMinCert := ⟨(15000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 28305209⟩
def lmin_s16_380 : LagrangeMinCert := ⟨(16000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 30464423⟩
def lmin_s16_381 : LagrangeMinCert := ⟨(17000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 32121879⟩
def lmin_s16_382 : LagrangeMinCert := ⟨(18000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 33869477⟩
def lmin_s16_383 : LagrangeMinCert := ⟨(19000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 35712112⟩
def lmin_s16_384 : LagrangeMinCert := ⟨(20000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 38086082⟩
def lmin_s16_385 : LagrangeMinCert := ⟨(21000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 39689529⟩
def lmin_s16_386 : LagrangeMinCert := ⟨(22000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 41360459⟩
def lmin_s16_387 : LagrangeMinCert := ⟨(23000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 43101709⟩
def lmin_s16_388 : LagrangeMinCert := ⟨(24000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 44916232⟩
def lmin_s16_389 : LagrangeMinCert := ⟨(25000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 47699722⟩
def lmin_s16_390 : LagrangeMinCert := ⟨(26000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 49242651⟩
def lmin_s16_391 : LagrangeMinCert := ⟨(27000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 50835475⟩
def lmin_s16_392 : LagrangeMinCert := ⟨(28000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 52479804⟩
def lmin_s16_393 : LagrangeMinCert := ⟨(29000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 54177302⟩
def lmin_s16_394 : LagrangeMinCert := ⟨(30000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 55929684⟩
def lmin_s16_395 : LagrangeMinCert := ⟨(31000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 57738724⟩
def lmin_s16_396 : LagrangeMinCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 60996854⟩
def lmin_s16_397 : LagrangeMinCert := ⟨(33000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 62500840⟩
def lmin_s16_398 : LagrangeMinCert := ⟨(34000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 64041900⟩
def lmin_s16_399 : LagrangeMinCert := ⟨(35000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 65620947⟩
def lmin_s16_400 : LagrangeMinCert := ⟨(36000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 67238914⟩
def lmin_s16_401 : LagrangeMinCert := ⟨(37000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 68896761⟩
def lmin_s16_402 : LagrangeMinCert := ⟨(38000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 70595469⟩
def lmin_s16_403 : LagrangeMinCert := ⟨(39000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 72336044⟩
def lmin_s16_404 : LagrangeMinCert := ⟨(40000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 74119515⟩
def lmin_s16_405 : LagrangeMinCert := ⟨(41000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 75946939⟩
def lmin_s16_406 : LagrangeMinCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 79672826⟩
def lmin_s16_407 : LagrangeMinCert := ⟨(43000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 81157288⟩
def lmin_s16_408 : LagrangeMinCert := ⟨(44000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 82669402⟩
def lmin_s16_409 : LagrangeMinCert := ⟨(45000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 84209681⟩
def lmin_s16_410 : LagrangeMinCert := ⟨(46000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 85778650⟩
def lmin_s16_411 : LagrangeMinCert := ⟨(47000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 87376843⟩
def lmin_s16_412 : LagrangeMinCert := ⟨(48000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 89004803⟩
def lmin_s16_413 : LagrangeMinCert := ⟨(49000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 90663083⟩
def lmin_s16_414 : LagrangeMinCert := ⟨(50000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 92352248⟩
def lmin_s16_415 : LagrangeMinCert := ⟨(51000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 94072872⟩
def lmin_s16_416 : LagrangeMinCert := ⟨(52000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 95825540⟩
def lmin_s16_417 : LagrangeMinCert := ⟨(53000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 97610847⟩
def lmin_s16_418 : LagrangeMinCert := ⟨(54000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 99429401⟩
def lmin_s16_419 : LagrangeMinCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 104065238⟩
def lmin_s16_420 : LagrangeMinCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 105516480⟩
def lmin_s16_421 : LagrangeMinCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 106987956⟩
def lmin_s16_422 : LagrangeMinCert := ⟨(58000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 108479947⟩
def lmin_s16_423 : LagrangeMinCert := ⟨(59000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 109992740⟩
def lmin_s16_424 : LagrangeMinCert := ⟨(60000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 111526622⟩
def lmin_s16_425 : LagrangeMinCert := ⟨(61000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 113081889⟩
def lmin_s16_426 : LagrangeMinCert := ⟨(62000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 114658838⟩
def lmin_s16_427 : LagrangeMinCert := ⟨(63000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 116257771⟩
def lmin_s16_428 : LagrangeMinCert := ⟨(65000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 119522816⟩
def lmin_s16_429 : LagrangeMinCert := ⟨(66000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 121189554⟩
def lmin_s16_430 : LagrangeMinCert := ⟨(67000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 122879525⟩
def lmin_s16_431 : LagrangeMinCert := ⟨(68000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 124593053⟩
def lmin_s16_432 : LagrangeMinCert := ⟨(69000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 126330467⟩
def lmin_s16_433 : LagrangeMinCert := ⟨(70000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 128092098⟩
def lmin_s16_434 : LagrangeMinCert := ⟨(71000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 129878283⟩
def lmin_s16_435 : LagrangeMinCert := ⟨(72000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 131689364⟩
def lmin_s16_436 : LagrangeMinCert := ⟨(73000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 133525688⟩
def lmin_s16_437 : LagrangeMinCert := ⟨(74000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 139031800⟩
def lmin_s16_438 : LagrangeMinCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 140467903⟩
def lmin_s16_439 : LagrangeMinCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 141918835⟩
def lmin_s16_440 : LagrangeMinCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 144865806⟩
def lmin_s16_441 : LagrangeMinCert := ⟨(80000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 147873954⟩
def lmin_s16_442 : LagrangeMinCert := ⟨(81000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 149401366⟩
def lmin_s16_443 : LagrangeMinCert := ⟨(82000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 150944549⟩
def lmin_s16_444 : LagrangeMinCert := ⟨(83000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 152503668⟩
def lmin_s16_445 : LagrangeMinCert := ⟨(84000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 154078886⟩
def lmin_s16_446 : LagrangeMinCert := ⟨(85000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 155670369⟩
def lmin_s16_447 : LagrangeMinCert := ⟨(86000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 157278285⟩
def lmin_s16_448 : LagrangeMinCert := ⟨(90000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 163877694⟩
def lmin_s16_449 : LagrangeMinCert := ⟨(91000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 165570351⟩
def lmin_s16_450 : LagrangeMinCert := ⟨(92000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 167280485⟩
def lmin_s16_451 : LagrangeMinCert := ⟨(94000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 170753903⟩
def lmin_s16_452 : LagrangeMinCert := ⟨(95000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 172517553⟩
def lmin_s16_453 : LagrangeMinCert := ⟨(96000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 174299411⟩
def lmin_s16_454 : LagrangeMinCert := ⟨(97000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 176099665⟩
def lmin_s16_455 : LagrangeMinCert := ⟨(98000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 177918504⟩
def lmin_s16_456 : LagrangeMinCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 186742455⟩
def lmin_s16_457 : LagrangeMinCert := ⟨(110000000 : ℚ), (1001 : ℚ) / 10000, (501 : ℚ) / 5000, 4, (1 : ℚ) / 268300490⟩
def lmin_s16_458 : LagrangeMinCert := ⟨(120000000 : ℚ), (99 : ℚ) / 1000, (991 : ℚ) / 10000, 4, (1 : ℚ) / 292957549⟩
def lmin_s16_459 : LagrangeMinCert := ⟨(130000000 : ℚ), (49 : ℚ) / 500, (981 : ℚ) / 10000, 4, (1 : ℚ) / 317632941⟩
def lmin_s16_460 : LagrangeMinCert := ⟨(140000000 : ℚ), (971 : ℚ) / 10000, (243 : ℚ) / 2500, 4, (1 : ℚ) / 342323935⟩
def lmin_s16_461 : LagrangeMinCert := ⟨(150000000 : ℚ), (481 : ℚ) / 5000, (963 : ℚ) / 10000, 4, (1 : ℚ) / 367038338⟩
def lmin_s16_462 : LagrangeMinCert := ⟨(160000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 391752284⟩
def lmin_s16_463 : LagrangeMinCert := ⟨(170000000 : ℚ), (947 : ℚ) / 10000, (237 : ℚ) / 2500, 4, (1 : ℚ) / 416493302⟩
def lmin_s16_464 : LagrangeMinCert := ⟨(180000000 : ℚ), (47 : ℚ) / 500, (941 : ℚ) / 10000, 4, (1 : ℚ) / 441244879⟩
def lmin_s16_465 : LagrangeMinCert := ⟨(190000000 : ℚ), (467 : ℚ) / 5000, (187 : ℚ) / 2000, 4, (1 : ℚ) / 465995752⟩
def lmin_s16_466 : LagrangeMinCert := ⟨(200000000 : ℚ), (58 : ℚ) / 625, (929 : ℚ) / 10000, 4, (1 : ℚ) / 490764903⟩
def lmin_s16_467 : LagrangeMinCert := ⟨(210000000 : ℚ), (461 : ℚ) / 5000, (923 : ℚ) / 10000, 4, (1 : ℚ) / 515550463⟩
def lmin_s16_468 : LagrangeMinCert := ⟨(220000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 540332998⟩
def lmin_s16_469 : LagrangeMinCert := ⟨(230000000 : ℚ), (57 : ℚ) / 625, (913 : ℚ) / 10000, 4, (1 : ℚ) / 565130735⟩
def lmin_s16_470 : LagrangeMinCert := ⟨(240000000 : ℚ), (907 : ℚ) / 10000, (227 : ℚ) / 2500, 4, (1 : ℚ) / 589938856⟩
def lmin_s16_471 : LagrangeMinCert := ⟨(250000000 : ℚ), (451 : ℚ) / 5000, (903 : ℚ) / 10000, 4, (1 : ℚ) / 614760301⟩
def lmin_s16_472 : LagrangeMinCert := ⟨(260000000 : ℚ), (449 : ℚ) / 5000, (899 : ℚ) / 10000, 4, (1 : ℚ) / 639577451⟩
def lmin_s16_473 : LagrangeMinCert := ⟨(270000000 : ℚ), (893 : ℚ) / 10000, (447 : ℚ) / 5000, 4, (1 : ℚ) / 664424751⟩
def lmin_s16_474 : LagrangeMinCert := ⟨(290000000 : ℚ), (177 : ℚ) / 2000, (443 : ℚ) / 5000, 4, (1 : ℚ) / 714108466⟩
def lmin_s16_475 : LagrangeMinCert := ⟨(300000000 : ℚ), (441 : ℚ) / 5000, (883 : ℚ) / 10000, 4, (1 : ℚ) / 738944770⟩
def lmin_s16_476 : LagrangeMinCert := ⟨(310000000 : ℚ), (439 : ℚ) / 5000, (879 : ℚ) / 10000, 4, (1 : ℚ) / 763806217⟩
def lmin_s16_477 : LagrangeMinCert := ⟨(320000000 : ℚ), (437 : ℚ) / 5000, (7 : ℚ) / 80, 4, (1 : ℚ) / 788688211⟩
def lmin_s16_478 : LagrangeMinCert := ⟨(330000000 : ℚ), (871 : ℚ) / 10000, (109 : ℚ) / 1250, 4, (1 : ℚ) / 813543949⟩
def lmin_s16_479 : LagrangeMinCert := ⟨(340000000 : ℚ), (217 : ℚ) / 2500, (869 : ℚ) / 10000, 4, (1 : ℚ) / 838415692⟩
def lmin_s16_480 : LagrangeMinCert := ⟨(350000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 863297510⟩
def lmin_s16_481 : LagrangeMinCert := ⟨(360000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 888212519⟩
def lmin_s16_482 : LagrangeMinCert := ⟨(380000000 : ℚ), (107 : ℚ) / 1250, (857 : ℚ) / 10000, 4, (1 : ℚ) / 937975148⟩
def lmin_s16_483 : LagrangeMinCert := ⟨(390000000 : ℚ), (853 : ℚ) / 10000, (427 : ℚ) / 5000, 4, (1 : ℚ) / 962879106⟩
def lmin_s16_484 : LagrangeMinCert := ⟨(400000000 : ℚ), (17 : ℚ) / 200, (851 : ℚ) / 10000, 4, (1 : ℚ) / 987794007⟩
def lmin_s16_485 : LagrangeMinCert := ⟨(410000000 : ℚ), (847 : ℚ) / 10000, (53 : ℚ) / 625, 4, (1 : ℚ) / 1012725825⟩
def lmin_s16_486 : LagrangeMinCert := ⟨(420000000 : ℚ), (169 : ℚ) / 2000, (423 : ℚ) / 5000, 4, (1 : ℚ) / 1037615839⟩
def lmin_s16_487 : LagrangeMinCert := ⟨(430000000 : ℚ), (421 : ℚ) / 5000, (843 : ℚ) / 10000, 4, (1 : ℚ) / 1062558518⟩
def lmin_s16_488 : LagrangeMinCert := ⟨(440000000 : ℚ), (21 : ℚ) / 250, (841 : ℚ) / 10000, 4, (1 : ℚ) / 1087462921⟩
def lmin_s16_489 : LagrangeMinCert := ⟨(450000000 : ℚ), (419 : ℚ) / 5000, (839 : ℚ) / 10000, 4, (1 : ℚ) / 1112389146⟩
def lmin_s16_490 : LagrangeMinCert := ⟨(460000000 : ℚ), (167 : ℚ) / 2000, (209 : ℚ) / 2500, 4, (1 : ℚ) / 1137338079⟩
def lmin_s16_491 : LagrangeMinCert := ⟨(470000000 : ℚ), (833 : ℚ) / 10000, (417 : ℚ) / 5000, 4, (1 : ℚ) / 1162263489⟩
def lmin_s16_492 : LagrangeMinCert := ⟨(480000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 1187200179⟩
def lmin_s16_493 : LagrangeMinCert := ⟨(490000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 1212144872⟩
def lmin_s16_494 : LagrangeMinCert := ⟨(500000000 : ℚ), (413 : ℚ) / 5000, (827 : ℚ) / 10000, 4, (1 : ℚ) / 1237129918⟩
def lmin_s16_495 : LagrangeMinCert := ⟨(510000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 1262076763⟩
def lmin_s16_496 : LagrangeMinCert := ⟨(520000000 : ℚ), (411 : ℚ) / 5000, (823 : ℚ) / 10000, 4, (1 : ℚ) / 1287031095⟩
def lmin_s16_497 : LagrangeMinCert := ⟨(530000000 : ℚ), (41 : ℚ) / 500, (821 : ℚ) / 10000, 4, (1 : ℚ) / 1311992628⟩
def lmin_s16_498 : LagrangeMinCert := ⟨(540000000 : ℚ), (409 : ℚ) / 5000, (819 : ℚ) / 10000, 4, (1 : ℚ) / 1336961754⟩
def lmin_s16_499 : LagrangeMinCert := ⟨(550000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 1361886993⟩
def lmin_s16_500 : LagrangeMinCert := ⟨(560000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 1386855189⟩
def lmin_s16_501 : LagrangeMinCert := ⟨(570000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 1411830278⟩
def lmin_s16_502 : LagrangeMinCert := ⟨(580000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 1436815106⟩
def lmin_s16_503 : LagrangeMinCert := ⟨(590000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 1461813141⟩
def lmin_s16_504 : LagrangeMinCert := ⟨(600000000 : ℚ), (101 : ℚ) / 1250, (809 : ℚ) / 10000, 4, (1 : ℚ) / 1486759981⟩
def lmin_s16_505 : LagrangeMinCert := ⟨(610000000 : ℚ), (403 : ℚ) / 5000, (807 : ℚ) / 10000, 4, (1 : ℚ) / 1511749750⟩
def lmin_s16_506 : LagrangeMinCert := ⟨(630000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 1561719141⟩
def lmin_s16_507 : LagrangeMinCert := ⟨(640000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 1586724525⟩
def lmin_s16_508 : LagrangeMinCert := ⟨(650000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 1611762739⟩
def lmin_s16_509 : LagrangeMinCert := ⟨(660000000 : ℚ), (399 : ℚ) / 5000, (799 : ℚ) / 10000, 4, (1 : ℚ) / 1636710471⟩
def lmin_s16_510 : LagrangeMinCert := ⟨(670000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 1661754383⟩
def lmin_s16_511 : LagrangeMinCert := ⟨(680000000 : ℚ), (159 : ℚ) / 2000, (199 : ℚ) / 2500, 4, (1 : ℚ) / 1686712655⟩
def lmin_s16_512 : LagrangeMinCert := ⟨(690000000 : ℚ), (793 : ℚ) / 10000, (397 : ℚ) / 5000, 4, (1 : ℚ) / 1711769777⟩
def lmin_s16_513 : LagrangeMinCert := ⟨(710000000 : ℚ), (791 : ℚ) / 10000, (99 : ℚ) / 1250, 4, (1 : ℚ) / 1761726847⟩
def lmin_s16_514 : LagrangeMinCert := ⟨(720000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 1786769325⟩
def lmin_s16_515 : LagrangeMinCert := ⟨(730000000 : ℚ), (197 : ℚ) / 2500, (789 : ℚ) / 10000, 4, (1 : ℚ) / 1811757159⟩
def lmin_s16_516 : LagrangeMinCert := ⟨(740000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 1836837978⟩
def lmin_s16_517 : LagrangeMinCert := ⟨(750000000 : ℚ), (157 : ℚ) / 2000, (393 : ℚ) / 5000, 4, (1 : ℚ) / 1861814619⟩
def lmin_s16_518 : LagrangeMinCert := ⟨(760000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 1886814212⟩
def lmin_s16_519 : LagrangeMinCert := ⟨(770000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 1911834193⟩
def lmin_s16_520 : LagrangeMinCert := ⟨(790000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 1961901420⟩
def lmin_s16_521 : LagrangeMinCert := ⟨(800000000 : ℚ), (779 : ℚ) / 10000, (39 : ℚ) / 500, 4, (1 : ℚ) / 1986918464⟩
def lmin_s16_522 : LagrangeMinCert := ⟨(810000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 2011948818⟩
def lmin_s16_523 : LagrangeMinCert := ⟨(820000000 : ℚ), (97 : ℚ) / 1250, (777 : ℚ) / 10000, 4, (1 : ℚ) / 2037036750⟩
def lmin_s16_524 : LagrangeMinCert := ⟨(830000000 : ℚ), (31 : ℚ) / 400, (97 : ℚ) / 1250, 4, (1 : ℚ) / 2062048098⟩
def lmin_s16_525 : LagrangeMinCert := ⟨(850000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 2112099908⟩
def lmin_s16_526 : LagrangeMinCert := ⟨(870000000 : ℚ), (771 : ℚ) / 10000, (193 : ℚ) / 2500, 4, (1 : ℚ) / 2162181244⟩
def lmin_s16_527 : LagrangeMinCert := ⟨(890000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 2212335264⟩
def lmin_s16_528 : LagrangeMinCert := ⟨(900000000 : ℚ), (767 : ℚ) / 10000, (48 : ℚ) / 625, 4, (1 : ℚ) / 2237371583⟩
def lmin_s16_529 : LagrangeMinCert := ⟨(920000000 : ℚ), (153 : ℚ) / 2000, (383 : ℚ) / 5000, 4, (1 : ℚ) / 2287458500⟩
def lmin_s16_530 : LagrangeMinCert := ⟨(930000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 2312507976⟩
def lmin_s16_531 : LagrangeMinCert := ⟨(940000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 2337560902⟩
def lmin_s16_532 : LagrangeMinCert := ⟨(960000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 2387676074⟩
def lmin_s16_533 : LagrangeMinCert := ⟨(970000000 : ℚ), (19 : ℚ) / 250, (761 : ℚ) / 10000, 4, (1 : ℚ) / 2412738079⟩
def lmin_s16_534 : LagrangeMinCert := ⟨(1000000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 2487942582⟩
def lmin_s16_535 : LagrangeMinCert := ⟨(1100000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 2738683982⟩
def lmin_s16_536 : LagrangeMinCert := ⟨(1200000000 : ℚ), (37 : ℚ) / 500, (741 : ℚ) / 10000, 4, (1 : ℚ) / 2989554589⟩
def lmin_s16_537 : LagrangeMinCert := ⟨(1300000000 : ℚ), (183 : ℚ) / 2500, (733 : ℚ) / 10000, 4, (1 : ℚ) / 3240686651⟩
def lmin_s16_538 : LagrangeMinCert := ⟨(1400000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 3491693706⟩
def lmin_s16_539 : LagrangeMinCert := ⟨(1500000000 : ℚ), (719 : ℚ) / 10000, (9 : ℚ) / 125, 4, (1 : ℚ) / 3743046009⟩
def lmin_s16_540 : LagrangeMinCert := ⟨(1600000000 : ℚ), (713 : ℚ) / 10000, (357 : ℚ) / 5000, 4, (1 : ℚ) / 3994457653⟩
def lmin_s16_541 : LagrangeMinCert := ⟨(1700000000 : ℚ), (177 : ℚ) / 2500, (709 : ℚ) / 10000, 4, (1 : ℚ) / 4245752877⟩
def lmin_s16_542 : LagrangeMinCert := ⟨(1800000000 : ℚ), (703 : ℚ) / 10000, (44 : ℚ) / 625, 4, (1 : ℚ) / 4497253320⟩
def lmin_s16_543 : LagrangeMinCert := ⟨(1900000000 : ℚ), (349 : ℚ) / 5000, (699 : ℚ) / 10000, 4, (1 : ℚ) / 4748910440⟩
def lmin_s16_544 : LagrangeMinCert := ⟨(2000000000 : ℚ), (347 : ℚ) / 5000, (139 : ℚ) / 2000, 4, (1 : ℚ) / 5000489799⟩
def lmin_s16_545 : LagrangeMinCert := ⟨(2100000000 : ℚ), (689 : ℚ) / 10000, (69 : ℚ) / 1000, 4, (1 : ℚ) / 5252443533⟩
def lmin_s16_546 : LagrangeMinCert := ⟨(2200000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 5504243356⟩
def lmin_s16_547 : LagrangeMinCert := ⟨(2300000000 : ℚ), (341 : ℚ) / 5000, (683 : ℚ) / 10000, 4, (1 : ℚ) / 5755911234⟩
def lmin_s16_548 : LagrangeMinCert := ⟨(2400000000 : ℚ), (339 : ℚ) / 5000, (679 : ℚ) / 10000, 4, (1 : ℚ) / 6007865731⟩
def lmin_s16_549 : LagrangeMinCert := ⟨(2500000000 : ℚ), (337 : ℚ) / 5000, (27 : ℚ) / 400, 4, (1 : ℚ) / 6260085807⟩
def lmin_s16_550 : LagrangeMinCert := ⟨(2600000000 : ℚ), (671 : ℚ) / 10000, (42 : ℚ) / 625, 4, (1 : ℚ) / 6511955379⟩
def lmin_s16_551 : LagrangeMinCert := ⟨(2700000000 : ℚ), (167 : ℚ) / 2500, (669 : ℚ) / 10000, 4, (1 : ℚ) / 6763987960⟩
def lmin_s16_552 : LagrangeMinCert := ⟨(2800000000 : ℚ), (133 : ℚ) / 2000, (333 : ℚ) / 5000, 4, (1 : ℚ) / 7016116983⟩
def lmin_s16_553 : LagrangeMinCert := ⟨(2900000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 7268320930⟩
def lmin_s16_554 : LagrangeMinCert := ⟨(3000000000 : ℚ), (659 : ℚ) / 10000, (33 : ℚ) / 500, 4, (1 : ℚ) / 7520622189⟩
def lmin_s16_555 : LagrangeMinCert := ⟨(3100000000 : ℚ), (41 : ℚ) / 625, (657 : ℚ) / 10000, 4, (1 : ℚ) / 7773085698⟩
def lmin_s16_556 : LagrangeMinCert := ⟨(3400000000 : ℚ), (649 : ℚ) / 10000, (13 : ℚ) / 200, 4, (1 : ℚ) / 8529875516⟩
def lmin_s16_557 : LagrangeMinCert := ⟨(3500000000 : ℚ), (323 : ℚ) / 5000, (647 : ℚ) / 10000, 4, (1 : ℚ) / 8782666564⟩
def lmin_s16_558 : LagrangeMinCert := ⟨(3600000000 : ℚ), (161 : ℚ) / 2500, (129 : ℚ) / 2000, 4, (1 : ℚ) / 9034910363⟩
def lmin_s16_559 : LagrangeMinCert := ⟨(3800000000 : ℚ), (8 : ℚ) / 125, (641 : ℚ) / 10000, 4, (1 : ℚ) / 9539819784⟩
def lmin_s16_560 : LagrangeMinCert := ⟨(3900000000 : ℚ), (319 : ℚ) / 5000, (639 : ℚ) / 10000, 4, (1 : ℚ) / 9792388075⟩
def lmin_s16_561 : LagrangeMinCert := ⟨(4100000000 : ℚ), (317 : ℚ) / 5000, (127 : ℚ) / 2000, 4, (1 : ℚ) / 10297625393⟩
def lmin_s16_562 : LagrangeMinCert := ⟨(4300000000 : ℚ), (63 : ℚ) / 1000, (631 : ℚ) / 10000, 4, (1 : ℚ) / 10803005814⟩
def lmin_s16_563 : LagrangeMinCert := ⟨(4400000000 : ℚ), (157 : ℚ) / 2500, (629 : ℚ) / 10000, 4, (1 : ℚ) / 11055808183⟩
def lmin_s16_564 : LagrangeMinCert := ⟨(4500000000 : ℚ), (313 : ℚ) / 5000, (627 : ℚ) / 10000, 4, (1 : ℚ) / 11308744993⟩
def lmin_s16_565 : LagrangeMinCert := ⟨(4700000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 11814044246⟩
def lmin_s16_566 : LagrangeMinCert := ⟨(4800000000 : ℚ), (621 : ℚ) / 10000, (311 : ℚ) / 5000, 4, (1 : ℚ) / 12067090038⟩
def lmin_s16_567 : LagrangeMinCert := ⟨(5100000000 : ℚ), (77 : ℚ) / 1250, (617 : ℚ) / 10000, 4, (1 : ℚ) / 12826090678⟩
def lmin_s16_568 : LagrangeMinCert := ⟨(5200000000 : ℚ), (123 : ℚ) / 2000, (77 : ℚ) / 1250, 4, (1 : ℚ) / 13078463504⟩
def lmin_s16_569 : LagrangeMinCert := ⟨(5500000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 13837294462⟩
def lmin_s16_570 : LagrangeMinCert := ⟨(5900000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 14849806378⟩
def lmin_s16_571 : LagrangeMinCert := ⟨(6200000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 15609546809⟩
def lmin_s16_572 : LagrangeMinCert := ⟨(6900000000 : ℚ), (593 : ℚ) / 10000, (297 : ℚ) / 5000, 4, (1 : ℚ) / 17381878420⟩
def lmin_s16_573 : LagrangeMinCert := ⟨(7000000000 : ℚ), (37 : ℚ) / 625, (593 : ℚ) / 10000, 4, (1 : ℚ) / 17634990748⟩
def lmin_s16_574 : LagrangeMinCert := ⟨(7100000000 : ℚ), (591 : ℚ) / 10000, (37 : ℚ) / 625, 4, (1 : ℚ) / 17888162599⟩
def lmin_s16_575 : LagrangeMinCert := ⟨(7400000000 : ℚ), (147 : ℚ) / 2500, (589 : ℚ) / 10000, 4, (1 : ℚ) / 18647963420⟩
def lmin_s16_576 : LagrangeMinCert := ⟨(7500000000 : ℚ), (587 : ℚ) / 10000, (147 : ℚ) / 2500, 4, (1 : ℚ) / 18901313547⟩
def lmin_s16_577 : LagrangeMinCert := ⟨(7800000000 : ℚ), (73 : ℚ) / 1250, (117 : ℚ) / 2000, 4, (1 : ℚ) / 19661629861⟩
def lmin_s16_578 : LagrangeMinCert := ⟨(8400000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 21181555120⟩
def lmin_s16_579 : LagrangeMinCert := ⟨(8500000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 21435156581⟩
def lmin_s16_580 : LagrangeMinCert := ⟨(8600000000 : ℚ), (577 : ℚ) / 10000, (289 : ℚ) / 5000, 4, (1 : ℚ) / 21688872612⟩
def lmin_s16_581 : LagrangeMinCert := ⟨(8900000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 22448952304⟩
def lmin_s16_582 : LagrangeMinCert := ⟨(9000000000 : ℚ), (287 : ℚ) / 5000, (23 : ℚ) / 400, 4, (1 : ℚ) / 22702531992⟩
def lmin_s16_583 : LagrangeMinCert := ⟨(9100000000 : ℚ), (573 : ℚ) / 10000, (287 : ℚ) / 5000, 4, (1 : ℚ) / 22956301940⟩
def lmin_s16_584 : LagrangeMinCert := ⟨(9500000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 23970435933⟩
def lmin_s16_585 : LagrangeMinCert := ⟨(9600000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 24224483403⟩
def lmin_s16_586 : LagrangeMinCert := ⟨(9700000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 24478879428⟩
def lmin_s16_587 : LagrangeMinCert := ⟨(10000000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 25239204787⟩
def lmin_s16_588 : LagrangeMinCert := ⟨(12000000000 : ℚ), (553 : ℚ) / 10000, (277 : ℚ) / 5000, 4, (1 : ℚ) / 30314615115⟩
def lmin_s16_589 : LagrangeMinCert := ⟨(13000000000 : ℚ), (137 : ℚ) / 2500, (549 : ℚ) / 10000, 4, (1 : ℚ) / 32851631410⟩
def lmin_s16_590 : LagrangeMinCert := ⟨(14000000000 : ℚ), (543 : ℚ) / 10000, (34 : ℚ) / 625, 4, (1 : ℚ) / 35390835618⟩
def lmin_s16_591 : LagrangeMinCert := ⟨(15000000000 : ℚ), (269 : ℚ) / 5000, (539 : ℚ) / 10000, 4, (1 : ℚ) / 37931352379⟩
def lmin_s16_592 : LagrangeMinCert := ⟨(16000000000 : ℚ), (267 : ℚ) / 5000, (107 : ℚ) / 2000, 4, (1 : ℚ) / 40471298618⟩
def lmin_s16_593 : LagrangeMinCert := ⟨(17000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 43012403291⟩
def lmin_s16_594 : LagrangeMinCert := ⟨(19000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 48098054384⟩
def lmin_s16_595 : LagrangeMinCert := ⟨(20000000000 : ℚ), (519 : ℚ) / 10000, (13 : ℚ) / 250, 4, (1 : ℚ) / 50638952997⟩
def lmin_s16_596 : LagrangeMinCert := ⟨(21000000000 : ℚ), (129 : ℚ) / 2500, (517 : ℚ) / 10000, 4, (1 : ℚ) / 53181618181⟩
def lmin_s16_597 : LagrangeMinCert := ⟨(22000000000 : ℚ), (513 : ℚ) / 10000, (257 : ℚ) / 5000, 4, (1 : ℚ) / 55724963402⟩
def lmin_s16_598 : LagrangeMinCert := ⟨(23000000000 : ℚ), (51 : ℚ) / 1000, (511 : ℚ) / 10000, 4, (1 : ℚ) / 58268886328⟩
def lmin_s16_599 : LagrangeMinCert := ⟨(24000000000 : ℚ), (507 : ℚ) / 10000, (127 : ℚ) / 2500, 4, (1 : ℚ) / 60814233701⟩
def lmin_s16_600 : LagrangeMinCert := ⟨(25000000000 : ℚ), (63 : ℚ) / 1250, (101 : ℚ) / 2000, 4, (1 : ℚ) / 63362759535⟩
def lmin_s16_601 : LagrangeMinCert := ⟨(26000000000 : ℚ), (251 : ℚ) / 5000, (503 : ℚ) / 10000, 4, (1 : ℚ) / 65902930159⟩
def lmin_s16_602 : LagrangeMinCert := ⟨(27000000000 : ℚ), (1 : ℚ) / 20, (501 : ℚ) / 10000, 4, (1 : ℚ) / 68446885944⟩
def lmin_s16_603 : LagrangeMinCert := ⟨(28000000000 : ℚ), (497 : ℚ) / 10000, (249 : ℚ) / 5000, 4, (1 : ℚ) / 70996549907⟩
def lmin_s16_604 : LagrangeMinCert := ⟨(33000000000 : ℚ), (487 : ℚ) / 10000, (61 : ℚ) / 1250, 4, (1 : ℚ) / 83725381244⟩
def lmin_s16_605 : LagrangeMinCert := ⟨(35000000000 : ℚ), (121 : ℚ) / 2500, (97 : ℚ) / 2000, 4, (1 : ℚ) / 88816320468⟩
def lmin_s16_606 : LagrangeMinCert := ⟨(37000000000 : ℚ), (6 : ℚ) / 125, (481 : ℚ) / 10000, 4, (1 : ℚ) / 93914501320⟩
def lmin_s16_607 : LagrangeMinCert := ⟨(38000000000 : ℚ), (479 : ℚ) / 10000, (6 : ℚ) / 125, 4, (1 : ℚ) / 96458375507⟩
def lmin_s16_608 : LagrangeMinCert := ⟨(43000000000 : ℚ), (471 : ℚ) / 10000, (59 : ℚ) / 1250, 4, (1 : ℚ) / 109203146628⟩
def lmin_s16_609 : LagrangeMinCert := ⟨(47000000000 : ℚ), (233 : ℚ) / 5000, (467 : ℚ) / 10000, 4, (1 : ℚ) / 119395190909⟩
def lmin_s16_610 : LagrangeMinCert := ⟨(48000000000 : ℚ), (93 : ℚ) / 2000, (233 : ℚ) / 5000, 4, (1 : ℚ) / 121942907324⟩
def lmin_s16_611 : LagrangeMinCert := ⟨(49000000000 : ℚ), (463 : ℚ) / 10000, (29 : ℚ) / 625, 4, (1 : ℚ) / 124505354677⟩
def lmin_s16_612 : LagrangeMinCert := ⟨(52000000000 : ℚ), (23 : ℚ) / 500, (461 : ℚ) / 10000, 4, (1 : ℚ) / 132143710893⟩
def lmin_s16_613 : LagrangeMinCert := ⟨(55000000000 : ℚ), (457 : ℚ) / 10000, (229 : ℚ) / 5000, 4, (1 : ℚ) / 139790722606⟩
def lmin_s16_614 : LagrangeMinCert := ⟨(57000000000 : ℚ), (91 : ℚ) / 2000, (57 : ℚ) / 1250, 4, (1 : ℚ) / 144890722462⟩
def lmin_s16_615 : LagrangeMinCert := ⟨(67000000000 : ℚ), (223 : ℚ) / 5000, (447 : ℚ) / 10000, 4, (1 : ℚ) / 170397775107⟩
def lmin_s16_616 : LagrangeMinCert := ⟨(70000000000 : ℚ), (443 : ℚ) / 10000, (111 : ℚ) / 2500, 4, (1 : ℚ) / 178058710787⟩
def lmin_s16_617 : LagrangeMinCert := ⟨(88000000000 : ℚ), (431 : ℚ) / 10000, (27 : ℚ) / 625, 4, (1 : ℚ) / 223988691097⟩
def lmin_s16_618 : LagrangeMinCert := ⟨(95000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 241884073249⟩
def lmin_s16_619 : LagrangeMinCert := ⟨(120000000000 : ℚ), (207 : ℚ) / 5000, (83 : ℚ) / 2000, 4, (1 : ℚ) / 305707203626⟩
def lmin_s16_620 : LagrangeMinCert := ⟨(150000000000 : ℚ), (403 : ℚ) / 10000, (101 : ℚ) / 2500, 4, (1 : ℚ) / 382332345033⟩
def lmin_s16_621 : LagrangeMinCert := ⟨(160000000000 : ℚ), (399 : ℚ) / 10000, (1 : ℚ) / 25, 4, (1 : ℚ) / 407923658904⟩
def lmin_s16_622 : LagrangeMinCert := ⟨(180000000000 : ℚ), (393 : ℚ) / 10000, (197 : ℚ) / 5000, 4, (1 : ℚ) / 459056133751⟩
def lmin_s16_623 : LagrangeMinCert := ⟨(190000000000 : ℚ), (391 : ℚ) / 10000, (49 : ℚ) / 1250, 4, (1 : ℚ) / 484550505968⟩
def lmin_s16_624 : LagrangeMinCert := ⟨(220000000000 : ℚ), (24 : ℚ) / 625, (77 : ℚ) / 2000, 4, (1 : ℚ) / 561228066600⟩
def lmin_s16_625 : LagrangeMinCert := ⟨(240000000000 : ℚ), (379 : ℚ) / 10000, (19 : ℚ) / 500, 4, (1 : ℚ) / 612451694474⟩
def lmin_s16_626 : LagrangeMinCert := ⟨(330000000000 : ℚ), (73 : ℚ) / 2000, (183 : ℚ) / 5000, 4, (1 : ℚ) / 842476016838⟩
def lmin_s16_627 : LagrangeMinCert := ⟨(430000000000 : ℚ), (353 : ℚ) / 10000, (177 : ℚ) / 5000, 4, (1 : ℚ) / 1098224330624⟩
def lmin_s16_628 : LagrangeMinCert := ⟨(470000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 1200536962903⟩
def lmin_s16_629 : LagrangeMinCert := ⟨(2100000000000 : ℚ), (289 : ℚ) / 10000, (29 : ℚ) / 1000, 4, (1 : ℚ) / 5369975834848⟩
def lmout_s16_0 : LagrangeMoutCert := ⟨(0 : ℚ), (113 : ℚ) / 128, (57 : ℚ) / 64, 1, (263104658380064637749556633925582848 : ℚ) / 31209709320485314764017124510323904157681⟩
def lmout_s16_1 : LagrangeMoutCert := ⟨(1 : ℚ), (99 : ℚ) / 128, (25 : ℚ) / 32, 2, (1 : ℚ) / 130841⟩
def lmout_s16_2 : LagrangeMoutCert := ⟨(3 : ℚ) / 2, (3 : ℚ) / 4, (97 : ℚ) / 128, 2, (1 : ℚ) / 134976⟩
def lmout_s16_3 : LagrangeMoutCert := ⟨(2 : ℚ), (47 : ℚ) / 64, (95 : ℚ) / 128, 2, (1 : ℚ) / 138523⟩
def lmout_s16_4 : LagrangeMoutCert := ⟨(5 : ℚ) / 2, (23 : ℚ) / 32, (93 : ℚ) / 128, 2, (1 : ℚ) / 141664⟩
def lmout_s16_5 : LagrangeMoutCert := ⟨(115 : ℚ), (1 : ℚ) / 2, (65 : ℚ) / 128, 2, (1 : ℚ) / 299103⟩
def lmout_s16_6 : LagrangeMoutCert := ⟨(159 : ℚ), (61 : ℚ) / 128, (31 : ℚ) / 64, 2, (1 : ℚ) / 329671⟩
def lmout_s16_7 : LagrangeMoutCert := ⟨(270 : ℚ), (29 : ℚ) / 64, (59 : ℚ) / 128, 2, (1 : ℚ) / 390177⟩
def lmout_s16_8 : LagrangeMoutCert := ⟨(290 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 400123⟩
def lmout_s16_9 : LagrangeMoutCert := ⟨(300 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 404426⟩
def lmout_s16_10 : LagrangeMoutCert := ⟨(310 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 408777⟩
def lmout_s16_11 : LagrangeMoutCert := ⟨(320 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 413174⟩
def lmout_s16_12 : LagrangeMoutCert := ⟨(330 : ℚ), (57 : ℚ) / 128, (29 : ℚ) / 64, 2, (1 : ℚ) / 417618⟩
def lmout_s16_13 : LagrangeMoutCert := ⟨(370 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 434397⟩
def lmout_s16_14 : LagrangeMoutCert := ⟨(380 : ℚ), (7 : ℚ) / 16, (57 : ℚ) / 128, 2, (1 : ℚ) / 438471⟩
def lmout_s16_15 : LagrangeMoutCert := ⟨(440 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 461769⟩
def lmout_s16_16 : LagrangeMoutCert := ⟨(450 : ℚ), (55 : ℚ) / 128, (7 : ℚ) / 16, 2, (1 : ℚ) / 465537⟩
def lmout_s16_17 : LagrangeMoutCert := ⟨(500 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 483607⟩
def lmout_s16_18 : LagrangeMoutCert := ⟨(520 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 490481⟩
def lmout_s16_19 : LagrangeMoutCert := ⟨(530 : ℚ), (27 : ℚ) / 64, (55 : ℚ) / 128, 2, (1 : ℚ) / 493954⟩
def lmout_s16_20 : LagrangeMoutCert := ⟨(550 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 501510⟩
def lmout_s16_21 : LagrangeMoutCert := ⟨(560 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 504584⟩
def lmout_s16_22 : LagrangeMoutCert := ⟨(580 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 510788⟩
def lmout_s16_23 : LagrangeMoutCert := ⟨(610 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 520237⟩
def lmout_s16_24 : LagrangeMoutCert := ⟨(620 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 523425⟩
def lmout_s16_25 : LagrangeMoutCert := ⟨(630 : ℚ), (53 : ℚ) / 128, (27 : ℚ) / 64, 2, (1 : ℚ) / 526633⟩
def lmout_s16_26 : LagrangeMoutCert := ⟨(650 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 533703⟩
def lmout_s16_27 : LagrangeMoutCert := ⟨(670 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 539364⟩
def lmout_s16_28 : LagrangeMoutCert := ⟨(690 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 545085⟩
def lmout_s16_29 : LagrangeMoutCert := ⟨(700 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 547968⟩
def lmout_s16_30 : LagrangeMoutCert := ⟨(720 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 553780⟩
def lmout_s16_31 : LagrangeMoutCert := ⟨(730 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 556709⟩
def lmout_s16_32 : LagrangeMoutCert := ⟨(740 : ℚ), (13 : ℚ) / 32, (53 : ℚ) / 128, 2, (1 : ℚ) / 559654⟩
def lmout_s16_33 : LagrangeMoutCert := ⟨(770 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 569250⟩
def lmout_s16_34 : LagrangeMoutCert := ⟨(790 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 574444⟩
def lmout_s16_35 : LagrangeMoutCert := ⟨(810 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 579686⟩
def lmout_s16_36 : LagrangeMoutCert := ⟨(820 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 582325⟩
def lmout_s16_37 : LagrangeMoutCert := ⟨(830 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 584975⟩
def lmout_s16_38 : LagrangeMoutCert := ⟨(850 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 590313⟩
def lmout_s16_39 : LagrangeMoutCert := ⟨(870 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 595700⟩
def lmout_s16_40 : LagrangeMoutCert := ⟨(890 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 601135⟩
def lmout_s16_41 : LagrangeMoutCert := ⟨(900 : ℚ), (51 : ℚ) / 128, (13 : ℚ) / 32, 2, (1 : ℚ) / 603872⟩
def lmout_s16_42 : LagrangeMoutCert := ⟨(910 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 607553⟩
def lmout_s16_43 : LagrangeMoutCert := ⟨(940 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 614700⟩
def lmout_s16_44 : LagrangeMoutCert := ⟨(950 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 617101⟩
def lmout_s16_45 : LagrangeMoutCert := ⟨(960 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 619511⟩
def lmout_s16_46 : LagrangeMoutCert := ⟨(980 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 624359⟩
def lmout_s16_47 : LagrangeMoutCert := ⟨(1000 : ℚ), (25 : ℚ) / 64, (51 : ℚ) / 128, 2, (1 : ℚ) / 629246⟩
def lmout_s16_48 : LagrangeMoutCert := ⟨(1100 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 654728⟩
def lmout_s16_49 : LagrangeMoutCert := ⟨(1200 : ℚ), (49 : ℚ) / 128, (25 : ℚ) / 64, 2, (1 : ℚ) / 676931⟩
def lmout_s16_50 : LagrangeMoutCert := ⟨(1300 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 700913⟩
def lmout_s16_51 : LagrangeMoutCert := ⟨(1400 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 721133⟩
def lmout_s16_52 : LagrangeMoutCert := ⟨(1500 : ℚ), (3 : ℚ) / 8, (49 : ℚ) / 128, 2, (1 : ℚ) / 741936⟩
def lmout_s16_53 : LagrangeMoutCert := ⟨(1600 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 763149⟩
def lmout_s16_54 : LagrangeMoutCert := ⟨(1700 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 781818⟩
def lmout_s16_55 : LagrangeMoutCert := ⟨(1800 : ℚ), (47 : ℚ) / 128, (3 : ℚ) / 8, 2, (1 : ℚ) / 800944⟩
def lmout_s16_56 : LagrangeMoutCert := ⟨(1900 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 821067⟩
def lmout_s16_57 : LagrangeMoutCert := ⟨(2100 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 855371⟩
def lmout_s16_58 : LagrangeMoutCert := ⟨(2200 : ℚ), (23 : ℚ) / 64, (47 : ℚ) / 128, 2, (1 : ℚ) / 873056⟩
def lmout_s16_59 : LagrangeMoutCert := ⟨(2300 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 891511⟩
def lmout_s16_60 : LagrangeMoutCert := ⟨(2400 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 907037⟩
def lmout_s16_61 : LagrangeMoutCert := ⟨(2500 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 922832⟩
def lmout_s16_62 : LagrangeMoutCert := ⟨(2600 : ℚ), (45 : ℚ) / 128, (23 : ℚ) / 64, 2, (1 : ℚ) / 938902⟩
def lmout_s16_63 : LagrangeMoutCert := ⟨(2700 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 957971⟩
def lmout_s16_64 : LagrangeMoutCert := ⟨(2800 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 971970⟩
def lmout_s16_65 : LagrangeMoutCert := ⟨(3000 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1000585⟩
def lmout_s16_66 : LagrangeMoutCert := ⟨(3100 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1015207⟩
def lmout_s16_67 : LagrangeMoutCert := ⟨(3200 : ℚ), (11 : ℚ) / 32, (45 : ℚ) / 128, 2, (1 : ℚ) / 1030042⟩
def lmout_s16_68 : LagrangeMoutCert := ⟨(3300 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1047773⟩
def lmout_s16_69 : LagrangeMoutCert := ⟨(3400 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1060572⟩
def lmout_s16_70 : LagrangeMoutCert := ⟨(3500 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1073527⟩
def lmout_s16_71 : LagrangeMoutCert := ⟨(3600 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1086640⟩
def lmout_s16_72 : LagrangeMoutCert := ⟨(3700 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1099913⟩
def lmout_s16_73 : LagrangeMoutCert := ⟨(3800 : ℚ), (43 : ℚ) / 128, (11 : ℚ) / 32, 2, (1 : ℚ) / 1113348⟩
def lmout_s16_74 : LagrangeMoutCert := ⟨(4000 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1144422⟩
def lmout_s16_75 : LagrangeMoutCert := ⟨(4100 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1156059⟩
def lmout_s16_76 : LagrangeMoutCert := ⟨(4200 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1167814⟩
def lmout_s16_77 : LagrangeMoutCert := ⟨(4300 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1179689⟩
def lmout_s16_78 : LagrangeMoutCert := ⟨(4400 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1191684⟩
def lmout_s16_79 : LagrangeMoutCert := ⟨(4600 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1216041⟩
def lmout_s16_80 : LagrangeMoutCert := ⟨(4700 : ℚ), (21 : ℚ) / 64, (43 : ℚ) / 128, 2, (1 : ℚ) / 1228406⟩
def lmout_s16_81 : LagrangeMoutCert := ⟨(4900 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1257845⟩
def lmout_s16_82 : LagrangeMoutCert := ⟨(5100 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1279136⟩
def lmout_s16_83 : LagrangeMoutCert := ⟨(5200 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1289916⟩
def lmout_s16_84 : LagrangeMoutCert := ⟨(5300 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1300787⟩
def lmout_s16_85 : LagrangeMoutCert := ⟨(5500 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1322804⟩
def lmout_s16_86 : LagrangeMoutCert := ⟨(5600 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1333952⟩
def lmout_s16_87 : LagrangeMoutCert := ⟨(5900 : ℚ), (41 : ℚ) / 128, (21 : ℚ) / 64, 2, (1 : ℚ) / 1367962⟩
def lmout_s16_88 : LagrangeMoutCert := ⟨(6000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1385145⟩
def lmout_s16_89 : LagrangeMoutCert := ⟨(6200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1404474⟩
def lmout_s16_90 : LagrangeMoutCert := ⟨(6300 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1414239⟩
def lmout_s16_91 : LagrangeMoutCert := ⟨(6400 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1424072⟩
def lmout_s16_92 : LagrangeMoutCert := ⟨(6500 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1433974⟩
def lmout_s16_93 : LagrangeMoutCert := ⟨(6600 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1443944⟩
def lmout_s16_94 : LagrangeMoutCert := ⟨(6700 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1453984⟩
def lmout_s16_95 : LagrangeMoutCert := ⟨(6900 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1474273⟩
def lmout_s16_96 : LagrangeMoutCert := ⟨(7000 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1484523⟩
def lmout_s16_97 : LagrangeMoutCert := ⟨(7200 : ℚ), (5 : ℚ) / 16, (41 : ℚ) / 128, 2, (1 : ℚ) / 1505238⟩
def lmout_s16_98 : LagrangeMoutCert := ⟨(7500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1541949⟩
def lmout_s16_99 : LagrangeMoutCert := ⟨(7600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1550752⟩
def lmout_s16_100 : LagrangeMoutCert := ⟨(7800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1568508⟩
def lmout_s16_101 : LagrangeMoutCert := ⟨(7900 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1577462⟩
def lmout_s16_102 : LagrangeMoutCert := ⟨(8000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1586467⟩
def lmout_s16_103 : LagrangeMoutCert := ⟨(8100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1595523⟩
def lmout_s16_104 : LagrangeMoutCert := ⟨(8200 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1604631⟩
def lmout_s16_105 : LagrangeMoutCert := ⟨(8300 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1613792⟩
def lmout_s16_106 : LagrangeMoutCert := ⟨(8400 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1623004⟩
def lmout_s16_107 : LagrangeMoutCert := ⟨(8500 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1632269⟩
def lmout_s16_108 : LagrangeMoutCert := ⟨(8600 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1641586⟩
def lmout_s16_109 : LagrangeMoutCert := ⟨(8800 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1660382⟩
def lmout_s16_110 : LagrangeMoutCert := ⟨(8900 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1669860⟩
def lmout_s16_111 : LagrangeMoutCert := ⟨(9000 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1679392⟩
def lmout_s16_112 : LagrangeMoutCert := ⟨(9100 : ℚ), (39 : ℚ) / 128, (5 : ℚ) / 16, 2, (1 : ℚ) / 1688978⟩
def lmout_s16_113 : LagrangeMoutCert := ⟨(9200 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1706692⟩
def lmout_s16_114 : LagrangeMoutCert := ⟨(9400 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1722646⟩
def lmout_s16_115 : LagrangeMoutCert := ⟨(9500 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1730679⟩
def lmout_s16_116 : LagrangeMoutCert := ⟨(10000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1771408⟩
def lmout_s16_117 : LagrangeMoutCert := ⟨(11000 : ℚ), (19 : ℚ) / 64, (39 : ℚ) / 128, 2, (1 : ℚ) / 1855760⟩
def lmout_s16_118 : LagrangeMoutCert := ⟨(12000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 1945232⟩
def lmout_s16_119 : LagrangeMoutCert := ⟨(13000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2020190⟩
def lmout_s16_120 : LagrangeMoutCert := ⟨(14000 : ℚ), (37 : ℚ) / 128, (19 : ℚ) / 64, 2, (1 : ℚ) / 2098035⟩
def lmout_s16_121 : LagrangeMoutCert := ⟨(15000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2181379⟩
def lmout_s16_122 : LagrangeMoutCert := ⟨(16000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2249057⟩
def lmout_s16_123 : LagrangeMoutCert := ⟨(17000 : ℚ), (9 : ℚ) / 32, (37 : ℚ) / 128, 2, (1 : ℚ) / 2318832⟩
def lmout_s16_124 : LagrangeMoutCert := ⟨(18000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2407423⟩
def lmout_s16_125 : LagrangeMoutCert := ⟨(19000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2467229⟩
def lmout_s16_126 : LagrangeMoutCert := ⟨(20000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2528518⟩
def lmout_s16_127 : LagrangeMoutCert := ⟨(21000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2591329⟩
def lmout_s16_128 : LagrangeMoutCert := ⟨(22000 : ℚ), (35 : ℚ) / 128, (9 : ℚ) / 32, 2, (1 : ℚ) / 2655699⟩
def lmout_s16_129 : LagrangeMoutCert := ⟨(23000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2739978⟩
def lmout_s16_130 : LagrangeMoutCert := ⟨(24000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2794155⟩
def lmout_s16_131 : LagrangeMoutCert := ⟨(25000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2849402⟩
def lmout_s16_132 : LagrangeMoutCert := ⟨(26000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2905740⟩
def lmout_s16_133 : LagrangeMoutCert := ⟨(27000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 2963191⟩
def lmout_s16_134 : LagrangeMoutCert := ⟨(28000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3021777⟩
def lmout_s16_135 : LagrangeMoutCert := ⟨(29000 : ℚ), (17 : ℚ) / 64, (35 : ℚ) / 128, 2, (1 : ℚ) / 3081520⟩
def lmout_s16_136 : LagrangeMoutCert := ⟨(30000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3157337⟩
def lmout_s16_137 : LagrangeMoutCert := ⟨(31000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3206707⟩
def lmout_s16_138 : LagrangeMoutCert := ⟨(32000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3256849⟩
def lmout_s16_139 : LagrangeMoutCert := ⟨(33000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3307774⟩
def lmout_s16_140 : LagrangeMoutCert := ⟨(34000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3359494⟩
def lmout_s16_141 : LagrangeMoutCert := ⟨(35000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3412022⟩
def lmout_s16_142 : LagrangeMoutCert := ⟨(36000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3465371⟩
def lmout_s16_143 : LagrangeMoutCert := ⟨(37000 : ℚ), (33 : ℚ) / 128, (17 : ℚ) / 64, 2, (1 : ℚ) / 3519552⟩
def lmout_s16_144 : LagrangeMoutCert := ⟨(38000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3600173⟩
def lmout_s16_145 : LagrangeMoutCert := ⟨(39000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3644386⟩
def lmout_s16_146 : LagrangeMoutCert := ⟨(40000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3689140⟩
def lmout_s16_147 : LagrangeMoutCert := ⟨(41000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3734444⟩
def lmout_s16_148 : LagrangeMoutCert := ⟨(42000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3780304⟩
def lmout_s16_149 : LagrangeMoutCert := ⟨(43000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3826726⟩
def lmout_s16_150 : LagrangeMoutCert := ⟨(44000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3873718⟩
def lmout_s16_151 : LagrangeMoutCert := ⟨(45000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3921286⟩
def lmout_s16_152 : LagrangeMoutCert := ⟨(46000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 3969438⟩
def lmout_s16_153 : LagrangeMoutCert := ⟨(47000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4018180⟩
def lmout_s16_154 : LagrangeMoutCert := ⟨(48000 : ℚ), (1 : ℚ) / 4, (33 : ℚ) / 128, 2, (1 : ℚ) / 4067519⟩
def lmout_s16_155 : LagrangeMoutCert := ⟨(49000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4152054⟩
def lmout_s16_156 : LagrangeMoutCert := ⟨(51000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4231930⟩
def lmout_s16_157 : LagrangeMoutCert := ⟨(52000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4272442⟩
def lmout_s16_158 : LagrangeMoutCert := ⟨(53000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4313342⟩
def lmout_s16_159 : LagrangeMoutCert := ⟨(54000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4354632⟩
def lmout_s16_160 : LagrangeMoutCert := ⟨(55000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4396318⟩
def lmout_s16_161 : LagrangeMoutCert := ⟨(56000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4438402⟩
def lmout_s16_162 : LagrangeMoutCert := ⟨(57000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4480888⟩
def lmout_s16_163 : LagrangeMoutCert := ⟨(58000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4523781⟩
def lmout_s16_164 : LagrangeMoutCert := ⟨(59000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4567084⟩
def lmout_s16_165 : LagrangeMoutCert := ⟨(60000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4610801⟩
def lmout_s16_166 : LagrangeMoutCert := ⟨(61000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4654935⟩
def lmout_s16_167 : LagrangeMoutCert := ⟨(62000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 2, (1 : ℚ) / 4699492⟩
def lmout_s16_168 : LagrangeMoutCert := ⟨(63000 : ℚ), (31 : ℚ) / 128, (1 : ℚ) / 4, 4, (1 : ℚ) / 4744614⟩
def lmout_s16_169 : LagrangeMoutCert := ⟨(64000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4833282⟩
def lmout_s16_170 : LagrangeMoutCert := ⟨(65000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4869062⟩
def lmout_s16_171 : LagrangeMoutCert := ⟨(66000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4905107⟩
def lmout_s16_172 : LagrangeMoutCert := ⟨(68000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 4977998⟩
def lmout_s16_173 : LagrangeMoutCert := ⟨(69000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5014849⟩
def lmout_s16_174 : LagrangeMoutCert := ⟨(70000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5051972⟩
def lmout_s16_175 : LagrangeMoutCert := ⟨(71000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5089369⟩
def lmout_s16_176 : LagrangeMoutCert := ⟨(72000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5127043⟩
def lmout_s16_177 : LagrangeMoutCert := ⟨(73000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5164996⟩
def lmout_s16_178 : LagrangeMoutCert := ⟨(74000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5203229⟩
def lmout_s16_179 : LagrangeMoutCert := ⟨(75000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5241745⟩
def lmout_s16_180 : LagrangeMoutCert := ⟨(76000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5280546⟩
def lmout_s16_181 : LagrangeMoutCert := ⟨(77000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5319633⟩
def lmout_s16_182 : LagrangeMoutCert := ⟨(78000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5359010⟩
def lmout_s16_183 : LagrangeMoutCert := ⟨(79000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5398677⟩
def lmout_s16_184 : LagrangeMoutCert := ⟨(80000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5438638⟩
def lmout_s16_185 : LagrangeMoutCert := ⟨(81000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 2, (1 : ℚ) / 5478894⟩
def lmout_s16_186 : LagrangeMoutCert := ⟨(82000 : ℚ), (15 : ℚ) / 64, (31 : ℚ) / 128, 4, (1 : ℚ) / 5519616⟩
def lmout_s16_187 : LagrangeMoutCert := ⟨(83000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5627118⟩
def lmout_s16_188 : LagrangeMoutCert := ⟨(84000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5659054⟩
def lmout_s16_189 : LagrangeMoutCert := ⟨(85000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5691172⟩
def lmout_s16_190 : LagrangeMoutCert := ⟨(86000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5723471⟩
def lmout_s16_191 : LagrangeMoutCert := ⟨(87000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5755954⟩
def lmout_s16_192 : LagrangeMoutCert := ⟨(89000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5821473⟩
def lmout_s16_193 : LagrangeMoutCert := ⟨(90000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5854512⟩
def lmout_s16_194 : LagrangeMoutCert := ⟨(91000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5887737⟩
def lmout_s16_195 : LagrangeMoutCert := ⟨(92000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5921151⟩
def lmout_s16_196 : LagrangeMoutCert := ⟨(93000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5954755⟩
def lmout_s16_197 : LagrangeMoutCert := ⟨(94000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 5988549⟩
def lmout_s16_198 : LagrangeMoutCert := ⟨(96000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6056713⟩
def lmout_s16_199 : LagrangeMoutCert := ⟨(97000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6091085⟩
def lmout_s16_200 : LagrangeMoutCert := ⟨(99000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6160414⟩
def lmout_s16_201 : LagrangeMoutCert := ⟨(100000 : ℚ), (29 : ℚ) / 128, (15 : ℚ) / 64, 2, (1 : ℚ) / 6195374⟩
def lmout_s16_202 : LagrangeMoutCert := ⟨(110000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 7525184⟩
def lmout_s16_203 : LagrangeMoutCert := ⟨(120000 : ℚ), (57 : ℚ) / 256, (29 : ℚ) / 128, 2, (1 : ℚ) / 7906226⟩
def lmout_s16_204 : LagrangeMoutCert := ⟨(130000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 2, (1 : ℚ) / 8321027⟩
def lmout_s16_205 : LagrangeMoutCert := ⟨(140000 : ℚ), (7 : ℚ) / 32, (57 : ℚ) / 256, 4, (1 : ℚ) / 8686985⟩
def lmout_s16_206 : LagrangeMoutCert := ⟨(150000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 9088578⟩
def lmout_s16_207 : LagrangeMoutCert := ⟨(160000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 2, (1 : ℚ) / 9434516⟩
def lmout_s16_208 : LagrangeMoutCert := ⟨(170000 : ℚ), (55 : ℚ) / 256, (7 : ℚ) / 32, 4, (1 : ℚ) / 9793978⟩
def lmout_s16_209 : LagrangeMoutCert := ⟨(180000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 2, (1 : ℚ) / 10160985⟩
def lmout_s16_210 : LagrangeMoutCert := ⟨(190000 : ℚ), (27 : ℚ) / 128, (55 : ℚ) / 256, 4, (1 : ℚ) / 10495512⟩
def lmout_s16_211 : LagrangeMoutCert := ⟨(200000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 10881372⟩
def lmout_s16_212 : LagrangeMoutCert := ⟨(210000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 2, (1 : ℚ) / 11189865⟩
def lmout_s16_213 : LagrangeMoutCert := ⟨(220000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 11507471⟩
def lmout_s16_214 : LagrangeMoutCert := ⟨(230000 : ℚ), (53 : ℚ) / 256, (27 : ℚ) / 128, 4, (1 : ℚ) / 11833777⟩
def lmout_s16_215 : LagrangeMoutCert := ⟨(240000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 2, (1 : ℚ) / 12186704⟩
def lmout_s16_216 : LagrangeMoutCert := ⟨(250000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 12484120⟩
def lmout_s16_217 : LagrangeMoutCert := ⟨(260000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 12788480⟩
def lmout_s16_218 : LagrangeMoutCert := ⟨(270000 : ℚ), (13 : ℚ) / 64, (53 : ℚ) / 256, 4, (1 : ℚ) / 13100258⟩
def lmout_s16_219 : LagrangeMoutCert := ⟨(280000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 13445402⟩
def lmout_s16_220 : LagrangeMoutCert := ⟨(290000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 2, (1 : ℚ) / 13726408⟩
def lmout_s16_221 : LagrangeMoutCert := ⟨(300000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 14013759⟩
def lmout_s16_222 : LagrangeMoutCert := ⟨(310000 : ℚ), (51 : ℚ) / 256, (13 : ℚ) / 64, 4, (1 : ℚ) / 14306706⟩
def lmout_s16_223 : LagrangeMoutCert := ⟨(320000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 14674710⟩
def lmout_s16_224 : LagrangeMoutCert := ⟨(330000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 2, (1 : ℚ) / 14936943⟩
def lmout_s16_225 : LagrangeMoutCert := ⟨(340000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 15204309⟩
def lmout_s16_226 : LagrangeMoutCert := ⟨(350000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 15476059⟩
def lmout_s16_227 : LagrangeMoutCert := ⟨(360000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 15752665⟩
def lmout_s16_228 : LagrangeMoutCert := ⟨(370000 : ℚ), (25 : ℚ) / 128, (51 : ℚ) / 256, 4, (1 : ℚ) / 16034215⟩
def lmout_s16_229 : LagrangeMoutCert := ⟨(380000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 16388907⟩
def lmout_s16_230 : LagrangeMoutCert := ⟨(390000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 2, (1 : ℚ) / 16638555⟩
def lmout_s16_231 : LagrangeMoutCert := ⟨(400000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 16892515⟩
def lmout_s16_232 : LagrangeMoutCert := ⟨(410000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17149888⟩
def lmout_s16_233 : LagrangeMoutCert := ⟨(420000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17411182⟩
def lmout_s16_234 : LagrangeMoutCert := ⟨(430000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17676455⟩
def lmout_s16_235 : LagrangeMoutCert := ⟨(440000 : ℚ), (49 : ℚ) / 256, (25 : ℚ) / 128, 4, (1 : ℚ) / 17945770⟩
def lmout_s16_236 : LagrangeMoutCert := ⟨(450000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 18295727⟩
def lmout_s16_237 : LagrangeMoutCert := ⟨(460000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 2, (1 : ℚ) / 18532550⟩
def lmout_s16_238 : LagrangeMoutCert := ⟨(470000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 18773004⟩
def lmout_s16_239 : LagrangeMoutCert := ⟨(480000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19016055⟩
def lmout_s16_240 : LagrangeMoutCert := ⟨(490000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19262253⟩
def lmout_s16_241 : LagrangeMoutCert := ⟨(500000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19511638⟩
def lmout_s16_242 : LagrangeMoutCert := ⟨(510000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 19764251⟩
def lmout_s16_243 : LagrangeMoutCert := ⟨(520000 : ℚ), (3 : ℚ) / 16, (49 : ℚ) / 256, 4, (1 : ℚ) / 20020134⟩
def lmout_s16_244 : LagrangeMoutCert := ⟨(530000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 20383779⟩
def lmout_s16_245 : LagrangeMoutCert := ⟨(540000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 2, (1 : ℚ) / 20607248⟩
def lmout_s16_246 : LagrangeMoutCert := ⟨(560000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21062223⟩
def lmout_s16_247 : LagrangeMoutCert := ⟨(570000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21293177⟩
def lmout_s16_248 : LagrangeMoutCert := ⟨(580000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21526664⟩
def lmout_s16_249 : LagrangeMoutCert := ⟨(590000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 21762710⟩
def lmout_s16_250 : LagrangeMoutCert := ⟨(600000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 22001344⟩
def lmout_s16_251 : LagrangeMoutCert := ⟨(610000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 22242595⟩
def lmout_s16_252 : LagrangeMoutCert := ⟨(620000 : ℚ), (47 : ℚ) / 256, (3 : ℚ) / 16, 4, (1 : ℚ) / 22486491⟩
def lmout_s16_253 : LagrangeMoutCert := ⟨(630000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 22858931⟩
def lmout_s16_254 : LagrangeMoutCert := ⟨(640000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 23070442⟩
def lmout_s16_255 : LagrangeMoutCert := ⟨(650000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 2, (1 : ℚ) / 23283908⟩
def lmout_s16_256 : LagrangeMoutCert := ⟨(660000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 23500081⟩
def lmout_s16_257 : LagrangeMoutCert := ⟨(670000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 23717570⟩
def lmout_s16_258 : LagrangeMoutCert := ⟨(680000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 23937073⟩
def lmout_s16_259 : LagrangeMoutCert := ⟨(690000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24158606⟩
def lmout_s16_260 : LagrangeMoutCert := ⟨(700000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24382190⟩
def lmout_s16_261 : LagrangeMoutCert := ⟨(710000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 24607842⟩
def lmout_s16_262 : LagrangeMoutCert := ⟨(730000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 25065430⟩
def lmout_s16_263 : LagrangeMoutCert := ⟨(740000 : ℚ), (23 : ℚ) / 128, (47 : ℚ) / 256, 4, (1 : ℚ) / 25297405⟩
def lmout_s16_264 : LagrangeMoutCert := ⟨(750000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 25689304⟩
def lmout_s16_265 : LagrangeMoutCert := ⟨(760000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 2, (1 : ℚ) / 25889194⟩
def lmout_s16_266 : LagrangeMoutCert := ⟨(780000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26294446⟩
def lmout_s16_267 : LagrangeMoutCert := ⟨(790000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26499088⟩
def lmout_s16_268 : LagrangeMoutCert := ⟨(800000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26705322⟩
def lmout_s16_269 : LagrangeMoutCert := ⟨(810000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 26913161⟩
def lmout_s16_270 : LagrangeMoutCert := ⟨(820000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27122617⟩
def lmout_s16_271 : LagrangeMoutCert := ⟨(830000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27333704⟩
def lmout_s16_272 : LagrangeMoutCert := ⟨(840000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27546432⟩
def lmout_s16_273 : LagrangeMoutCert := ⟨(850000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27760817⟩
def lmout_s16_274 : LagrangeMoutCert := ⟨(860000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 27976869⟩
def lmout_s16_275 : LagrangeMoutCert := ⟨(870000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 28194603⟩
def lmout_s16_276 : LagrangeMoutCert := ⟨(880000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 28414030⟩
def lmout_s16_277 : LagrangeMoutCert := ⟨(890000 : ℚ), (45 : ℚ) / 256, (23 : ℚ) / 128, 4, (1 : ℚ) / 28635166⟩
def lmout_s16_278 : LagrangeMoutCert := ⟨(900000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 29042315⟩
def lmout_s16_279 : LagrangeMoutCert := ⟨(910000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 29231620⟩
def lmout_s16_280 : LagrangeMoutCert := ⟨(920000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 2, (1 : ℚ) / 29422157⟩
def lmout_s16_281 : LagrangeMoutCert := ⟨(930000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 29614834⟩
def lmout_s16_282 : LagrangeMoutCert := ⟨(940000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 29807912⟩
def lmout_s16_283 : LagrangeMoutCert := ⟨(950000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30002249⟩
def lmout_s16_284 : LagrangeMoutCert := ⟨(960000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30197853⟩
def lmout_s16_285 : LagrangeMoutCert := ⟨(970000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30394732⟩
def lmout_s16_286 : LagrangeMoutCert := ⟨(980000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30592894⟩
def lmout_s16_287 : LagrangeMoutCert := ⟨(990000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30792348⟩
def lmout_s16_288 : LagrangeMoutCert := ⟨(1000000 : ℚ), (11 : ℚ) / 64, (45 : ℚ) / 256, 4, (1 : ℚ) / 30993102⟩
def lmout_s16_289 : LagrangeMoutCert := ⟨(1100000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 2, (1 : ℚ) / 33236333⟩
def lmout_s16_290 : LagrangeMoutCert := ⟨(1200000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 35090158⟩
def lmout_s16_291 : LagrangeMoutCert := ⟨(1300000 : ℚ), (43 : ℚ) / 256, (11 : ℚ) / 64, 4, (1 : ℚ) / 37046310⟩
def lmout_s16_292 : LagrangeMoutCert := ⟨(1400000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 39063036⟩
def lmout_s16_293 : LagrangeMoutCert := ⟨(1500000 : ℚ), (21 : ℚ) / 128, (43 : ℚ) / 256, 4, (1 : ℚ) / 40864732⟩
def lmout_s16_294 : LagrangeMoutCert := ⟨(1600000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 2, (1 : ℚ) / 43031673⟩
def lmout_s16_295 : LagrangeMoutCert := ⟨(1700000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 44668793⟩
def lmout_s16_296 : LagrangeMoutCert := ⟨(1800000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 46366860⟩
def lmout_s16_297 : LagrangeMoutCert := ⟨(1900000 : ℚ), (41 : ℚ) / 256, (21 : ℚ) / 128, 4, (1 : ℚ) / 48129468⟩
def lmout_s16_298 : LagrangeMoutCert := ⟨(2000000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 50147067⟩
def lmout_s16_299 : LagrangeMoutCert := ⟨(2100000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 51711776⟩
def lmout_s16_300 : LagrangeMoutCert := ⟨(2200000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 53325300⟩
def lmout_s16_301 : LagrangeMoutCert := ⟨(2300000 : ℚ), (5 : ℚ) / 32, (41 : ℚ) / 256, 4, (1 : ℚ) / 54989162⟩
def lmout_s16_302 : LagrangeMoutCert := ⟨(2400000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 57094710⟩
def lmout_s16_303 : LagrangeMoutCert := ⟨(2500000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 58550440⟩
def lmout_s16_304 : LagrangeMoutCert := ⟨(2600000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 60043281⟩
def lmout_s16_305 : LagrangeMoutCert := ⟨(2700000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 61574179⟩
def lmout_s16_306 : LagrangeMoutCert := ⟨(2800000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 63144103⟩
def lmout_s16_307 : LagrangeMoutCert := ⟨(2900000 : ℚ), (39 : ℚ) / 256, (5 : ℚ) / 32, 4, (1 : ℚ) / 64754047⟩
def lmout_s16_308 : LagrangeMoutCert := ⟨(3000000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 66750143⟩
def lmout_s16_309 : LagrangeMoutCert := ⟨(3100000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 68134183⟩
def lmout_s16_310 : LagrangeMoutCert := ⟨(3200000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 69546917⟩
def lmout_s16_311 : LagrangeMoutCert := ⟨(3300000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 70988938⟩
def lmout_s16_312 : LagrangeMoutCert := ⟨(3400000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 72460854⟩
def lmout_s16_313 : LagrangeMoutCert := ⟨(3500000 : ℚ), (19 : ℚ) / 128, (39 : ℚ) / 256, 4, (1 : ℚ) / 73963284⟩
def lmout_s16_314 : LagrangeMoutCert := ⟨(3600000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 2, (1 : ℚ) / 76251632⟩
def lmout_s16_315 : LagrangeMoutCert := ⟨(3700000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 77533047⟩
def lmout_s16_316 : LagrangeMoutCert := ⟨(3800000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 78833701⟩
def lmout_s16_317 : LagrangeMoutCert := ⟨(4000000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 81500822⟩
def lmout_s16_318 : LagrangeMoutCert := ⟨(4100000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 82868027⟩
def lmout_s16_319 : LagrangeMoutCert := ⟨(4200000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 84258163⟩
def lmout_s16_320 : LagrangeMoutCert := ⟨(4300000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 85671615⟩
def lmout_s16_321 : LagrangeMoutCert := ⟨(4400000 : ℚ), (37 : ℚ) / 256, (19 : ℚ) / 128, 4, (1 : ℚ) / 87108773⟩
def lmout_s16_322 : LagrangeMoutCert := ⟨(4500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 89454022⟩
def lmout_s16_323 : LagrangeMoutCert := ⟨(4600000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 90661456⟩
def lmout_s16_324 : LagrangeMoutCert := ⟨(4700000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 91885186⟩
def lmout_s16_325 : LagrangeMoutCert := ⟨(4800000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 93125432⟩
def lmout_s16_326 : LagrangeMoutCert := ⟨(4900000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 94382415⟩
def lmout_s16_327 : LagrangeMoutCert := ⟨(5000000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 95656363⟩
def lmout_s16_328 : LagrangeMoutCert := ⟨(5100000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 96947503⟩
def lmout_s16_329 : LagrangeMoutCert := ⟨(5200000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 98256067⟩
def lmout_s16_330 : LagrangeMoutCert := ⟨(5300000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 99582291⟩
def lmout_s16_331 : LagrangeMoutCert := ⟨(5400000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 100926412⟩
def lmout_s16_332 : LagrangeMoutCert := ⟨(5500000 : ℚ), (9 : ℚ) / 64, (37 : ℚ) / 256, 4, (1 : ℚ) / 102288673⟩
def lmout_s16_333 : LagrangeMoutCert := ⟨(5600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 104861605⟩
def lmout_s16_334 : LagrangeMoutCert := ⟨(5700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 105993781⟩
def lmout_s16_335 : LagrangeMoutCert := ⟨(5800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 107138179⟩
def lmout_s16_336 : LagrangeMoutCert := ⟨(5900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 108294932⟩
def lmout_s16_337 : LagrangeMoutCert := ⟨(6000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 109464172⟩
def lmout_s16_338 : LagrangeMoutCert := ⟨(6100000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 110646034⟩
def lmout_s16_339 : LagrangeMoutCert := ⟨(6200000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 111840655⟩
def lmout_s16_340 : LagrangeMoutCert := ⟨(6300000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 113048172⟩
def lmout_s16_341 : LagrangeMoutCert := ⟨(6400000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 114268724⟩
def lmout_s16_342 : LagrangeMoutCert := ⟨(6500000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 115502452⟩
def lmout_s16_343 : LagrangeMoutCert := ⟨(6600000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 116749497⟩
def lmout_s16_344 : LagrangeMoutCert := ⟨(6700000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 118010004⟩
def lmout_s16_345 : LagrangeMoutCert := ⟨(6800000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 119284117⟩
def lmout_s16_346 : LagrangeMoutCert := ⟨(6900000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 120571984⟩
def lmout_s16_347 : LagrangeMoutCert := ⟨(7000000 : ℚ), (35 : ℚ) / 256, (9 : ℚ) / 64, 4, (1 : ℚ) / 121873753⟩
def lmout_s16_348 : LagrangeMoutCert := ⟨(7200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 125636446⟩
def lmout_s16_349 : LagrangeMoutCert := ⟨(7300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 126714691⟩
def lmout_s16_350 : LagrangeMoutCert := ⟨(7400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 127802188⟩
def lmout_s16_351 : LagrangeMoutCert := ⟨(7500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 128899017⟩
def lmout_s16_352 : LagrangeMoutCert := ⟨(7700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 131120992⟩
def lmout_s16_353 : LagrangeMoutCert := ⟨(7800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 132246299⟩
def lmout_s16_354 : LagrangeMoutCert := ⟨(7900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 133381263⟩
def lmout_s16_355 : LagrangeMoutCert := ⟨(8000000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 134525966⟩
def lmout_s16_356 : LagrangeMoutCert := ⟨(8100000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 135680491⟩
def lmout_s16_357 : LagrangeMoutCert := ⟨(8200000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 136844922⟩
def lmout_s16_358 : LagrangeMoutCert := ⟨(8300000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 138019345⟩
def lmout_s16_359 : LagrangeMoutCert := ⟨(8400000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 139203846⟩
def lmout_s16_360 : LagrangeMoutCert := ⟨(8500000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 140398509⟩
def lmout_s16_361 : LagrangeMoutCert := ⟨(8600000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 141603424⟩
def lmout_s16_362 : LagrangeMoutCert := ⟨(8700000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 142818677⟩
def lmout_s16_363 : LagrangeMoutCert := ⟨(8800000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 144044357⟩
def lmout_s16_364 : LagrangeMoutCert := ⟨(8900000 : ℚ), (17 : ℚ) / 128, (35 : ℚ) / 256, 4, (1 : ℚ) / 145280554⟩
def lmout_s16_365 : LagrangeMoutCert := ⟨(9000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 148278764⟩
def lmout_s16_366 : LagrangeMoutCert := ⟨(9100000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 149283546⟩
def lmout_s16_367 : LagrangeMoutCert := ⟨(9200000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 150295135⟩
def lmout_s16_368 : LagrangeMoutCert := ⟨(9300000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 151313579⟩
def lmout_s16_369 : LagrangeMoutCert := ⟨(9400000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 152338923⟩
def lmout_s16_370 : LagrangeMoutCert := ⟨(9500000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 153371214⟩
def lmout_s16_371 : LagrangeMoutCert := ⟨(9600000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 154410499⟩
def lmout_s16_372 : LagrangeMoutCert := ⟨(9700000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 155456825⟩
def lmout_s16_373 : LagrangeMoutCert := ⟨(9800000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 156510241⟩
def lmout_s16_374 : LagrangeMoutCert := ⟨(10000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 158638532⟩
def lmout_s16_375 : LagrangeMoutCert := ⟨(11000000 : ℚ), (33 : ℚ) / 256, (17 : ℚ) / 128, 4, (1 : ℚ) / 169721977⟩
def lmout_s16_376 : LagrangeMoutCert := ⟨(12000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 182536926⟩
def lmout_s16_377 : LagrangeMoutCert := ⟨(13000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 192468593⟩
def lmout_s16_378 : LagrangeMoutCert := ⟨(14000000 : ℚ), (1 : ℚ) / 8, (33 : ℚ) / 256, 4, (1 : ℚ) / 202940534⟩
def lmout_s16_379 : LagrangeMoutCert := ⟨(15000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 216335753⟩
def lmout_s16_380 : LagrangeMoutCert := ⟨(16000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 225444028⟩
def lmout_s16_381 : LagrangeMoutCert := ⟨(17000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 234935722⟩
def lmout_s16_382 : LagrangeMoutCert := ⟨(18000000 : ℚ), (31 : ℚ) / 256, (1 : ℚ) / 8, 4, (1 : ℚ) / 244826964⟩
def lmout_s16_383 : LagrangeMoutCert := ⟨(19000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 259240898⟩
def lmout_s16_384 : LagrangeMoutCert := ⟨(20000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 267626807⟩
def lmout_s16_385 : LagrangeMoutCert := ⟨(21000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 276283944⟩
def lmout_s16_386 : LagrangeMoutCert := ⟨(22000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 285221075⟩
def lmout_s16_387 : LagrangeMoutCert := ⟨(23000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 294447248⟩
def lmout_s16_388 : LagrangeMoutCert := ⟨(24000000 : ℚ), (15 : ℚ) / 128, (31 : ℚ) / 256, 4, (1 : ℚ) / 303971801⟩
def lmout_s16_389 : LagrangeMoutCert := ⟨(25000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 318816080⟩
def lmout_s16_390 : LagrangeMoutCert := ⟨(26000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 326677314⟩
def lmout_s16_391 : LagrangeMoutCert := ⟨(27000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 334732359⟩
def lmout_s16_392 : LagrangeMoutCert := ⟨(28000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 342985991⟩
def lmout_s16_393 : LagrangeMoutCert := ⟨(29000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 351443101⟩
def lmout_s16_394 : LagrangeMoutCert := ⟨(30000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 360108702⟩
def lmout_s16_395 : LagrangeMoutCert := ⟨(31000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 368987927⟩
def lmout_s16_396 : LagrangeMoutCert := ⟨(32000000 : ℚ), (29 : ℚ) / 256, (15 : ℚ) / 128, 4, (1 : ℚ) / 378086039⟩
def lmout_s16_397 : LagrangeMoutCert := ⟨(33000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 393990279⟩
def lmout_s16_398 : LagrangeMoutCert := ⟨(34000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 401331322⟩
def lmout_s16_399 : LagrangeMoutCert := ⟨(35000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 408809128⟩
def lmout_s16_400 : LagrangeMoutCert := ⟨(36000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 416426245⟩
def lmout_s16_401 : LagrangeMoutCert := ⟨(37000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 424185264⟩
def lmout_s16_402 : LagrangeMoutCert := ⟨(38000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 432088828⟩
def lmout_s16_403 : LagrangeMoutCert := ⟨(39000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 440139626⟩
def lmout_s16_404 : LagrangeMoutCert := ⟨(40000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 448340400⟩
def lmout_s16_405 : LagrangeMoutCert := ⟨(41000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 456693940⟩
def lmout_s16_406 : LagrangeMoutCert := ⟨(42000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 465203089⟩
def lmout_s16_407 : LagrangeMoutCert := ⟨(43000000 : ℚ), (7 : ℚ) / 64, (29 : ℚ) / 256, 4, (1 : ℚ) / 473870742⟩
def lmout_s16_408 : LagrangeMoutCert := ⟨(44000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 491398524⟩
def lmout_s16_409 : LagrangeMoutCert := ⟨(45000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 498251511⟩
def lmout_s16_410 : LagrangeMoutCert := ⟨(46000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 505200056⟩
def lmout_s16_411 : LagrangeMoutCert := ⟨(47000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 512245491⟩
def lmout_s16_412 : LagrangeMoutCert := ⟨(48000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 519389166⟩
def lmout_s16_413 : LagrangeMoutCert := ⟨(49000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 526632449⟩
def lmout_s16_414 : LagrangeMoutCert := ⟨(50000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 533976729⟩
def lmout_s16_415 : LagrangeMoutCert := ⟨(51000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 541423412⟩
def lmout_s16_416 : LagrangeMoutCert := ⟨(52000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 548973924⟩
def lmout_s16_417 : LagrangeMoutCert := ⟨(53000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 556629714⟩
def lmout_s16_418 : LagrangeMoutCert := ⟨(54000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 564392245⟩
def lmout_s16_419 : LagrangeMoutCert := ⟨(55000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 572263007⟩
def lmout_s16_420 : LagrangeMoutCert := ⟨(56000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 580243505⟩
def lmout_s16_421 : LagrangeMoutCert := ⟨(57000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 588335268⟩
def lmout_s16_422 : LagrangeMoutCert := ⟨(58000000 : ℚ), (27 : ℚ) / 256, (7 : ℚ) / 64, 4, (1 : ℚ) / 596539847⟩
def lmout_s16_423 : LagrangeMoutCert := ⟨(59000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 617055546⟩
def lmout_s16_424 : LagrangeMoutCert := ⟨(60000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 623429474⟩
def lmout_s16_425 : LagrangeMoutCert := ⟨(61000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 629869234⟩
def lmout_s16_426 : LagrangeMoutCert := ⟨(62000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 636375504⟩
def lmout_s16_427 : LagrangeMoutCert := ⟨(63000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 642948972⟩
def lmout_s16_428 : LagrangeMoutCert := ⟨(65000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 656300282⟩
def lmout_s16_429 : LagrangeMoutCert := ⟨(66000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 663079533⟩
def lmout_s16_430 : LagrangeMoutCert := ⟨(67000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 669928798⟩
def lmout_s16_431 : LagrangeMoutCert := ⟨(68000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 676848800⟩
def lmout_s16_432 : LagrangeMoutCert := ⟨(69000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 683840269⟩
def lmout_s16_433 : LagrangeMoutCert := ⟨(70000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 690903942⟩
def lmout_s16_434 : LagrangeMoutCert := ⟨(71000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 698040565⟩
def lmout_s16_435 : LagrangeMoutCert := ⟨(72000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 705250890⟩
def lmout_s16_436 : LagrangeMoutCert := ⟨(73000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 712535677⟩
def lmout_s16_437 : LagrangeMoutCert := ⟨(74000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 719895695⟩
def lmout_s16_438 : LagrangeMoutCert := ⟨(75000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 727331720⟩
def lmout_s16_439 : LagrangeMoutCert := ⟨(76000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 734844535⟩
def lmout_s16_440 : LagrangeMoutCert := ⟨(78000000 : ℚ), (13 : ℚ) / 128, (27 : ℚ) / 256, 4, (1 : ℚ) / 750103715⟩
def lmout_s16_441 : LagrangeMoutCert := ⟨(80000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 782919682⟩
def lmout_s16_442 : LagrangeMoutCert := ⟨(81000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 788841845⟩
def lmout_s16_443 : LagrangeMoutCert := ⟨(82000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 794808799⟩
def lmout_s16_444 : LagrangeMoutCert := ⟨(83000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 800820883⟩
def lmout_s16_445 : LagrangeMoutCert := ⟨(84000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 806878437⟩
def lmout_s16_446 : LagrangeMoutCert := ⟨(85000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 812981805⟩
def lmout_s16_447 : LagrangeMoutCert := ⟨(86000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 819131334⟩
def lmout_s16_448 : LagrangeMoutCert := ⟨(90000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 844198069⟩
def lmout_s16_449 : LagrangeMoutCert := ⟨(91000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 850583686⟩
def lmout_s16_450 : LagrangeMoutCert := ⟨(92000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 857017595⟩
def lmout_s16_451 : LagrangeMoutCert := ⟨(94000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 870031757⟩
def lmout_s16_452 : LagrangeMoutCert := ⟨(95000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 876612748⟩
def lmout_s16_453 : LagrangeMoutCert := ⟨(96000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 883243507⟩
def lmout_s16_454 : LagrangeMoutCert := ⟨(97000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 889924413⟩
def lmout_s16_455 : LagrangeMoutCert := ⟨(98000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 896655843⟩
def lmout_s16_456 : LagrangeMoutCert := ⟨(100000000 : ℚ), (25 : ℚ) / 256, (13 : ℚ) / 128, 4, (1 : ℚ) / 910271806⟩
def lmout_s16_457 : LagrangeMoutCert := ⟨(110000000 : ℚ), (39 : ℚ) / 400, (61 : ℚ) / 625, 4, (1 : ℚ) / 1332242480⟩
def lmout_s16_458 : LagrangeMoutCert := ⟨(120000000 : ℚ), (241 : ℚ) / 2500, (193 : ℚ) / 2000, 4, (1 : ℚ) / 1430809315⟩
def lmout_s16_459 : LagrangeMoutCert := ⟨(130000000 : ℚ), (191 : ℚ) / 2000, (239 : ℚ) / 2500, 4, (1 : ℚ) / 1528075296⟩
def lmout_s16_460 : LagrangeMoutCert := ⟨(140000000 : ℚ), (473 : ℚ) / 5000, (947 : ℚ) / 10000, 4, (1 : ℚ) / 1624230837⟩
def lmout_s16_461 : LagrangeMoutCert := ⟨(150000000 : ℚ), (469 : ℚ) / 5000, (939 : ℚ) / 10000, 4, (1 : ℚ) / 1719335799⟩
def lmout_s16_462 : LagrangeMoutCert := ⟨(160000000 : ℚ), (931 : ℚ) / 10000, (233 : ℚ) / 2500, 4, (1 : ℚ) / 1813474754⟩
def lmout_s16_463 : LagrangeMoutCert := ⟨(170000000 : ℚ), (231 : ℚ) / 2500, (37 : ℚ) / 400, 4, (1 : ℚ) / 1906751400⟩
def lmout_s16_464 : LagrangeMoutCert := ⟨(180000000 : ℚ), (917 : ℚ) / 10000, (459 : ℚ) / 5000, 4, (1 : ℚ) / 1999240189⟩
def lmout_s16_465 : LagrangeMoutCert := ⟨(190000000 : ℚ), (911 : ℚ) / 10000, (57 : ℚ) / 625, 4, (1 : ℚ) / 2090940193⟩
def lmout_s16_466 : LagrangeMoutCert := ⟨(200000000 : ℚ), (181 : ℚ) / 2000, (453 : ℚ) / 5000, 4, (1 : ℚ) / 2181965285⟩
def lmout_s16_467 : LagrangeMoutCert := ⟨(210000000 : ℚ), (9 : ℚ) / 100, (901 : ℚ) / 10000, 4, (1 : ℚ) / 2272267245⟩
def lmout_s16_468 : LagrangeMoutCert := ⟨(220000000 : ℚ), (179 : ℚ) / 2000, (56 : ℚ) / 625, 4, (1 : ℚ) / 2361975425⟩
def lmout_s16_469 : LagrangeMoutCert := ⟨(230000000 : ℚ), (89 : ℚ) / 1000, (891 : ℚ) / 10000, 4, (1 : ℚ) / 2451107021⟩
def lmout_s16_470 : LagrangeMoutCert := ⟨(240000000 : ℚ), (177 : ℚ) / 2000, (443 : ℚ) / 5000, 4, (1 : ℚ) / 2539706467⟩
def lmout_s16_471 : LagrangeMoutCert := ⟨(250000000 : ℚ), (881 : ℚ) / 10000, (441 : ℚ) / 5000, 4, (1 : ℚ) / 2627718266⟩
def lmout_s16_472 : LagrangeMoutCert := ⟨(260000000 : ℚ), (877 : ℚ) / 10000, (439 : ℚ) / 5000, 4, (1 : ℚ) / 2715259234⟩
def lmout_s16_473 : LagrangeMoutCert := ⟨(270000000 : ℚ), (873 : ℚ) / 10000, (437 : ℚ) / 5000, 4, (1 : ℚ) / 2802328281⟩
def lmout_s16_474 : LagrangeMoutCert := ⟨(290000000 : ℚ), (173 : ℚ) / 2000, (433 : ℚ) / 5000, 4, (1 : ℚ) / 2975121962⟩
def lmout_s16_475 : LagrangeMoutCert := ⟨(300000000 : ℚ), (861 : ℚ) / 10000, (431 : ℚ) / 5000, 4, (1 : ℚ) / 3060917990⟩
def lmout_s16_476 : LagrangeMoutCert := ⟨(310000000 : ℚ), (429 : ℚ) / 5000, (859 : ℚ) / 10000, 4, (1 : ℚ) / 3146246961⟩
def lmout_s16_477 : LagrangeMoutCert := ⟨(320000000 : ℚ), (427 : ℚ) / 5000, (171 : ℚ) / 2000, 4, (1 : ℚ) / 3231292826⟩
def lmout_s16_478 : LagrangeMoutCert := ⟨(330000000 : ℚ), (851 : ℚ) / 10000, (213 : ℚ) / 2500, 4, (1 : ℚ) / 3315873340⟩
def lmout_s16_479 : LagrangeMoutCert := ⟨(340000000 : ℚ), (53 : ℚ) / 625, (849 : ℚ) / 10000, 4, (1 : ℚ) / 3400121166⟩
def lmout_s16_480 : LagrangeMoutCert := ⟨(350000000 : ℚ), (169 : ℚ) / 2000, (423 : ℚ) / 5000, 4, (1 : ℚ) / 3484039504⟩
def lmout_s16_481 : LagrangeMoutCert := ⟨(360000000 : ℚ), (421 : ℚ) / 5000, (843 : ℚ) / 10000, 4, (1 : ℚ) / 3567638286⟩
def lmout_s16_482 : LagrangeMoutCert := ⟨(380000000 : ℚ), (209 : ℚ) / 2500, (837 : ℚ) / 10000, 4, (1 : ℚ) / 3733949095⟩
def lmout_s16_483 : LagrangeMoutCert := ⟨(390000000 : ℚ), (417 : ℚ) / 5000, (167 : ℚ) / 2000, 4, (1 : ℚ) / 3816534587⟩
def lmout_s16_484 : LagrangeMoutCert := ⟨(400000000 : ℚ), (831 : ℚ) / 10000, (52 : ℚ) / 625, 4, (1 : ℚ) / 3898955446⟩
def lmout_s16_485 : LagrangeMoutCert := ⟨(410000000 : ℚ), (829 : ℚ) / 10000, (83 : ℚ) / 1000, 4, (1 : ℚ) / 3981025042⟩
def lmout_s16_486 : LagrangeMoutCert := ⟨(420000000 : ℚ), (413 : ℚ) / 5000, (827 : ℚ) / 10000, 4, (1 : ℚ) / 4062901796⟩
def lmout_s16_487 : LagrangeMoutCert := ⟨(430000000 : ℚ), (103 : ℚ) / 1250, (33 : ℚ) / 400, 4, (1 : ℚ) / 4144438921⟩
def lmout_s16_488 : LagrangeMoutCert := ⟨(440000000 : ℚ), (821 : ℚ) / 10000, (411 : ℚ) / 5000, 4, (1 : ℚ) / 4225856391⟩
def lmout_s16_489 : LagrangeMoutCert := ⟨(450000000 : ℚ), (819 : ℚ) / 10000, (41 : ℚ) / 500, 4, (1 : ℚ) / 4306873014⟩
def lmout_s16_490 : LagrangeMoutCert := ⟨(460000000 : ℚ), (817 : ℚ) / 10000, (409 : ℚ) / 5000, 4, (1 : ℚ) / 4387678773⟩
def lmout_s16_491 : LagrangeMoutCert := ⟨(470000000 : ℚ), (163 : ℚ) / 2000, (51 : ℚ) / 625, 4, (1 : ℚ) / 4468268749⟩
def lmout_s16_492 : LagrangeMoutCert := ⟨(480000000 : ℚ), (813 : ℚ) / 10000, (407 : ℚ) / 5000, 4, (1 : ℚ) / 4548640362⟩
def lmout_s16_493 : LagrangeMoutCert := ⟨(490000000 : ℚ), (811 : ℚ) / 10000, (203 : ℚ) / 2500, 4, (1 : ℚ) / 4628793314⟩
def lmout_s16_494 : LagrangeMoutCert := ⟨(500000000 : ℚ), (809 : ℚ) / 10000, (81 : ℚ) / 1000, 4, (1 : ℚ) / 4708729545⟩
def lmout_s16_495 : LagrangeMoutCert := ⟨(510000000 : ℚ), (807 : ℚ) / 10000, (101 : ℚ) / 1250, 4, (1 : ℚ) / 4788453182⟩
def lmout_s16_496 : LagrangeMoutCert := ⟨(520000000 : ℚ), (161 : ℚ) / 2000, (403 : ℚ) / 5000, 4, (1 : ℚ) / 4867970479⟩
def lmout_s16_497 : LagrangeMoutCert := ⟨(530000000 : ℚ), (803 : ℚ) / 10000, (201 : ℚ) / 2500, 4, (1 : ℚ) / 4947289763⟩
def lmout_s16_498 : LagrangeMoutCert := ⟨(540000000 : ℚ), (801 : ℚ) / 10000, (401 : ℚ) / 5000, 4, (1 : ℚ) / 5026421380⟩
def lmout_s16_499 : LagrangeMoutCert := ⟨(550000000 : ℚ), (799 : ℚ) / 10000, (2 : ℚ) / 25, 4, (1 : ℚ) / 5105377630⟩
def lmout_s16_500 : LagrangeMoutCert := ⟨(560000000 : ℚ), (797 : ℚ) / 10000, (399 : ℚ) / 5000, 4, (1 : ℚ) / 5184172716⟩
def lmout_s16_501 : LagrangeMoutCert := ⟨(570000000 : ℚ), (199 : ℚ) / 2500, (797 : ℚ) / 10000, 4, (1 : ℚ) / 5262649901⟩
def lmout_s16_502 : LagrangeMoutCert := ⟨(580000000 : ℚ), (397 : ℚ) / 5000, (159 : ℚ) / 2000, 4, (1 : ℚ) / 5341035518⟩
def lmout_s16_503 : LagrangeMoutCert := ⟨(590000000 : ℚ), (99 : ℚ) / 1250, (793 : ℚ) / 10000, 4, (1 : ℚ) / 5419293131⟩
def lmout_s16_504 : LagrangeMoutCert := ⟨(600000000 : ℚ), (79 : ℚ) / 1000, (791 : ℚ) / 10000, 4, (1 : ℚ) / 5497443719⟩
def lmout_s16_505 : LagrangeMoutCert := ⟨(610000000 : ℚ), (789 : ℚ) / 10000, (79 : ℚ) / 1000, 4, (1 : ℚ) / 5575151225⟩
def lmout_s16_506 : LagrangeMoutCert := ⟨(630000000 : ℚ), (393 : ℚ) / 5000, (787 : ℚ) / 10000, 4, (1 : ℚ) / 5730383766⟩
def lmout_s16_507 : LagrangeMoutCert := ⟨(640000000 : ℚ), (49 : ℚ) / 625, (157 : ℚ) / 2000, 4, (1 : ℚ) / 5807846913⟩
def lmout_s16_508 : LagrangeMoutCert := ⟨(650000000 : ℚ), (783 : ℚ) / 10000, (49 : ℚ) / 625, 4, (1 : ℚ) / 5884993908⟩
def lmout_s16_509 : LagrangeMoutCert := ⟨(660000000 : ℚ), (781 : ℚ) / 10000, (391 : ℚ) / 5000, 4, (1 : ℚ) / 5962160235⟩
def lmout_s16_510 : LagrangeMoutCert := ⟨(670000000 : ℚ), (39 : ℚ) / 500, (781 : ℚ) / 10000, 4, (1 : ℚ) / 6039000588⟩
def lmout_s16_511 : LagrangeMoutCert := ⟨(680000000 : ℚ), (389 : ℚ) / 5000, (779 : ℚ) / 10000, 4, (1 : ℚ) / 6115913074⟩
def lmout_s16_512 : LagrangeMoutCert := ⟨(690000000 : ℚ), (777 : ℚ) / 10000, (389 : ℚ) / 5000, 4, (1 : ℚ) / 6192437927⟩
def lmout_s16_513 : LagrangeMoutCert := ⟨(710000000 : ℚ), (387 : ℚ) / 5000, (31 : ℚ) / 400, 4, (1 : ℚ) / 6345354604⟩
def lmout_s16_514 : LagrangeMoutCert := ⟨(720000000 : ℚ), (773 : ℚ) / 10000, (387 : ℚ) / 5000, 4, (1 : ℚ) / 6421498727⟩
def lmout_s16_515 : LagrangeMoutCert := ⟨(730000000 : ℚ), (193 : ℚ) / 2500, (773 : ℚ) / 10000, 4, (1 : ℚ) / 6497573464⟩
def lmout_s16_516 : LagrangeMoutCert := ⟨(740000000 : ℚ), (77 : ℚ) / 1000, (771 : ℚ) / 10000, 4, (1 : ℚ) / 6573635679⟩
def lmout_s16_517 : LagrangeMoutCert := ⟨(750000000 : ℚ), (769 : ℚ) / 10000, (77 : ℚ) / 1000, 4, (1 : ℚ) / 6649382680⟩
def lmout_s16_518 : LagrangeMoutCert := ⟨(760000000 : ℚ), (48 : ℚ) / 625, (769 : ℚ) / 10000, 4, (1 : ℚ) / 6725048855⟩
def lmout_s16_519 : LagrangeMoutCert := ⟨(770000000 : ℚ), (383 : ℚ) / 5000, (767 : ℚ) / 10000, 4, (1 : ℚ) / 6800835522⟩
def lmout_s16_520 : LagrangeMoutCert := ⟨(790000000 : ℚ), (191 : ℚ) / 2500, (153 : ℚ) / 2000, 4, (1 : ℚ) / 6951447593⟩
def lmout_s16_521 : LagrangeMoutCert := ⟨(800000000 : ℚ), (763 : ℚ) / 10000, (191 : ℚ) / 2500, 4, (1 : ℚ) / 7026618576⟩
def lmout_s16_522 : LagrangeMoutCert := ⟨(810000000 : ℚ), (381 : ℚ) / 5000, (763 : ℚ) / 10000, 4, (1 : ℚ) / 7101694988⟩
def lmout_s16_523 : LagrangeMoutCert := ⟨(820000000 : ℚ), (761 : ℚ) / 10000, (381 : ℚ) / 5000, 4, (1 : ℚ) / 7176673880⟩
def lmout_s16_524 : LagrangeMoutCert := ⟨(830000000 : ℚ), (759 : ℚ) / 10000, (19 : ℚ) / 250, 4, (1 : ℚ) / 7251719019⟩
def lmout_s16_525 : LagrangeMoutCert := ⟨(850000000 : ℚ), (757 : ℚ) / 10000, (379 : ℚ) / 5000, 4, (1 : ℚ) / 7401006235⟩
def lmout_s16_526 : LagrangeMoutCert := ⟨(870000000 : ℚ), (151 : ℚ) / 2000, (189 : ℚ) / 2500, 4, (1 : ℚ) / 7549904065⟩
def lmout_s16_527 : LagrangeMoutCert := ⟨(890000000 : ℚ), (753 : ℚ) / 10000, (377 : ℚ) / 5000, 4, (1 : ℚ) / 7698405622⟩
def lmout_s16_528 : LagrangeMoutCert := ⟨(900000000 : ℚ), (47 : ℚ) / 625, (753 : ℚ) / 10000, 4, (1 : ℚ) / 7772507107⟩
def lmout_s16_529 : LagrangeMoutCert := ⟨(920000000 : ℚ), (3 : ℚ) / 40, (751 : ℚ) / 10000, 4, (1 : ℚ) / 7920412980⟩
def lmout_s16_530 : LagrangeMoutCert := ⟨(930000000 : ℚ), (749 : ℚ) / 10000, (3 : ℚ) / 40, 4, (1 : ℚ) / 7994218927⟩
def lmout_s16_531 : LagrangeMoutCert := ⟨(940000000 : ℚ), (187 : ℚ) / 2500, (749 : ℚ) / 10000, 4, (1 : ℚ) / 8067928446⟩
def lmout_s16_532 : LagrangeMoutCert := ⟨(960000000 : ℚ), (373 : ℚ) / 5000, (747 : ℚ) / 10000, 4, (1 : ℚ) / 8215064755⟩
def lmout_s16_533 : LagrangeMoutCert := ⟨(970000000 : ℚ), (149 : ℚ) / 2000, (373 : ℚ) / 5000, 4, (1 : ℚ) / 8288495582⟩
def lmout_s16_534 : LagrangeMoutCert := ⟨(1000000000 : ℚ), (371 : ℚ) / 5000, (743 : ℚ) / 10000, 4, (1 : ℚ) / 8508269200⟩
def lmout_s16_535 : LagrangeMoutCert := ⟨(1100000000 : ℚ), (733 : ℚ) / 10000, (367 : ℚ) / 5000, 4, (1 : ℚ) / 9235185203⟩
def lmout_s16_536 : LagrangeMoutCert := ⟨(1200000000 : ℚ), (363 : ℚ) / 5000, (727 : ℚ) / 10000, 4, (1 : ℚ) / 9953741477⟩
def lmout_s16_537 : LagrangeMoutCert := ⟨(1300000000 : ℚ), (359 : ℚ) / 5000, (719 : ℚ) / 10000, 4, (1 : ℚ) / 10665669907⟩
def lmout_s16_538 : LagrangeMoutCert := ⟨(1400000000 : ℚ), (89 : ℚ) / 1250, (713 : ℚ) / 10000, 4, (1 : ℚ) / 11370577653⟩
def lmout_s16_539 : LagrangeMoutCert := ⟨(1500000000 : ℚ), (353 : ℚ) / 5000, (707 : ℚ) / 10000, 4, (1 : ℚ) / 12069845046⟩
def lmout_s16_540 : LagrangeMoutCert := ⟨(1600000000 : ℚ), (7 : ℚ) / 100, (701 : ℚ) / 10000, 4, (1 : ℚ) / 12763849142⟩
def lmout_s16_541 : LagrangeMoutCert := ⟨(1700000000 : ℚ), (139 : ℚ) / 2000, (87 : ℚ) / 1250, 4, (1 : ℚ) / 13452571155⟩
def lmout_s16_542 : LagrangeMoutCert := ⟨(1800000000 : ℚ), (69 : ℚ) / 1000, (691 : ℚ) / 10000, 4, (1 : ℚ) / 14136807107⟩
def lmout_s16_543 : LagrangeMoutCert := ⟨(1900000000 : ℚ), (137 : ℚ) / 2000, (343 : ℚ) / 5000, 4, (1 : ℚ) / 14817026648⟩
def lmout_s16_544 : LagrangeMoutCert := ⟨(2000000000 : ℚ), (681 : ℚ) / 10000, (341 : ℚ) / 5000, 4, (1 : ℚ) / 15492500624⟩
def lmout_s16_545 : LagrangeMoutCert := ⟨(2100000000 : ℚ), (677 : ℚ) / 10000, (339 : ℚ) / 5000, 4, (1 : ℚ) / 16164426881⟩
def lmout_s16_546 : LagrangeMoutCert := ⟨(2200000000 : ℚ), (673 : ℚ) / 10000, (337 : ℚ) / 5000, 4, (1 : ℚ) / 16832901720⟩
def lmout_s16_547 : LagrangeMoutCert := ⟨(2300000000 : ℚ), (669 : ℚ) / 10000, (67 : ℚ) / 1000, 4, (1 : ℚ) / 17498267347⟩
def lmout_s16_548 : LagrangeMoutCert := ⟨(2400000000 : ℚ), (333 : ℚ) / 5000, (667 : ℚ) / 10000, 4, (1 : ℚ) / 18159585396⟩
def lmout_s16_549 : LagrangeMoutCert := ⟨(2500000000 : ℚ), (331 : ℚ) / 5000, (663 : ℚ) / 10000, 4, (1 : ℚ) / 18819074341⟩
def lmout_s16_550 : LagrangeMoutCert := ⟨(2600000000 : ℚ), (659 : ℚ) / 10000, (33 : ℚ) / 500, 4, (1 : ℚ) / 19474590025⟩
def lmout_s16_551 : LagrangeMoutCert := ⟨(2700000000 : ℚ), (41 : ℚ) / 625, (657 : ℚ) / 10000, 4, (1 : ℚ) / 20127585833⟩
def lmout_s16_552 : LagrangeMoutCert := ⟨(2800000000 : ℚ), (653 : ℚ) / 10000, (327 : ℚ) / 5000, 4, (1 : ℚ) / 20778119759⟩
def lmout_s16_553 : LagrangeMoutCert := ⟨(2900000000 : ℚ), (13 : ℚ) / 200, (651 : ℚ) / 10000, 4, (1 : ℚ) / 21426361276⟩
def lmout_s16_554 : LagrangeMoutCert := ⟨(3000000000 : ℚ), (81 : ℚ) / 1250, (649 : ℚ) / 10000, 4, (1 : ℚ) / 22071123303⟩
def lmout_s16_555 : LagrangeMoutCert := ⟨(3100000000 : ℚ), (129 : ℚ) / 2000, (323 : ℚ) / 5000, 4, (1 : ℚ) / 22714519016⟩
def lmout_s16_556 : LagrangeMoutCert := ⟨(3400000000 : ℚ), (319 : ℚ) / 5000, (639 : ℚ) / 10000, 4, (1 : ℚ) / 24630829945⟩
def lmout_s16_557 : LagrangeMoutCert := ⟨(3500000000 : ℚ), (127 : ℚ) / 2000, (159 : ℚ) / 2500, 4, (1 : ℚ) / 25266535140⟩
def lmout_s16_558 : LagrangeMoutCert := ⟨(3600000000 : ℚ), (633 : ℚ) / 10000, (317 : ℚ) / 5000, 4, (1 : ℚ) / 25898909398⟩
def lmout_s16_559 : LagrangeMoutCert := ⟨(3800000000 : ℚ), (629 : ℚ) / 10000, (63 : ℚ) / 1000, 4, (1 : ℚ) / 27158736316⟩
def lmout_s16_560 : LagrangeMoutCert := ⟨(3900000000 : ℚ), (627 : ℚ) / 10000, (157 : ℚ) / 2500, 4, (1 : ℚ) / 27786156620⟩
def lmout_s16_561 : LagrangeMoutCert := ⟨(4100000000 : ℚ), (623 : ℚ) / 10000, (39 : ℚ) / 625, 4, (1 : ℚ) / 29036212278⟩
def lmout_s16_562 : LagrangeMoutCert := ⟨(4300000000 : ℚ), (619 : ℚ) / 10000, (31 : ℚ) / 500, 4, (1 : ℚ) / 30280574864⟩
def lmout_s16_563 : LagrangeMoutCert := ⟨(4400000000 : ℚ), (309 : ℚ) / 5000, (619 : ℚ) / 10000, 4, (1 : ℚ) / 30898931133⟩
def lmout_s16_564 : LagrangeMoutCert := ⟨(4500000000 : ℚ), (77 : ℚ) / 1250, (617 : ℚ) / 10000, 4, (1 : ℚ) / 31517102526⟩
def lmout_s16_565 : LagrangeMoutCert := ⟨(4700000000 : ℚ), (613 : ℚ) / 10000, (307 : ℚ) / 5000, 4, (1 : ℚ) / 32748866563⟩
def lmout_s16_566 : LagrangeMoutCert := ⟨(4800000000 : ℚ), (611 : ℚ) / 10000, (153 : ℚ) / 2500, 4, (1 : ℚ) / 33363026225⟩
def lmout_s16_567 : LagrangeMoutCert := ⟨(5100000000 : ℚ), (303 : ℚ) / 5000, (607 : ℚ) / 10000, 4, (1 : ℚ) / 35198263456⟩
def lmout_s16_568 : LagrangeMoutCert := ⟨(5200000000 : ℚ), (121 : ℚ) / 2000, (303 : ℚ) / 5000, 4, (1 : ℚ) / 35805846794⟩
def lmout_s16_569 : LagrangeMoutCert := ⟨(5500000000 : ℚ), (601 : ℚ) / 10000, (301 : ℚ) / 5000, 4, (1 : ℚ) / 37625204900⟩
def lmout_s16_570 : LagrangeMoutCert := ⟨(5900000000 : ℚ), (149 : ℚ) / 2500, (597 : ℚ) / 10000, 4, (1 : ℚ) / 40035872165⟩
def lmout_s16_571 : LagrangeMoutCert := ⟨(6200000000 : ℚ), (37 : ℚ) / 625, (593 : ℚ) / 10000, 4, (1 : ℚ) / 41833208407⟩
def lmout_s16_572 : LagrangeMoutCert := ⟨(6900000000 : ℚ), (73 : ℚ) / 1250, (117 : ℚ) / 2000, 4, (1 : ℚ) / 45994414344⟩
def lmout_s16_573 : LagrangeMoutCert := ⟨(7000000000 : ℚ), (583 : ℚ) / 10000, (73 : ℚ) / 1250, 4, (1 : ℚ) / 46585182614⟩
def lmout_s16_574 : LagrangeMoutCert := ⟨(7100000000 : ℚ), (291 : ℚ) / 5000, (583 : ℚ) / 10000, 4, (1 : ℚ) / 47175177529⟩
def lmout_s16_575 : LagrangeMoutCert := ⟨(7400000000 : ℚ), (579 : ℚ) / 10000, (29 : ℚ) / 500, 4, (1 : ℚ) / 48940603959⟩
def lmout_s16_576 : LagrangeMoutCert := ⟨(7500000000 : ℚ), (289 : ℚ) / 5000, (579 : ℚ) / 10000, 4, (1 : ℚ) / 49527614439⟩
def lmout_s16_577 : LagrangeMoutCert := ⟨(7800000000 : ℚ), (23 : ℚ) / 400, (36 : ℚ) / 625, 4, (1 : ℚ) / 51284627169⟩
def lmout_s16_578 : LagrangeMoutCert := ⟨(8400000000 : ℚ), (57 : ℚ) / 1000, (571 : ℚ) / 10000, 4, (1 : ℚ) / 54776480624⟩
def lmout_s16_579 : LagrangeMoutCert := ⟨(8500000000 : ℚ), (569 : ℚ) / 10000, (57 : ℚ) / 1000, 4, (1 : ℚ) / 55356915005⟩
def lmout_s16_580 : LagrangeMoutCert := ⟨(8600000000 : ℚ), (71 : ℚ) / 1250, (569 : ℚ) / 10000, 4, (1 : ℚ) / 55937045635⟩
def lmout_s16_581 : LagrangeMoutCert := ⟨(8900000000 : ℚ), (283 : ℚ) / 5000, (567 : ℚ) / 10000, 4, (1 : ℚ) / 57668665200⟩
def lmout_s16_582 : LagrangeMoutCert := ⟨(9000000000 : ℚ), (113 : ℚ) / 2000, (283 : ℚ) / 5000, 4, (1 : ℚ) / 58246068683⟩
def lmout_s16_583 : LagrangeMoutCert := ⟨(9100000000 : ℚ), (141 : ℚ) / 2500, (113 : ℚ) / 2000, 4, (1 : ℚ) / 58823439268⟩
def lmout_s16_584 : LagrangeMoutCert := ⟨(9500000000 : ℚ), (561 : ℚ) / 10000, (281 : ℚ) / 5000, 4, (1 : ℚ) / 61121452387⟩
def lmout_s16_585 : LagrangeMoutCert := ⟨(9600000000 : ℚ), (561 : ℚ) / 10000, (281 : ℚ) / 5000, 4, (1 : ℚ) / 61691846516⟩
def lmout_s16_586 : LagrangeMoutCert := ⟨(9700000000 : ℚ), (7 : ℚ) / 125, (561 : ℚ) / 10000, 4, (1 : ℚ) / 62264637464⟩
def lmout_s16_587 : LagrangeMoutCert := ⟨(10000000000 : ℚ), (279 : ℚ) / 5000, (559 : ℚ) / 10000, 4, (1 : ℚ) / 63978477547⟩
def lmout_s16_588 : LagrangeMoutCert := ⟨(12000000000 : ℚ), (109 : ℚ) / 2000, (273 : ℚ) / 5000, 4, (1 : ℚ) / 75292320579⟩
def lmout_s16_589 : LagrangeMoutCert := ⟨(13000000000 : ℚ), (27 : ℚ) / 500, (541 : ℚ) / 10000, 4, (1 : ℚ) / 80877987071⟩
def lmout_s16_590 : LagrangeMoutCert := ⟨(14000000000 : ℚ), (107 : ℚ) / 2000, (67 : ℚ) / 1250, 4, (1 : ℚ) / 86427148823⟩
def lmout_s16_591 : LagrangeMoutCert := ⟨(15000000000 : ℚ), (53 : ℚ) / 1000, (531 : ℚ) / 10000, 4, (1 : ℚ) / 91944369232⟩
def lmout_s16_592 : LagrangeMoutCert := ⟨(16000000000 : ℚ), (263 : ℚ) / 5000, (527 : ℚ) / 10000, 4, (1 : ℚ) / 97421686555⟩
def lmout_s16_593 : LagrangeMoutCert := ⟨(17000000000 : ℚ), (261 : ℚ) / 5000, (523 : ℚ) / 10000, 4, (1 : ℚ) / 102871726014⟩
def lmout_s16_594 : LagrangeMoutCert := ⟨(19000000000 : ℚ), (103 : ℚ) / 2000, (129 : ℚ) / 2500, 4, (1 : ℚ) / 113685318299⟩
def lmout_s16_595 : LagrangeMoutCert := ⟨(20000000000 : ℚ), (32 : ℚ) / 625, (513 : ℚ) / 10000, 4, (1 : ℚ) / 119053008584⟩
def lmout_s16_596 : LagrangeMoutCert := ⟨(21000000000 : ℚ), (509 : ℚ) / 10000, (51 : ℚ) / 1000, 4, (1 : ℚ) / 124398803739⟩
def lmout_s16_597 : LagrangeMoutCert := ⟨(22000000000 : ℚ), (253 : ℚ) / 5000, (507 : ℚ) / 10000, 4, (1 : ℚ) / 129722807351⟩
def lmout_s16_598 : LagrangeMoutCert := ⟨(23000000000 : ℚ), (503 : ℚ) / 10000, (63 : ℚ) / 1250, 4, (1 : ℚ) / 135027128415⟩
def lmout_s16_599 : LagrangeMoutCert := ⟨(24000000000 : ℚ), (1 : ℚ) / 20, (501 : ℚ) / 10000, 4, (1 : ℚ) / 140315769464⟩
def lmout_s16_600 : LagrangeMoutCert := ⟨(25000000000 : ℚ), (249 : ℚ) / 5000, (499 : ℚ) / 10000, 4, (1 : ℚ) / 145573594864⟩
def lmout_s16_601 : LagrangeMoutCert := ⟨(26000000000 : ℚ), (99 : ℚ) / 2000, (31 : ℚ) / 625, 4, (1 : ℚ) / 150828505544⟩
def lmout_s16_602 : LagrangeMoutCert := ⟨(27000000000 : ℚ), (493 : ℚ) / 10000, (247 : ℚ) / 5000, 4, (1 : ℚ) / 156051970088⟩
def lmout_s16_603 : LagrangeMoutCert := ⟨(28000000000 : ℚ), (491 : ℚ) / 10000, (123 : ℚ) / 2500, 4, (1 : ℚ) / 161262855654⟩
def lmout_s16_604 : LagrangeMoutCert := ⟨(33000000000 : ℚ), (481 : ℚ) / 10000, (241 : ℚ) / 5000, 4, (1 : ℚ) / 187106728893⟩
def lmout_s16_605 : LagrangeMoutCert := ⟨(35000000000 : ℚ), (477 : ℚ) / 10000, (239 : ℚ) / 5000, 4, (1 : ℚ) / 197362418138⟩
def lmout_s16_606 : LagrangeMoutCert := ⟨(37000000000 : ℚ), (237 : ℚ) / 5000, (19 : ℚ) / 400, 4, (1 : ℚ) / 207550074673⟩
def lmout_s16_607 : LagrangeMoutCert := ⟨(38000000000 : ℚ), (473 : ℚ) / 10000, (237 : ℚ) / 5000, 4, (1 : ℚ) / 212626154847⟩
def lmout_s16_608 : LagrangeMoutCert := ⟨(43000000000 : ℚ), (93 : ℚ) / 2000, (233 : ℚ) / 5000, 4, (1 : ℚ) / 237887630320⟩
def lmout_s16_609 : LagrangeMoutCert := ⟨(47000000000 : ℚ), (23 : ℚ) / 500, (461 : ℚ) / 10000, 4, (1 : ℚ) / 257911728673⟩
def lmout_s16_610 : LagrangeMoutCert := ⟨(48000000000 : ℚ), (459 : ℚ) / 10000, (23 : ℚ) / 500, 4, (1 : ℚ) / 262890714346⟩
def lmout_s16_611 : LagrangeMoutCert := ⟨(49000000000 : ℚ), (229 : ℚ) / 5000, (459 : ℚ) / 10000, 4, (1 : ℚ) / 267864541498⟩
def lmout_s16_612 : LagrangeMoutCert := ⟨(52000000000 : ℚ), (227 : ℚ) / 5000, (91 : ℚ) / 2000, 4, (1 : ℚ) / 282772535327⟩
def lmout_s16_613 : LagrangeMoutCert := ⟨(55000000000 : ℚ), (451 : ℚ) / 10000, (113 : ℚ) / 2500, 4, (1 : ℚ) / 297581068044⟩
def lmout_s16_614 : LagrangeMoutCert := ⟨(57000000000 : ℚ), (449 : ℚ) / 10000, (9 : ℚ) / 200, 4, (1 : ℚ) / 307424229254⟩
def lmout_s16_615 : LagrangeMoutCert := ⟨(67000000000 : ℚ), (11 : ℚ) / 250, (441 : ℚ) / 10000, 4, (1 : ℚ) / 356262593677⟩
def lmout_s16_616 : LagrangeMoutCert := ⟨(70000000000 : ℚ), (219 : ℚ) / 5000, (439 : ℚ) / 10000, 4, (1 : ℚ) / 370778413687⟩
def lmout_s16_617 : LagrangeMoutCert := ⟨(88000000000 : ℚ), (213 : ℚ) / 5000, (427 : ℚ) / 10000, 4, (1 : ℚ) / 457073528346⟩
def lmout_s16_618 : LagrangeMoutCert := ⟨(95000000000 : ℚ), (211 : ℚ) / 5000, (423 : ℚ) / 10000, 4, (1 : ℚ) / 490264589238⟩
def lmout_s16_619 : LagrangeMoutCert := ⟨(120000000000 : ℚ), (41 : ℚ) / 1000, (411 : ℚ) / 10000, 4, (1 : ℚ) / 607437334784⟩
def lmout_s16_620 : LagrangeMoutCert := ⟨(150000000000 : ℚ), (199 : ℚ) / 5000, (399 : ℚ) / 10000, 4, (1 : ℚ) / 745828342334⟩
def lmout_s16_621 : LagrangeMoutCert := ⟨(160000000000 : ℚ), (79 : ℚ) / 2000, (99 : ℚ) / 2500, 4, (1 : ℚ) / 791459386100⟩
def lmout_s16_622 : LagrangeMoutCert := ⟨(180000000000 : ℚ), (389 : ℚ) / 10000, (39 : ℚ) / 1000, 4, (1 : ℚ) / 882253497115⟩
def lmout_s16_623 : LagrangeMoutCert := ⟨(190000000000 : ℚ), (387 : ℚ) / 10000, (97 : ℚ) / 2500, 4, (1 : ℚ) / 927269351166⟩
def lmout_s16_624 : LagrangeMoutCert := ⟨(220000000000 : ℚ), (19 : ℚ) / 500, (381 : ℚ) / 10000, 4, (1 : ℚ) / 1061653042389⟩
def lmout_s16_625 : LagrangeMoutCert := ⟨(240000000000 : ℚ), (47 : ℚ) / 1250, (377 : ℚ) / 10000, 4, (1 : ℚ) / 1150545770479⟩
def lmout_s16_626 : LagrangeMoutCert := ⟨(330000000000 : ℚ), (361 : ℚ) / 10000, (181 : ℚ) / 5000, 4, (1 : ℚ) / 1545144143953⟩
def lmout_s16_627 : LagrangeMoutCert := ⟨(430000000000 : ℚ), (349 : ℚ) / 10000, (7 : ℚ) / 200, 4, (1 : ℚ) / 1975639211574⟩
def lmout_s16_628 : LagrangeMoutCert := ⟨(470000000000 : ℚ), (69 : ℚ) / 2000, (173 : ℚ) / 5000, 4, (1 : ℚ) / 2146073651961⟩
def lmout_s16_629 : LagrangeMoutCert := ⟨(2100000000000 : ℚ), (287 : ℚ) / 10000, (18 : ℚ) / 625, 4, (1 : ℚ) / 8703568053693⟩

def hw_r2_s16_0_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (153441 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 64697 20000 100411 50000 25617 25000 calc_s16_0)⟩, ⟨6, (39146 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 64697 20000 100411 50000 25617 25000 calc_s16_0)⟩, ⟨7, (81923 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 47919 20000 50481 25000 53597 50000 calc_s16_1)⟩, ⟨8, (4349 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 47919 20000 50481 25000 53597 50000 calc_s16_1)⟩, ⟨9, (5814 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 1041 500 202289 100000 21799 20000 calc_s16_2)⟩, ⟨10, (1253 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 1041 500 202289 100000 21799 20000 calc_s16_2)⟩, ⟨11, (6757 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 6331 3125 110383 100000 calc_s16_3)⟩, ⟨12, (3681 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 6331 3125 110383 100000 calc_s16_3)⟩, ⟨13, (401 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 5 4 4549 2500 6331 3125 110383 100000 calc_s16_3)⟩]
theorem hw_r2_s16_0_l0_i0_ok : hw_r2_s16_0_l0_i0.all (QuarticHWEntryIgnition.check 17 (19 / 5) (93 / 20) none) = true := by native_decide
def rpp_r2_s16_0_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 17, (971 / 100000), ⟨[]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e0_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e0 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 17, (1999 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e1_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e1 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 17, (3091 / 100000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e2_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e2 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (223 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e3_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e3 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e4_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e4 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e5_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e5 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e6_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e6 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e7_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e7 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e8_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e8 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e9_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e9 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e10_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e10 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 4, 17, (17 / 400), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e11_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e11 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 5, 17, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e12_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e12 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 6, 17, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e13_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e13 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e14_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e14 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e15_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e15 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e16_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e16 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e17_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e17 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e18_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e18 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 7, 17, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e19_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e19 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 8, 17, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (1 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e20_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e20 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 9, 17, (1069 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 65536, (0 : ℚ)⟩, ⟨(1 : ℚ) / 65536, (1 : ℚ) / 32768, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (3 : ℚ) / 100⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (9 : ℚ) / 250⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (21 : ℚ) / 500⟩, ⟨(19 : ℚ) / 131072, (41 : ℚ) / 262144, (23 : ℚ) / 500⟩, ⟨(41 : ℚ) / 262144, (11 : ℚ) / 65536, (6 : ℚ) / 125⟩, ⟨(11 : ℚ) / 65536, (25 : ℚ) / 131072, (101 : ℚ) / 2000⟩, ⟨(25 : ℚ) / 131072, (7 : ℚ) / 32768, (27 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (7 : ℚ) / 125⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (3 : ℚ) / 50⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (17 : ℚ) / 250⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (7 : ℚ) / 100⟩, ⟨(1 : ℚ) / 2048, (11 : ℚ) / 16384, (43 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (1 : ℚ) / 10⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (11 : ℚ) / 100⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (13 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (1 : ℚ) / 128, (17 : ℚ) / 100⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (13 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (83 : ℚ) / 20, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e21_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e21 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e22_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e22 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e23_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e23 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 10, 17, (1253 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 32768, (0 : ℚ)⟩, ⟨(1 : ℚ) / 32768, (1 : ℚ) / 16384, (1 : ℚ) / 100⟩, ⟨(1 : ℚ) / 16384, (3 : ℚ) / 32768, (1 : ℚ) / 50⟩, ⟨(3 : ℚ) / 32768, (1 : ℚ) / 8192, (3 : ℚ) / 100⟩, ⟨(1 : ℚ) / 8192, (19 : ℚ) / 131072, (9 : ℚ) / 250⟩, ⟨(19 : ℚ) / 131072, (11 : ℚ) / 65536, (79 : ℚ) / 2000⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (17 : ℚ) / 400⟩, ⟨(7 : ℚ) / 32768, (17 : ℚ) / 65536, (23 : ℚ) / 500⟩, ⟨(17 : ℚ) / 65536, (5 : ℚ) / 16384, (1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (57 : ℚ) / 1000⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (8 : ℚ) / 125⟩, ⟨(1 : ℚ) / 2048, (19 : ℚ) / 32768, (7 : ℚ) / 100⟩, ⟨(19 : ℚ) / 32768, (11 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(11 : ℚ) / 16384, (7 : ℚ) / 8192, (17 : ℚ) / 200⟩, ⟨(7 : ℚ) / 8192, (5 : ℚ) / 4096, (47 : ℚ) / 500⟩, ⟨(5 : ℚ) / 4096, (1 : ℚ) / 512, (11 : ℚ) / 100⟩, ⟨(1 : ℚ) / 512, (5 : ℚ) / 1024, (18 : ℚ) / 125⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (1 : ℚ) / 4⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (11 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (1 : ℚ)⟩, ⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e24_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e24 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (739 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(0 : ℚ), (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e25_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e25 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 11, 17, (1463 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(0 : ℚ), (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(0 : ℚ), (4 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (79 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (27 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (35 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(35 : ℚ) / 65536, (19 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(19 : ℚ) / 32768, (41 : ℚ) / 65536, (131 : ℚ) / 2000⟩, ⟨(41 : ℚ) / 65536, (85 : ℚ) / 131072, (17 : ℚ) / 250⟩, ⟨(85 : ℚ) / 131072, (11 : ℚ) / 16384, (69 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (43 : ℚ) / 500⟩, ⟨(5 : ℚ) / 4096, (13 : ℚ) / 8192, (47 : ℚ) / 500⟩, ⟨(13 : ℚ) / 8192, (1 : ℚ) / 512, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (7 : ℚ) / 2048, (3 : ℚ) / 25⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (23 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e26_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e26 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e27_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e27 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (63 / 500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(3 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e28_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e28 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (1773 / 50000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e29_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e29 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (223 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e30_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e30 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e31_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e31 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e32_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e32 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e33_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e33 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e34_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e34 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e35_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e35 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (34 / 625), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e36_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e36 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e37_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e37 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (387 / 5000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e38_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e38 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e39_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e39 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (269 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e40_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e40 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (229 / 2500), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(13 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(4 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(4 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e41_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e41 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (651 / 10000), ⟨[([⟨(33 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(33 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(14 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(14 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 10, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(23 : ℚ) / 10, (83 : ℚ) / 20, (0 : ℚ)⟩]), ([⟨(9 : ℚ) / 5, (93 : ℚ) / 20, (0 : ℚ)⟩], [⟨(9 : ℚ) / 5, (83 : ℚ) / 20, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e42_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e42 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (83 / 3125), ⟨[]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e43_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e43 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (1773 / 50000), ⟨[]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e44_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e44 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (223 / 5000), ⟨[]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e45_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e45 = true := by native_decide
def rpp_r2_s16_0_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (34 / 625), ⟨[]⟩⟩
private theorem rpp_r2_s16_0_l0_i0_e46_ok : QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none rpp_r2_s16_0_l0_i0_e46 = true := by native_decide
def rpp_r2_s16_0_l0_i0 : List QuarticRppEntryIgnition := [rpp_r2_s16_0_l0_i0_e0, rpp_r2_s16_0_l0_i0_e1, rpp_r2_s16_0_l0_i0_e2, rpp_r2_s16_0_l0_i0_e3, rpp_r2_s16_0_l0_i0_e4, rpp_r2_s16_0_l0_i0_e5, rpp_r2_s16_0_l0_i0_e6, rpp_r2_s16_0_l0_i0_e7, rpp_r2_s16_0_l0_i0_e8, rpp_r2_s16_0_l0_i0_e9, rpp_r2_s16_0_l0_i0_e10, rpp_r2_s16_0_l0_i0_e11, rpp_r2_s16_0_l0_i0_e12, rpp_r2_s16_0_l0_i0_e13, rpp_r2_s16_0_l0_i0_e14, rpp_r2_s16_0_l0_i0_e15, rpp_r2_s16_0_l0_i0_e16, rpp_r2_s16_0_l0_i0_e17, rpp_r2_s16_0_l0_i0_e18, rpp_r2_s16_0_l0_i0_e19, rpp_r2_s16_0_l0_i0_e20, rpp_r2_s16_0_l0_i0_e21, rpp_r2_s16_0_l0_i0_e22, rpp_r2_s16_0_l0_i0_e23, rpp_r2_s16_0_l0_i0_e24, rpp_r2_s16_0_l0_i0_e25, rpp_r2_s16_0_l0_i0_e26, rpp_r2_s16_0_l0_i0_e27, rpp_r2_s16_0_l0_i0_e28, rpp_r2_s16_0_l0_i0_e29, rpp_r2_s16_0_l0_i0_e30, rpp_r2_s16_0_l0_i0_e31, rpp_r2_s16_0_l0_i0_e32, rpp_r2_s16_0_l0_i0_e33, rpp_r2_s16_0_l0_i0_e34, rpp_r2_s16_0_l0_i0_e35, rpp_r2_s16_0_l0_i0_e36, rpp_r2_s16_0_l0_i0_e37, rpp_r2_s16_0_l0_i0_e38, rpp_r2_s16_0_l0_i0_e39, rpp_r2_s16_0_l0_i0_e40, rpp_r2_s16_0_l0_i0_e41, rpp_r2_s16_0_l0_i0_e42, rpp_r2_s16_0_l0_i0_e43, rpp_r2_s16_0_l0_i0_e44, rpp_r2_s16_0_l0_i0_e45, rpp_r2_s16_0_l0_i0_e46]
theorem rpp_r2_s16_0_l0_i0_ok : rpp_r2_s16_0_l0_i0.all (QuarticRppEntryIgnition.check 17 (19 / 5) (93 / 20) none) = true := by
  simp only [rpp_r2_s16_0_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s16_0_l0_i0_e0_ok, rpp_r2_s16_0_l0_i0_e1_ok, rpp_r2_s16_0_l0_i0_e2_ok, rpp_r2_s16_0_l0_i0_e3_ok, rpp_r2_s16_0_l0_i0_e4_ok, rpp_r2_s16_0_l0_i0_e5_ok, rpp_r2_s16_0_l0_i0_e6_ok, rpp_r2_s16_0_l0_i0_e7_ok, rpp_r2_s16_0_l0_i0_e8_ok, rpp_r2_s16_0_l0_i0_e9_ok, rpp_r2_s16_0_l0_i0_e10_ok, rpp_r2_s16_0_l0_i0_e11_ok, rpp_r2_s16_0_l0_i0_e12_ok, rpp_r2_s16_0_l0_i0_e13_ok, rpp_r2_s16_0_l0_i0_e14_ok, rpp_r2_s16_0_l0_i0_e15_ok, rpp_r2_s16_0_l0_i0_e16_ok, rpp_r2_s16_0_l0_i0_e17_ok, rpp_r2_s16_0_l0_i0_e18_ok, rpp_r2_s16_0_l0_i0_e19_ok, rpp_r2_s16_0_l0_i0_e20_ok, rpp_r2_s16_0_l0_i0_e21_ok, rpp_r2_s16_0_l0_i0_e22_ok, rpp_r2_s16_0_l0_i0_e23_ok, rpp_r2_s16_0_l0_i0_e24_ok, rpp_r2_s16_0_l0_i0_e25_ok, rpp_r2_s16_0_l0_i0_e26_ok, rpp_r2_s16_0_l0_i0_e27_ok, rpp_r2_s16_0_l0_i0_e28_ok, rpp_r2_s16_0_l0_i0_e29_ok, rpp_r2_s16_0_l0_i0_e30_ok, rpp_r2_s16_0_l0_i0_e31_ok, rpp_r2_s16_0_l0_i0_e32_ok, rpp_r2_s16_0_l0_i0_e33_ok, rpp_r2_s16_0_l0_i0_e34_ok, rpp_r2_s16_0_l0_i0_e35_ok, rpp_r2_s16_0_l0_i0_e36_ok, rpp_r2_s16_0_l0_i0_e37_ok, rpp_r2_s16_0_l0_i0_e38_ok, rpp_r2_s16_0_l0_i0_e39_ok, rpp_r2_s16_0_l0_i0_e40_ok, rpp_r2_s16_0_l0_i0_e41_ok, rpp_r2_s16_0_l0_i0_e42_ok, rpp_r2_s16_0_l0_i0_e43_ok, rpp_r2_s16_0_l0_i0_e44_ok, rpp_r2_s16_0_l0_i0_e45_ok, rpp_r2_s16_0_l0_i0_e46_ok]
def hw_r2_s16_1_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (373027 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨6, (186839 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨7, (23449 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 75953 20000 100411 50000 25617 25000 calc_s16_0)⟩, ⟨8, (47859 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 75953 20000 100411 50000 25617 25000 calc_s16_0)⟩, ⟨9, (12543 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 50481 25000 53597 50000 calc_s16_1)⟩, ⟨10, (13317 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 52069 20000 50481 25000 53597 50000 calc_s16_1)⟩, ⟨11, (1415 / 4), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 202289 100000 21799 20000 calc_s16_2)⟩, ⟨12, (953 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 202289 100000 21799 20000 calc_s16_2)⟩, ⟨13, (1027 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 6 5 43639 20000 202289 100000 21799 20000 calc_s16_2)⟩]
theorem hw_r2_s16_1_l0_i0_ok : hw_r2_s16_1_l0_i0.all (QuarticHWEntryIgnition.check 17 (93 / 20) (57 / 10) none) = true := by native_decide
def rpp_r2_s16_1_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 17, (6 / 625), ⟨[]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e0_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e0 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 17, (99 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e1_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e1 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 17, (307 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e2_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e2 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (113 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e3_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e3 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (551 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e4_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e4 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e5_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e5 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e6_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e6 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e7_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e7 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e8_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e8 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e9_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e9 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e10_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e10 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 4, 17, (211 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e11_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e11 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 5, 17, (273 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e12_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e12 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 6, 17, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (1 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e13_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e13 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e14_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e14 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e15_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e15 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e16_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e16 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e17_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e17 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e18_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e18 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 7, 17, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (1 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e19_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e19 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 8, 17, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (1 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e20_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e20 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 9, 17, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e21_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e21 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e22_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e22 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e23_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e23 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 10, 17, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (1 : ℚ)⟩], [⟨(3 : ℚ) / 20, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e24_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e24 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (147 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e25_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e25 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 11, 17, (1463 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(13 : ℚ) / 20, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (4 : ℚ), (0 : ℚ)⟩], [⟨(3 : ℚ) / 20, (4 : ℚ), (0 : ℚ)⟩]), ([⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩], [⟨(0 : ℚ), (1 : ℚ) / 16384, (0 : ℚ)⟩, ⟨(1 : ℚ) / 16384, (1 : ℚ) / 8192, (1 : ℚ) / 50⟩, ⟨(1 : ℚ) / 8192, (11 : ℚ) / 65536, (3 : ℚ) / 100⟩, ⟨(11 : ℚ) / 65536, (7 : ℚ) / 32768, (17 : ℚ) / 500⟩, ⟨(7 : ℚ) / 32768, (5 : ℚ) / 16384, (79 : ℚ) / 2000⟩, ⟨(5 : ℚ) / 16384, (13 : ℚ) / 32768, (23 : ℚ) / 500⟩, ⟨(13 : ℚ) / 32768, (1 : ℚ) / 2048, (27 : ℚ) / 500⟩, ⟨(1 : ℚ) / 2048, (35 : ℚ) / 65536, (3 : ℚ) / 50⟩, ⟨(35 : ℚ) / 65536, (19 : ℚ) / 32768, (31 : ℚ) / 500⟩, ⟨(19 : ℚ) / 32768, (41 : ℚ) / 65536, (13 : ℚ) / 200⟩, ⟨(41 : ℚ) / 65536, (85 : ℚ) / 131072, (27 : ℚ) / 400⟩, ⟨(85 : ℚ) / 131072, (11 : ℚ) / 16384, (69 : ℚ) / 1000⟩, ⟨(11 : ℚ) / 16384, (47 : ℚ) / 65536, (7 : ℚ) / 100⟩, ⟨(47 : ℚ) / 65536, (25 : ℚ) / 32768, (9 : ℚ) / 125⟩, ⟨(25 : ℚ) / 32768, (7 : ℚ) / 8192, (37 : ℚ) / 500⟩, ⟨(7 : ℚ) / 8192, (17 : ℚ) / 16384, (39 : ℚ) / 500⟩, ⟨(17 : ℚ) / 16384, (5 : ℚ) / 4096, (43 : ℚ) / 500⟩, ⟨(5 : ℚ) / 4096, (13 : ℚ) / 8192, (47 : ℚ) / 500⟩, ⟨(13 : ℚ) / 8192, (1 : ℚ) / 512, (1 : ℚ) / 10⟩, ⟨(1 : ℚ) / 512, (11 : ℚ) / 4096, (59 : ℚ) / 500⟩, ⟨(11 : ℚ) / 4096, (7 : ℚ) / 2048, (7 : ℚ) / 50⟩, ⟨(7 : ℚ) / 2048, (5 : ℚ) / 1024, (3 : ℚ) / 20⟩, ⟨(5 : ℚ) / 1024, (1 : ℚ) / 128, (9 : ℚ) / 50⟩, ⟨(1 : ℚ) / 128, (1 : ℚ) / 32, (23 : ℚ) / 100⟩, ⟨(1 : ℚ) / 32, (1 : ℚ) / 8, (9 : ℚ) / 20⟩, ⟨(1 : ℚ) / 8, (1 : ℚ) / 2, (19 : ℚ) / 20⟩, ⟨(1 : ℚ) / 2, (7 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e26_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e26 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e27_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e27 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (1253 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩], [⟨(23 : ℚ) / 20, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e28_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e28 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (179 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e29_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e29 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (113 / 2500), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e30_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e30 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (551 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e31_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e31 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e32_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e32 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e33_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e33 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e34_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e34 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e35_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e35 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (551 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e36_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e36 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e37_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e37 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (97 / 1250), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e38_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e38 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e39_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e39 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (107 / 1000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e40_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e40 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (911 / 10000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(43 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(43 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(33 : ℚ) / 20, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(33 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e41_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e41 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (329 / 5000), ⟨[([⟨(83 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(83 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(73 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(73 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(63 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(63 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩]), ([⟨(53 : ℚ) / 20, (57 : ℚ) / 10, (0 : ℚ)⟩], [⟨(53 : ℚ) / 20, (26 : ℚ) / 5, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e42_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e42 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (267 / 10000), ⟨[]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e43_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e43 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (179 / 5000), ⟨[]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e44_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e44 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (113 / 2500), ⟨[]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e45_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e45 = true := by native_decide
def rpp_r2_s16_1_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (551 / 10000), ⟨[]⟩⟩
private theorem rpp_r2_s16_1_l0_i0_e46_ok : QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none rpp_r2_s16_1_l0_i0_e46 = true := by native_decide
def rpp_r2_s16_1_l0_i0 : List QuarticRppEntryIgnition := [rpp_r2_s16_1_l0_i0_e0, rpp_r2_s16_1_l0_i0_e1, rpp_r2_s16_1_l0_i0_e2, rpp_r2_s16_1_l0_i0_e3, rpp_r2_s16_1_l0_i0_e4, rpp_r2_s16_1_l0_i0_e5, rpp_r2_s16_1_l0_i0_e6, rpp_r2_s16_1_l0_i0_e7, rpp_r2_s16_1_l0_i0_e8, rpp_r2_s16_1_l0_i0_e9, rpp_r2_s16_1_l0_i0_e10, rpp_r2_s16_1_l0_i0_e11, rpp_r2_s16_1_l0_i0_e12, rpp_r2_s16_1_l0_i0_e13, rpp_r2_s16_1_l0_i0_e14, rpp_r2_s16_1_l0_i0_e15, rpp_r2_s16_1_l0_i0_e16, rpp_r2_s16_1_l0_i0_e17, rpp_r2_s16_1_l0_i0_e18, rpp_r2_s16_1_l0_i0_e19, rpp_r2_s16_1_l0_i0_e20, rpp_r2_s16_1_l0_i0_e21, rpp_r2_s16_1_l0_i0_e22, rpp_r2_s16_1_l0_i0_e23, rpp_r2_s16_1_l0_i0_e24, rpp_r2_s16_1_l0_i0_e25, rpp_r2_s16_1_l0_i0_e26, rpp_r2_s16_1_l0_i0_e27, rpp_r2_s16_1_l0_i0_e28, rpp_r2_s16_1_l0_i0_e29, rpp_r2_s16_1_l0_i0_e30, rpp_r2_s16_1_l0_i0_e31, rpp_r2_s16_1_l0_i0_e32, rpp_r2_s16_1_l0_i0_e33, rpp_r2_s16_1_l0_i0_e34, rpp_r2_s16_1_l0_i0_e35, rpp_r2_s16_1_l0_i0_e36, rpp_r2_s16_1_l0_i0_e37, rpp_r2_s16_1_l0_i0_e38, rpp_r2_s16_1_l0_i0_e39, rpp_r2_s16_1_l0_i0_e40, rpp_r2_s16_1_l0_i0_e41, rpp_r2_s16_1_l0_i0_e42, rpp_r2_s16_1_l0_i0_e43, rpp_r2_s16_1_l0_i0_e44, rpp_r2_s16_1_l0_i0_e45, rpp_r2_s16_1_l0_i0_e46]
theorem rpp_r2_s16_1_l0_i0_ok : rpp_r2_s16_1_l0_i0.all (QuarticRppEntryIgnition.check 17 (93 / 20) (57 / 10) none) = true := by
  simp only [rpp_r2_s16_1_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s16_1_l0_i0_e0_ok, rpp_r2_s16_1_l0_i0_e1_ok, rpp_r2_s16_1_l0_i0_e2_ok, rpp_r2_s16_1_l0_i0_e3_ok, rpp_r2_s16_1_l0_i0_e4_ok, rpp_r2_s16_1_l0_i0_e5_ok, rpp_r2_s16_1_l0_i0_e6_ok, rpp_r2_s16_1_l0_i0_e7_ok, rpp_r2_s16_1_l0_i0_e8_ok, rpp_r2_s16_1_l0_i0_e9_ok, rpp_r2_s16_1_l0_i0_e10_ok, rpp_r2_s16_1_l0_i0_e11_ok, rpp_r2_s16_1_l0_i0_e12_ok, rpp_r2_s16_1_l0_i0_e13_ok, rpp_r2_s16_1_l0_i0_e14_ok, rpp_r2_s16_1_l0_i0_e15_ok, rpp_r2_s16_1_l0_i0_e16_ok, rpp_r2_s16_1_l0_i0_e17_ok, rpp_r2_s16_1_l0_i0_e18_ok, rpp_r2_s16_1_l0_i0_e19_ok, rpp_r2_s16_1_l0_i0_e20_ok, rpp_r2_s16_1_l0_i0_e21_ok, rpp_r2_s16_1_l0_i0_e22_ok, rpp_r2_s16_1_l0_i0_e23_ok, rpp_r2_s16_1_l0_i0_e24_ok, rpp_r2_s16_1_l0_i0_e25_ok, rpp_r2_s16_1_l0_i0_e26_ok, rpp_r2_s16_1_l0_i0_e27_ok, rpp_r2_s16_1_l0_i0_e28_ok, rpp_r2_s16_1_l0_i0_e29_ok, rpp_r2_s16_1_l0_i0_e30_ok, rpp_r2_s16_1_l0_i0_e31_ok, rpp_r2_s16_1_l0_i0_e32_ok, rpp_r2_s16_1_l0_i0_e33_ok, rpp_r2_s16_1_l0_i0_e34_ok, rpp_r2_s16_1_l0_i0_e35_ok, rpp_r2_s16_1_l0_i0_e36_ok, rpp_r2_s16_1_l0_i0_e37_ok, rpp_r2_s16_1_l0_i0_e38_ok, rpp_r2_s16_1_l0_i0_e39_ok, rpp_r2_s16_1_l0_i0_e40_ok, rpp_r2_s16_1_l0_i0_e41_ok, rpp_r2_s16_1_l0_i0_e42_ok, rpp_r2_s16_1_l0_i0_e43_ok, rpp_r2_s16_1_l0_i0_e44_ok, rpp_r2_s16_1_l0_i0_e45_ok, rpp_r2_s16_1_l0_i0_e46_ok]
def hw_r2_s16_2_l0_i0 : List QuarticHWEntryIgnition := [⟨5, (457259 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨6, (229029 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨7, (57357 / 10), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨8, (57457 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨9, (28779 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directPos 1 1 1 1 199651 100000 1 1 calc_s16_4)⟩, ⟨10, (1451 / 2), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 21 20 44227 10000 100411 50000 25617 25000 calc_s16_0)⟩, ⟨11, (7483 / 20), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 50481 25000 53597 50000 calc_s16_1)⟩, ⟨12, (993 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 50481 25000 53597 50000 calc_s16_1)⟩, ⟨13, (527 / 5), QuarticHWCertIgnition.std (QuarticHWCert.directNeg 23 20 11023 4000 50481 25000 53597 50000 calc_s16_1)⟩]
theorem hw_r2_s16_2_l0_i0_ok : hw_r2_s16_2_l0_i0.all (QuarticHWEntryIgnition.check 17 (57 / 10) 7 none) = true := by native_decide
def rpp_r2_s16_2_l0_i0_e0 : QuarticRppEntryIgnition := ⟨.tang, 1, 17, (19 / 2000), ⟨[]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e0_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e0 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e1 : QuarticRppEntryIgnition := ⟨.tang, 2, 17, (197 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (1 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e1_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e1 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e2 : QuarticRppEntryIgnition := ⟨.tang, 3, 17, (19 / 625), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (1 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e2_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e2 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e3 : QuarticRppEntryIgnition := ⟨.tang, 4, 2, (457 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e3_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e3 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e4 : QuarticRppEntryIgnition := ⟨.tang, 5, 2, (559 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e4_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e4 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e5 : QuarticRppEntryIgnition := ⟨.tang, 6, 2, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e5_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e5 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e6 : QuarticRppEntryIgnition := ⟨.tang, 7, 2, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e6_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e6 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e7 : QuarticRppEntryIgnition := ⟨.tang, 8, 2, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e7_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e7 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e8 : QuarticRppEntryIgnition := ⟨.tang, 9, 2, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e8_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e8 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e9 : QuarticRppEntryIgnition := ⟨.tang, 10, 2, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e9_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e9 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e10 : QuarticRppEntryIgnition := ⟨.tang, 11, 2, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e10_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e10 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e11 : QuarticRppEntryIgnition := ⟨.tang, 4, 17, (419 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (1 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e11_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e11 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e12 : QuarticRppEntryIgnition := ⟨.tang, 5, 17, (34 / 625), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e12_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e12 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e13 : QuarticRppEntryIgnition := ⟨.tang, 6, 17, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (1 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e13_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e13 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e14 : QuarticRppEntryIgnition := ⟨.tang, 7, 5, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e14_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e14 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e15 : QuarticRppEntryIgnition := ⟨.tang, 8, 5, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e15_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e15 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e16 : QuarticRppEntryIgnition := ⟨.tang, 9, 5, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e16_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e16 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e17 : QuarticRppEntryIgnition := ⟨.tang, 10, 5, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e17_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e17 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e18 : QuarticRppEntryIgnition := ⟨.tang, 11, 5, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e18_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e18 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e19 : QuarticRppEntryIgnition := ⟨.tang, 7, 17, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (1 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e19_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e19 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e20 : QuarticRppEntryIgnition := ⟨.tang, 8, 17, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (1 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e20_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e20 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e21 : QuarticRppEntryIgnition := ⟨.tang, 9, 17, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (1 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e21_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e21 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e22 : QuarticRppEntryIgnition := ⟨.tang, 10, 8, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e22_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e22 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e23 : QuarticRppEntryIgnition := ⟨.tang, 11, 8, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e23_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e23 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e24 : QuarticRppEntryIgnition := ⟨.tang, 10, 17, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (4 : ℚ), (1 : ℚ)⟩], [⟨(6 : ℚ) / 5, (4 : ℚ), (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e24_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e24 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e25 : QuarticRppEntryIgnition := ⟨.tang, 11, 9, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e25_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e25 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e26 : QuarticRppEntryIgnition := ⟨.tang, 11, 17, (1461 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩]), ([⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩], [⟨(17 : ℚ) / 10, (9 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩], [⟨(6 : ℚ) / 5, (4 : ℚ), (0 : ℚ)⟩]), ([⟨(7 : ℚ) / 10, (7 : ℚ) / 2, (1 : ℚ)⟩], [⟨(7 : ℚ) / 10, (7 : ℚ) / 2, (1 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e26_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e26 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e27 : QuarticRppEntryIgnition := ⟨.tang, 9, 7, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e27_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e27 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e28 : QuarticRppEntryIgnition := ⟨.tang, 10, 7, (623 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩], [⟨(11 : ℚ) / 5, (5 : ℚ), (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e28_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e28 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e29 : QuarticRppEntryIgnition := ⟨.tang, 3, 1, (9 / 250), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e29_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e29 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e30 : QuarticRppEntryIgnition := ⟨.tang, 4, 1, (457 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e30_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e30 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e31 : QuarticRppEntryIgnition := ⟨.tang, 5, 1, (559 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e31_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e31 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e32 : QuarticRppEntryIgnition := ⟨.tang, 6, 1, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e32_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e32 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e33 : QuarticRppEntryIgnition := ⟨.tang, 7, 1, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e33_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e33 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e34 : QuarticRppEntryIgnition := ⟨.tang, 8, 1, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e34_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e34 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e35 : QuarticRppEntryIgnition := ⟨.tang, 9, 1, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e35_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e35 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e36 : QuarticRppEntryIgnition := ⟨.tang, 5, 3, (559 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e36_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e36 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e37 : QuarticRppEntryIgnition := ⟨.tang, 6, 3, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e37_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e37 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e38 : QuarticRppEntryIgnition := ⟨.tang, 7, 3, (393 / 5000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e38_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e38 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e39 : QuarticRppEntryIgnition := ⟨.tang, 8, 3, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e39_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e39 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e40 : QuarticRppEntryIgnition := ⟨.tang, 9, 3, (1067 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e40_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e40 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e41 : QuarticRppEntryIgnition := ⟨.tang, 8, 6, (917 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩], [⟨(16 : ℚ) / 5, (6 : ℚ), (0 : ℚ)⟩]), ([⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩], [⟨(27 : ℚ) / 10, (11 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e41_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e41 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e42 : QuarticRppEntryIgnition := ⟨.tang, 6, 4, (667 / 10000), ⟨[([⟨(26 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(26 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(47 : ℚ) / 10, (7 : ℚ), (0 : ℚ)⟩], [⟨(47 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(21 : ℚ) / 5, (7 : ℚ), (0 : ℚ)⟩], [⟨(21 : ℚ) / 5, (13 : ℚ) / 2, (0 : ℚ)⟩]), ([⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩], [⟨(37 : ℚ) / 10, (13 : ℚ) / 2, (0 : ℚ)⟩])]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e42_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e42 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e43 : QuarticRppEntryIgnition := ⟨.tang, 2, 0, (67 / 2500), ⟨[]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e43_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e43 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e44 : QuarticRppEntryIgnition := ⟨.tang, 3, 0, (9 / 250), ⟨[]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e44_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e44 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e45 : QuarticRppEntryIgnition := ⟨.tang, 4, 0, (457 / 10000), ⟨[]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e45_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e45 = true := by native_decide
def rpp_r2_s16_2_l0_i0_e46 : QuarticRppEntryIgnition := ⟨.tang, 5, 0, (559 / 10000), ⟨[]⟩⟩
private theorem rpp_r2_s16_2_l0_i0_e46_ok : QuarticRppEntryIgnition.check 17 (57 / 10) 7 none rpp_r2_s16_2_l0_i0_e46 = true := by native_decide
def rpp_r2_s16_2_l0_i0 : List QuarticRppEntryIgnition := [rpp_r2_s16_2_l0_i0_e0, rpp_r2_s16_2_l0_i0_e1, rpp_r2_s16_2_l0_i0_e2, rpp_r2_s16_2_l0_i0_e3, rpp_r2_s16_2_l0_i0_e4, rpp_r2_s16_2_l0_i0_e5, rpp_r2_s16_2_l0_i0_e6, rpp_r2_s16_2_l0_i0_e7, rpp_r2_s16_2_l0_i0_e8, rpp_r2_s16_2_l0_i0_e9, rpp_r2_s16_2_l0_i0_e10, rpp_r2_s16_2_l0_i0_e11, rpp_r2_s16_2_l0_i0_e12, rpp_r2_s16_2_l0_i0_e13, rpp_r2_s16_2_l0_i0_e14, rpp_r2_s16_2_l0_i0_e15, rpp_r2_s16_2_l0_i0_e16, rpp_r2_s16_2_l0_i0_e17, rpp_r2_s16_2_l0_i0_e18, rpp_r2_s16_2_l0_i0_e19, rpp_r2_s16_2_l0_i0_e20, rpp_r2_s16_2_l0_i0_e21, rpp_r2_s16_2_l0_i0_e22, rpp_r2_s16_2_l0_i0_e23, rpp_r2_s16_2_l0_i0_e24, rpp_r2_s16_2_l0_i0_e25, rpp_r2_s16_2_l0_i0_e26, rpp_r2_s16_2_l0_i0_e27, rpp_r2_s16_2_l0_i0_e28, rpp_r2_s16_2_l0_i0_e29, rpp_r2_s16_2_l0_i0_e30, rpp_r2_s16_2_l0_i0_e31, rpp_r2_s16_2_l0_i0_e32, rpp_r2_s16_2_l0_i0_e33, rpp_r2_s16_2_l0_i0_e34, rpp_r2_s16_2_l0_i0_e35, rpp_r2_s16_2_l0_i0_e36, rpp_r2_s16_2_l0_i0_e37, rpp_r2_s16_2_l0_i0_e38, rpp_r2_s16_2_l0_i0_e39, rpp_r2_s16_2_l0_i0_e40, rpp_r2_s16_2_l0_i0_e41, rpp_r2_s16_2_l0_i0_e42, rpp_r2_s16_2_l0_i0_e43, rpp_r2_s16_2_l0_i0_e44, rpp_r2_s16_2_l0_i0_e45, rpp_r2_s16_2_l0_i0_e46]
theorem rpp_r2_s16_2_l0_i0_ok : rpp_r2_s16_2_l0_i0.all (QuarticRppEntryIgnition.check 17 (57 / 10) 7 none) = true := by
  simp only [rpp_r2_s16_2_l0_i0, List.all_cons, List.all_nil, Bool.and_true, rpp_r2_s16_2_l0_i0_e0_ok, rpp_r2_s16_2_l0_i0_e1_ok, rpp_r2_s16_2_l0_i0_e2_ok, rpp_r2_s16_2_l0_i0_e3_ok, rpp_r2_s16_2_l0_i0_e4_ok, rpp_r2_s16_2_l0_i0_e5_ok, rpp_r2_s16_2_l0_i0_e6_ok, rpp_r2_s16_2_l0_i0_e7_ok, rpp_r2_s16_2_l0_i0_e8_ok, rpp_r2_s16_2_l0_i0_e9_ok, rpp_r2_s16_2_l0_i0_e10_ok, rpp_r2_s16_2_l0_i0_e11_ok, rpp_r2_s16_2_l0_i0_e12_ok, rpp_r2_s16_2_l0_i0_e13_ok, rpp_r2_s16_2_l0_i0_e14_ok, rpp_r2_s16_2_l0_i0_e15_ok, rpp_r2_s16_2_l0_i0_e16_ok, rpp_r2_s16_2_l0_i0_e17_ok, rpp_r2_s16_2_l0_i0_e18_ok, rpp_r2_s16_2_l0_i0_e19_ok, rpp_r2_s16_2_l0_i0_e20_ok, rpp_r2_s16_2_l0_i0_e21_ok, rpp_r2_s16_2_l0_i0_e22_ok, rpp_r2_s16_2_l0_i0_e23_ok, rpp_r2_s16_2_l0_i0_e24_ok, rpp_r2_s16_2_l0_i0_e25_ok, rpp_r2_s16_2_l0_i0_e26_ok, rpp_r2_s16_2_l0_i0_e27_ok, rpp_r2_s16_2_l0_i0_e28_ok, rpp_r2_s16_2_l0_i0_e29_ok, rpp_r2_s16_2_l0_i0_e30_ok, rpp_r2_s16_2_l0_i0_e31_ok, rpp_r2_s16_2_l0_i0_e32_ok, rpp_r2_s16_2_l0_i0_e33_ok, rpp_r2_s16_2_l0_i0_e34_ok, rpp_r2_s16_2_l0_i0_e35_ok, rpp_r2_s16_2_l0_i0_e36_ok, rpp_r2_s16_2_l0_i0_e37_ok, rpp_r2_s16_2_l0_i0_e38_ok, rpp_r2_s16_2_l0_i0_e39_ok, rpp_r2_s16_2_l0_i0_e40_ok, rpp_r2_s16_2_l0_i0_e41_ok, rpp_r2_s16_2_l0_i0_e42_ok, rpp_r2_s16_2_l0_i0_e43_ok, rpp_r2_s16_2_l0_i0_e44_ok, rpp_r2_s16_2_l0_i0_e45_ok, rpp_r2_s16_2_l0_i0_e46_ok]
end LonelyRunner.StagedCellsN2Delta18
