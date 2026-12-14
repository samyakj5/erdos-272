module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 579 to 582, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP579k17h17 : Mid.Policy := ⟨579, 582, 8, 5, 10036, 98965, false⟩

private theorem gainP579k17h17 : WorstPoint.Gram.checkGain false 17 35383 579 4 = true := by
  decide +kernel

private theorem tollP579k17h17 : WorstPoint.crestToll policyP579k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP579k17h17_0 : entry false policyP579k17h17 17 17 254000 163576 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_1 : entry false policyP579k17h17 17 17 163576 140216 4 1621293 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_2 : entry false policyP579k17h17 17 17 140216 128012 4 1501329 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_3 : entry false policyP579k17h17 17 17 128012 121390 4 1434663 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_4 : entry false policyP579k17h17 17 17 121390 112011 4 1397155 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_5 : entry false policyP579k17h17 17 17 112011 104446 4 1342233 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_6 : entry false policyP579k17h17 17 17 104446 99475 4 1296237 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_7 : entry false policyP579k17h17 17 17 99475 96175 4 1265099 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_8 : entry false policyP579k17h17 17 17 96175 93932 4 1243995 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_9 : entry false policyP579k17h17 17 17 93932 92586 4 1229445 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_10 : entry false policyP579k17h17 17 17 92586 91734 4 1220629 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_11 : entry false policyP579k17h17 17 17 91734 91097 4 1215017 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_12 : entry false policyP579k17h17 17 17 91097 90746 4 1210803 0 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_14 : entry false policyP579k17h17 17 17 90746 85173 4 1208475 0 100934 = true := by
  decide +kernel

private theorem partP579k17h17_15 : entry false policyP579k17h17 17 17 85173 82108 4 1170889 0 100934 = true := by
  decide +kernel

private theorem partP579k17h17_16 : entry false policyP579k17h17 17 17 82108 80586 4 1149691 0 100934 = true := by
  decide +kernel

private theorem partP579k17h17_17 : entry false policyP579k17h17 17 17 80586 79823 4 1139019 0 100934 = true := by
  decide +kernel

private theorem partP579k17h17_18 : entry false policyP579k17h17 17 17 79823 79488 4 1133631 0 100934 = true := by
  decide +kernel

private theorem partP579k17h17_20 : entry false policyP579k17h17 17 17 79488 76512 4 1131257 0 50467 = true := by
  decide +kernel

private theorem partP579k17h17_21 : entry false policyP579k17h17 17 17 76512 74956 4 1109945 0 50467 = true := by
  decide +kernel

private theorem partP579k17h17_22 : entry false policyP579k17h17 17 17 74956 74169 4 1098635 0 50467 = true := by
  decide +kernel

private theorem partP579k17h17_23 : entry false policyP579k17h17 17 17 74169 73782 4 1092871 0 50467 = true := by
  decide +kernel

private theorem partP579k17h17_25 : entry false policyP579k17h17 17 17 73782 72048 4 1090025 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_26 : entry false policyP579k17h17 17 17 72048 71122 4 1077183 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_27 : entry false policyP579k17h17 17 17 71122 70640 4 1070261 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_28 : entry false policyP579k17h17 17 17 70640 70158 4 782439849076 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_29 : entry false policyP579k17h17 17 17 70158 69461 4 784487847492 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_30 : entry false policyP579k17h17 17 17 69461 68439 4 787451845180 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_31 : entry false policyP579k17h17 17 17 68439 66898 4 791807841750 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_32 : entry false policyP579k17h17 17 17 66898 64566 4 798395836490 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_33 : entry false policyP579k17h17 17 17 64566 61168 4 808407828310 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_34 : entry false policyP579k17h17 17 17 61168 56030 4 823093815890 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_35 : entry false policyP579k17h17 17 17 56030 48315 4 845525795862 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_36 : entry false policyP579k17h17 17 17 48315 36606 4 879737762474 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_37 : entry false policyP579k17h17 17 17 36606 18542 4 932951701768 0 25233 = true := by
  decide +kernel

private theorem partP579k17h17_38 : entry false policyP579k17h17 17 17 18542 0 2 548188 0 25233 = true := by
  decide +kernel

private theorem chainP579k17h17_27 : ChainAt false policyP579k17h17 17 17 71122 0 25233 :=
  ChainAt.cons partP579k17h17_27 (ChainAt.cons partP579k17h17_28 (ChainAt.cons partP579k17h17_29 (ChainAt.cons partP579k17h17_30 (ChainAt.cons partP579k17h17_31 (ChainAt.cons partP579k17h17_32 (ChainAt.cons partP579k17h17_33 (ChainAt.cons partP579k17h17_34 (ChainAt.cons partP579k17h17_35 (ChainAt.cons partP579k17h17_36 (ChainAt.cons partP579k17h17_37 (ChainAt.endAt partP579k17h17_38)))))))))))

private theorem partP579k17h17_39 : entry false policyP579k17h17 17 17 73782 72552 4 1044531 25233 50467 = true := by
  decide +kernel

private theorem partP579k17h17_40 : entry false policyP579k17h17 17 17 72552 71861 4 1034547 25233 50467 = true := by
  decide +kernel

private theorem partP579k17h17_41 : entry false policyP579k17h17 17 17 71861 71496 4 1028893 25233 50467 = true := by
  decide +kernel

private theorem partP579k17h17_43 : entry false policyP579k17h17 17 17 71496 70369 4 682419708310 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_44 : entry false policyP579k17h17 17 17 70369 68682 4 687127703696 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_45 : entry false policyP579k17h17 17 17 68682 66159 4 694199696644 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_46 : entry false policyP579k17h17 17 17 66159 62360 4 704823685744 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_47 : entry false policyP579k17h17 17 17 62360 56601 4 720933668466 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_48 : entry false policyP579k17h17 17 17 56601 47919 4 745621640012 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_49 : entry false policyP579k17h17 17 17 47919 34580 4 783475590702 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_50 : entry false policyP579k17h17 17 17 34580 13392 4 843223492146 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_51 : entry false policyP579k17h17 17 17 13392 0 2 176266 25233 37850 = true := by
  decide +kernel

private theorem partP579k17h17_52 : entry false policyP579k17h17 17 17 71496 70580 4 999465 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_53 : entry false policyP579k17h17 17 17 70580 70045 4 638459629924 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_54 : entry false policyP579k17h17 17 17 70045 69243 4 640681627442 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_55 : entry false policyP579k17h17 17 17 69243 68034 4 644017623682 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_56 : entry false policyP579k17h17 17 17 68034 66229 4 649057617916 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_57 : entry false policyP579k17h17 17 17 66229 63511 4 656605609082 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_58 : entry false policyP579k17h17 17 17 63511 59424 4 668029595240 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_59 : entry false policyP579k17h17 17 17 59424 53272 4 685337573074 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_60 : entry false policyP579k17h17 17 17 53272 43923 4 711695536078 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_61 : entry false policyP579k17h17 17 17 43923 29367 4 752483468638 37850 50467 = true := by
  decide +kernel

private theorem partP579k17h17_62 : entry false policyP579k17h17 17 17 29367 5118 4 494906 37850 50467 = true := by
  decide +kernel

private theorem chainP579k17h17_63 : ChainAt false policyP579k17h17 17 17 5118 37850 50467 :=
  ChainAt.close (by decide +kernel : min 50467 (Maple.exteriorCost 5118) < 37850)

private theorem chainP579k17h17_42 : ChainAt false policyP579k17h17 17 17 71496 25233 50467 :=
  ChainAt.split (mid:=37850) (ChainAt.cons partP579k17h17_43 (ChainAt.cons partP579k17h17_44 (ChainAt.cons partP579k17h17_45 (ChainAt.cons partP579k17h17_46 (ChainAt.cons partP579k17h17_47 (ChainAt.cons partP579k17h17_48 (ChainAt.cons partP579k17h17_49 (ChainAt.cons partP579k17h17_50 (ChainAt.endAt partP579k17h17_51))))))))) (ChainAt.cons partP579k17h17_52 (ChainAt.cons partP579k17h17_53 (ChainAt.cons partP579k17h17_54 (ChainAt.cons partP579k17h17_55 (ChainAt.cons partP579k17h17_56 (ChainAt.cons partP579k17h17_57 (ChainAt.cons partP579k17h17_58 (ChainAt.cons partP579k17h17_59 (ChainAt.cons partP579k17h17_60 (ChainAt.cons partP579k17h17_61 (ChainAt.cons partP579k17h17_62 (chainP579k17h17_63))))))))))))

private theorem chainP579k17h17_41 : ChainAt false policyP579k17h17 17 17 71861 25233 50467 :=
  ChainAt.cons partP579k17h17_41 (chainP579k17h17_42)

private theorem chainP579k17h17_24 : ChainAt false policyP579k17h17 17 17 73782 0 50467 :=
  ChainAt.split (mid:=25233) (ChainAt.cons partP579k17h17_25 (ChainAt.cons partP579k17h17_26 (chainP579k17h17_27))) (ChainAt.cons partP579k17h17_39 (ChainAt.cons partP579k17h17_40 (chainP579k17h17_41)))

private theorem partP579k17h17_64 : entry false policyP579k17h17 17 17 79488 77294 4 1041601 50467 100934 = true := by
  decide +kernel

private theorem partP579k17h17_65 : entry false policyP579k17h17 17 17 77294 76111 4 1022681 50467 100934 = true := by
  decide +kernel

private theorem partP579k17h17_66 : entry false policyP579k17h17 17 17 76111 75562 4 1012315 50467 100934 = true := by
  decide +kernel

private theorem partP579k17h17_67 : entry false policyP579k17h17 17 17 75562 75166 4 1007465 50467 100934 = true := by
  decide +kernel

private theorem partP579k17h17_69 : entry false policyP579k17h17 17 17 75166 73528 4 1003951 50467 75700 = true := by
  decide +kernel

private theorem partP579k17h17_70 : entry false policyP579k17h17 17 17 73528 72615 4 989263 50467 75700 = true := by
  decide +kernel

private theorem partP579k17h17_71 : entry false policyP579k17h17 17 17 72615 72151 4 980969 50467 75700 = true := by
  decide +kernel

private theorem partP579k17h17_72 : entry false policyP579k17h17 17 17 72151 71901 4 976723 50467 75700 = true := by
  decide +kernel

private theorem partP579k17h17_74 : entry false policyP579k17h17 17 17 71901 70853 4 974427 50467 63083 = true := by
  decide +kernel

private theorem partP579k17h17_75 : entry false policyP579k17h17 17 17 70853 70264 4 964737 50467 63083 = true := by
  decide +kernel

private theorem partP579k17h17_76 : entry false policyP579k17h17 17 17 70264 69944 4 959241 50467 63083 = true := by
  decide +kernel

private theorem partP579k17h17_78 : entry false policyP579k17h17 17 17 69944 68445 4 593581549820 50467 56775 = true := by
  decide +kernel

private theorem partP579k17h17_79 : entry false policyP579k17h17 17 17 68445 66173 4 599777541820 50467 56775 = true := by
  decide +kernel

private theorem partP579k17h17_80 : entry false policyP579k17h17 17 17 66173 62731 4 609205529260 50467 56775 = true := by
  decide +kernel

private theorem partP579k17h17_81 : entry false policyP579k17h17 17 17 62731 57505 4 623579509142 50467 56775 = true := by
  decide +kernel

private theorem partP579k17h17_82 : entry false policyP579k17h17 17 17 57505 49461 4 645613475682 50467 56775 = true := by
  decide +kernel

private theorem partP579k17h17_83 : entry false policyP579k17h17 17 17 49461 36963 4 680039415218 50467 56775 = true := by
  decide +kernel

private theorem partP579k17h17_84 : entry false policyP579k17h17 17 17 36963 16570 4 734835284094 50467 56775 = true := by
  decide +kernel

private theorem chainP579k17h17_85 : ChainAt false policyP579k17h17 17 17 16570 50467 56775 :=
  ChainAt.close (by decide +kernel : min 56775 (Maple.exteriorCost 16570) < 50467)

private theorem partP579k17h17_86 : entry false policyP579k17h17 17 17 69944 68899 4 569927510272 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_87 : entry false policyP579k17h17 17 17 68899 67345 4 574229504356 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_88 : entry false policyP579k17h17 17 17 67345 64985 4 580645495334 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_89 : entry false policyP579k17h17 17 17 64985 61406 4 590429481086 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_90 : entry false policyP579k17h17 17 17 61406 55918 4 605361458076 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_91 : entry false policyP579k17h17 17 17 55918 47447 4 628489418886 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_92 : entry false policyP579k17h17 17 17 47447 34143 4 664755345592 56775 63083 = true := by
  decide +kernel

private theorem partP579k17h17_93 : entry false policyP579k17h17 17 17 34143 11770 4 723193164262 56775 63083 = true := by
  decide +kernel

private theorem chainP579k17h17_94 : ChainAt false policyP579k17h17 17 17 11770 56775 63083 :=
  ChainAt.close (by decide +kernel : min 63083 (Maple.exteriorCost 11770) < 56775)

private theorem chainP579k17h17_93 : ChainAt false policyP579k17h17 17 17 34143 56775 63083 :=
  ChainAt.cons partP579k17h17_93 (chainP579k17h17_94)

private theorem chainP579k17h17_77 : ChainAt false policyP579k17h17 17 17 69944 50467 63083 :=
  ChainAt.split (mid:=56775) (ChainAt.cons partP579k17h17_78 (ChainAt.cons partP579k17h17_79 (ChainAt.cons partP579k17h17_80 (ChainAt.cons partP579k17h17_81 (ChainAt.cons partP579k17h17_82 (ChainAt.cons partP579k17h17_83 (ChainAt.cons partP579k17h17_84 (chainP579k17h17_85)))))))) (ChainAt.cons partP579k17h17_86 (ChainAt.cons partP579k17h17_87 (ChainAt.cons partP579k17h17_88 (ChainAt.cons partP579k17h17_89 (ChainAt.cons partP579k17h17_90 (ChainAt.cons partP579k17h17_91 (ChainAt.cons partP579k17h17_92 (chainP579k17h17_93))))))))

private theorem partP579k17h17_95 : entry false policyP579k17h17 17 17 71901 70822 4 943109 63083 75700 = true := by
  decide +kernel

private theorem partP579k17h17_96 : entry false policyP579k17h17 17 17 70822 70217 4 932427 63083 75700 = true := by
  decide +kernel

private theorem partP579k17h17_97 : entry false policyP579k17h17 17 17 70217 69867 4 926375 63083 75700 = true := by
  decide +kernel

private theorem partP579k17h17_99 : entry false policyP579k17h17 17 17 69867 69172 4 922853 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_100 : entry false policyP579k17h17 17 17 69172 68167 4 549509465318 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_101 : entry false policyP579k17h17 17 17 68167 66634 4 553639459154 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_102 : entry false policyP579k17h17 17 17 66634 64299 4 559955449498 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_103 : entry false policyP579k17h17 17 17 64299 60775 4 569617434166 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_104 : entry false policyP579k17h17 17 17 60775 55388 4 584289409418 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_105 : entry false policyP579k17h17 17 17 55388 47005 4 606937367058 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_106 : entry false policyP579k17h17 17 17 47005 33705 4 642731285568 63083 69391 = true := by
  decide +kernel

private theorem partP579k17h17_107 : entry false policyP579k17h17 17 17 33705 10763 4 700981055454 63083 69391 = true := by
  decide +kernel

private theorem chainP579k17h17_108 : ChainAt false policyP579k17h17 17 17 10763 63083 69391 :=
  ChainAt.close (by decide +kernel : min 69391 (Maple.exteriorCost 10763) < 63083)

private theorem chainP579k17h17_106 : ChainAt false policyP579k17h17 17 17 47005 63083 69391 :=
  ChainAt.cons partP579k17h17_106 (ChainAt.cons partP579k17h17_107 (chainP579k17h17_108))

private theorem partP579k17h17_109 : entry false policyP579k17h17 17 17 69867 68993 5 905187 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_110 : entry false policyP579k17h17 17 17 68993 68280 5 895965 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_111 : entry false policyP579k17h17 17 17 68280 67201 4 529637417994 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_112 : entry false policyP579k17h17 17 17 67201 65552 4 534063410758 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_113 : entry false policyP579k17h17 17 17 65552 63083 4 540849399356 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_114 : entry false policyP579k17h17 17 17 63083 59273 4 551053381430 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_115 : entry false policyP579k17h17 17 17 59273 53425 4 566907351460 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_116 : entry false policyP579k17h17 17 17 53425 44288 4 591499298532 69391 75700 = true := by
  decide +kernel

private theorem partP579k17h17_117 : entry false policyP579k17h17 17 17 44288 29397 4 630575188488 69391 75700 = true := by
  decide +kernel

private theorem chainP579k17h17_118 : ChainAt false policyP579k17h17 17 17 29397 69391 75700 :=
  ChainAt.close (by decide +kernel : min 75700 (Maple.exteriorCost 29397) < 69391)

private theorem chainP579k17h17_116 : ChainAt false policyP579k17h17 17 17 53425 69391 75700 :=
  ChainAt.cons partP579k17h17_116 (ChainAt.cons partP579k17h17_117 (chainP579k17h17_118))

private theorem chainP579k17h17_98 : ChainAt false policyP579k17h17 17 17 69867 63083 75700 :=
  ChainAt.split (mid:=69391) (ChainAt.cons partP579k17h17_99 (ChainAt.cons partP579k17h17_100 (ChainAt.cons partP579k17h17_101 (ChainAt.cons partP579k17h17_102 (ChainAt.cons partP579k17h17_103 (ChainAt.cons partP579k17h17_104 (ChainAt.cons partP579k17h17_105 (chainP579k17h17_106)))))))) (ChainAt.cons partP579k17h17_109 (ChainAt.cons partP579k17h17_110 (ChainAt.cons partP579k17h17_111 (ChainAt.cons partP579k17h17_112 (ChainAt.cons partP579k17h17_113 (ChainAt.cons partP579k17h17_114 (ChainAt.cons partP579k17h17_115 (chainP579k17h17_116))))))))

private theorem chainP579k17h17_73 : ChainAt false policyP579k17h17 17 17 71901 50467 75700 :=
  ChainAt.split (mid:=63083) (ChainAt.cons partP579k17h17_74 (ChainAt.cons partP579k17h17_75 (ChainAt.cons partP579k17h17_76 (chainP579k17h17_77)))) (ChainAt.cons partP579k17h17_95 (ChainAt.cons partP579k17h17_96 (ChainAt.cons partP579k17h17_97 (chainP579k17h17_98))))

private theorem chainP579k17h17_71 : ChainAt false policyP579k17h17 17 17 72615 50467 75700 :=
  ChainAt.cons partP579k17h17_71 (ChainAt.cons partP579k17h17_72 (chainP579k17h17_73))

private theorem partP579k17h17_119 : entry false policyP579k17h17 17 17 75166 73401 4 942299 75700 100934 = true := by
  decide +kernel

private theorem partP579k17h17_120 : entry false policyP579k17h17 17 17 73401 72387 4 924157 75700 100934 = true := by
  decide +kernel

private theorem partP579k17h17_121 : entry false policyP579k17h17 17 17 72387 71834 4 913539 75700 100934 = true := by
  decide +kernel

private theorem partP579k17h17_122 : entry false policyP579k17h17 17 17 71834 71506 4 907685 75700 100934 = true := by
  decide +kernel

private theorem partP579k17h17_124 : entry false policyP579k17h17 17 17 71506 70409 4 904191 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_125 : entry false policyP579k17h17 17 17 70409 69772 5 892385 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_126 : entry false policyP579k17h17 17 17 69772 69218 5 885441 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_127 : entry false policyP579k17h17 17 17 69218 68752 5 879349 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_128 : entry false policyP579k17h17 17 17 68752 68389 5 874185 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_129 : entry false policyP579k17h17 17 17 68389 68079 5 870137 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_130 : entry false policyP579k17h17 17 17 68079 67859 5 866661 75700 88317 = true := by
  decide +kernel

private theorem partP579k17h17_132 : entry false policyP579k17h17 17 17 67859 66956 4 507883372064 75700 82008 = true := by
  decide +kernel

private theorem partP579k17h17_133 : entry false policyP579k17h17 17 17 66956 65560 4 511579365502 75700 82008 = true := by
  decide +kernel

private theorem partP579k17h17_134 : entry false policyP579k17h17 17 17 65560 63443 4 517305355064 75700 82008 = true := by
  decide +kernel

private theorem partP579k17h17_135 : entry false policyP579k17h17 17 17 63443 60167 4 526021338510 75700 82008 = true := by
  decide +kernel

private theorem partP579k17h17_136 : entry false policyP579k17h17 17 17 60167 55118 4 539585310932 75700 82008 = true := by
  decide +kernel

private theorem partP579k17h17_137 : entry false policyP579k17h17 17 17 55118 47210 4 560681262592 75700 82008 = true := by
  decide +kernel

private theorem partP579k17h17_138 : entry false policyP579k17h17 17 17 47210 34334 4 594201164662 75700 82008 = true := by
  decide +kernel

private theorem chainP579k17h17_139 : ChainAt false policyP579k17h17 17 17 34334 75700 82008 :=
  ChainAt.close (by decide +kernel : min 82008 (Maple.exteriorCost 34334) < 75700)

private theorem chainP579k17h17_135 : ChainAt false policyP579k17h17 17 17 63443 75700 82008 :=
  ChainAt.cons partP579k17h17_135 (ChainAt.cons partP579k17h17_136 (ChainAt.cons partP579k17h17_137 (ChainAt.cons partP579k17h17_138 (chainP579k17h17_139))))

private theorem partP579k17h17_140 : entry false policyP579k17h17 17 17 67859 66592 5 843235 82008 88317 = true := by
  decide +kernel

private theorem partP579k17h17_141 : entry false policyP579k17h17 17 17 66592 65337 4 489643317706 82008 88317 = true := by
  decide +kernel

private theorem partP579k17h17_142 : entry false policyP579k17h17 17 17 65337 63438 4 494777307462 82008 88317 = true := by
  decide +kernel

private theorem partP579k17h17_143 : entry false policyP579k17h17 17 17 63438 60472 4 502571291262 82008 88317 = true := by
  decide +kernel

private theorem partP579k17h17_144 : entry false policyP579k17h17 17 17 60472 55886 4 514805264044 82008 88317 = true := by
  decide +kernel

private theorem partP579k17h17_145 : entry false policyP579k17h17 17 17 55886 48596 4 533877216198 82008 88317 = true := by
  decide +kernel

private theorem partP579k17h17_146 : entry false policyP579k17h17 17 17 48596 36608 4 564593117312 82008 88317 = true := by
  decide +kernel

private theorem chainP579k17h17_147 : ChainAt false policyP579k17h17 17 17 36608 82008 88317 :=
  ChainAt.close (by decide +kernel : min 88317 (Maple.exteriorCost 36608) < 82008)

private theorem chainP579k17h17_143 : ChainAt false policyP579k17h17 17 17 63438 82008 88317 :=
  ChainAt.cons partP579k17h17_143 (ChainAt.cons partP579k17h17_144 (ChainAt.cons partP579k17h17_145 (ChainAt.cons partP579k17h17_146 (chainP579k17h17_147))))

private theorem chainP579k17h17_131 : ChainAt false policyP579k17h17 17 17 67859 75700 88317 :=
  ChainAt.split (mid:=82008) (ChainAt.cons partP579k17h17_132 (ChainAt.cons partP579k17h17_133 (ChainAt.cons partP579k17h17_134 (chainP579k17h17_135)))) (ChainAt.cons partP579k17h17_140 (ChainAt.cons partP579k17h17_141 (ChainAt.cons partP579k17h17_142 (chainP579k17h17_143))))

private theorem partP579k17h17_148 : entry false policyP579k17h17 17 17 71506 69995 5 864807 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_149 : entry false policyP579k17h17 17 17 69995 68633 5 846917 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_150 : entry false policyP579k17h17 17 17 68633 67419 5 830371 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_151 : entry false policyP579k17h17 17 17 67419 66372 5 815259 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_152 : entry false policyP579k17h17 17 17 66372 65371 5 801931 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_153 : entry false policyP579k17h17 17 17 65371 64538 5 788915 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_154 : entry false policyP579k17h17 17 17 64538 63694 5 777867 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_155 : entry false policyP579k17h17 17 17 63694 62826 4 478115244576 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_156 : entry false policyP579k17h17 17 17 62826 61511 4 481673236168 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_157 : entry false policyP579k17h17 17 17 61511 59476 4 487077222954 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_158 : entry false policyP579k17h17 17 17 59476 56310 4 495469201236 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_159 : entry false policyP579k17h17 17 17 56310 51199 4 508599163742 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_160 : entry false policyP579k17h17 17 17 51199 42820 4 529985089402 88317 100934 = true := by
  decide +kernel

private theorem partP579k17h17_161 : entry false policyP579k17h17 17 17 42820 23264 4 565576844632 88317 100934 = true := by
  decide +kernel

private theorem chainP579k17h17_162 : ChainAt false policyP579k17h17 17 17 23264 88317 100934 :=
  ChainAt.close (by decide +kernel : min 100934 (Maple.exteriorCost 23264) < 88317)

private theorem chainP579k17h17_159 : ChainAt false policyP579k17h17 17 17 56310 88317 100934 :=
  ChainAt.cons partP579k17h17_159 (ChainAt.cons partP579k17h17_160 (ChainAt.cons partP579k17h17_161 (chainP579k17h17_162)))

private theorem chainP579k17h17_123 : ChainAt false policyP579k17h17 17 17 71506 75700 100934 :=
  ChainAt.split (mid:=88317) (ChainAt.cons partP579k17h17_124 (ChainAt.cons partP579k17h17_125 (ChainAt.cons partP579k17h17_126 (ChainAt.cons partP579k17h17_127 (ChainAt.cons partP579k17h17_128 (ChainAt.cons partP579k17h17_129 (ChainAt.cons partP579k17h17_130 (chainP579k17h17_131)))))))) (ChainAt.cons partP579k17h17_148 (ChainAt.cons partP579k17h17_149 (ChainAt.cons partP579k17h17_150 (ChainAt.cons partP579k17h17_151 (ChainAt.cons partP579k17h17_152 (ChainAt.cons partP579k17h17_153 (ChainAt.cons partP579k17h17_154 (ChainAt.cons partP579k17h17_155 (ChainAt.cons partP579k17h17_156 (ChainAt.cons partP579k17h17_157 (ChainAt.cons partP579k17h17_158 (chainP579k17h17_159))))))))))))

private theorem chainP579k17h17_121 : ChainAt false policyP579k17h17 17 17 72387 75700 100934 :=
  ChainAt.cons partP579k17h17_121 (ChainAt.cons partP579k17h17_122 (chainP579k17h17_123))

private theorem chainP579k17h17_68 : ChainAt false policyP579k17h17 17 17 75166 50467 100934 :=
  ChainAt.split (mid:=75700) (ChainAt.cons partP579k17h17_69 (ChainAt.cons partP579k17h17_70 (chainP579k17h17_71))) (ChainAt.cons partP579k17h17_119 (ChainAt.cons partP579k17h17_120 (chainP579k17h17_121)))

private theorem chainP579k17h17_19 : ChainAt false policyP579k17h17 17 17 79488 0 100934 :=
  ChainAt.split (mid:=50467) (ChainAt.cons partP579k17h17_20 (ChainAt.cons partP579k17h17_21 (ChainAt.cons partP579k17h17_22 (ChainAt.cons partP579k17h17_23 (chainP579k17h17_24))))) (ChainAt.cons partP579k17h17_64 (ChainAt.cons partP579k17h17_65 (ChainAt.cons partP579k17h17_66 (ChainAt.cons partP579k17h17_67 (chainP579k17h17_68)))))

private theorem partP579k17h17_163 : entry false policyP579k17h17 17 17 90746 86490 4 1033157 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_164 : entry false policyP579k17h17 17 17 86490 83204 4 990949 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_165 : entry false policyP579k17h17 17 17 83204 80846 4 956741 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_166 : entry false policyP579k17h17 17 17 80846 79137 4 931201 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_167 : entry false policyP579k17h17 17 17 79137 77890 4 912113 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_168 : entry false policyP579k17h17 17 17 77890 76931 4 897853 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_169 : entry false policyP579k17h17 17 17 76931 76244 4 886683 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_170 : entry false policyP579k17h17 17 17 76244 75775 4 878569 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_171 : entry false policyP579k17h17 17 17 75775 75416 4 872971 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_172 : entry false policyP579k17h17 17 17 75416 75064 4 868655 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_173 : entry false policyP579k17h17 17 17 75064 74806 4 864397 100934 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_175 : entry false policyP579k17h17 17 17 74806 72936 4 861257 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_176 : entry false policyP579k17h17 17 17 72936 71788 4 838037 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_177 : entry false policyP579k17h17 17 17 71788 70907 5 823349 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_178 : entry false policyP579k17h17 17 17 70907 69846 5 811837 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_179 : entry false policyP579k17h17 17 17 69846 68820 5 797677 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_180 : entry false policyP579k17h17 17 17 68820 67855 5 783653 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_181 : entry false policyP579k17h17 17 17 67855 67010 5 770145 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_182 : entry false policyP579k17h17 17 17 67010 66186 5 758045 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_183 : entry false policyP579k17h17 17 17 66186 65313 5 745985 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_184 : entry false policyP579k17h17 17 17 65313 64479 5 732909 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_185 : entry false policyP579k17h17 17 17 64479 63549 5 720105 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_186 : entry false policyP579k17h17 17 17 63549 62512 5 705443 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_187 : entry false policyP579k17h17 17 17 62512 61321 5 688569 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_188 : entry false policyP579k17h17 17 17 61321 60053 5 668429 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_189 : entry false policyP579k17h17 17 17 60053 58509 5 645979 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_190 : entry false policyP579k17h17 17 17 58509 56553 5 616989 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_191 : entry false policyP579k17h17 17 17 56553 53057 4 577032 100934 131905 = true := by
  decide +kernel

private theorem partP579k17h17_192 : entry false policyP579k17h17 17 17 53057 45041 4 475286967354 100934 131905 = true := by
  decide +kernel

private theorem chainP579k17h17_193 : ChainAt false policyP579k17h17 17 17 45041 100934 131905 :=
  ChainAt.close (by decide +kernel : min 131905 (Maple.exteriorCost 45041) < 100934)

private theorem chainP579k17h17_190 : ChainAt false policyP579k17h17 17 17 58509 100934 131905 :=
  ChainAt.cons partP579k17h17_190 (ChainAt.cons partP579k17h17_191 (ChainAt.cons partP579k17h17_192 (chainP579k17h17_193)))

private theorem chainP579k17h17_176 : ChainAt false policyP579k17h17 17 17 72936 100934 131905 :=
  ChainAt.cons partP579k17h17_176 (ChainAt.cons partP579k17h17_177 (ChainAt.cons partP579k17h17_178 (ChainAt.cons partP579k17h17_179 (ChainAt.cons partP579k17h17_180 (ChainAt.cons partP579k17h17_181 (ChainAt.cons partP579k17h17_182 (ChainAt.cons partP579k17h17_183 (ChainAt.cons partP579k17h17_184 (ChainAt.cons partP579k17h17_185 (ChainAt.cons partP579k17h17_186 (ChainAt.cons partP579k17h17_187 (ChainAt.cons partP579k17h17_188 (ChainAt.cons partP579k17h17_189 (chainP579k17h17_190))))))))))))))

private theorem partP579k17h17_194 : entry false policyP579k17h17 17 17 74806 69594 5 726943 131905 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_195 : entry false policyP579k17h17 17 17 69594 62202 5 624897 131905 1000000 = true := by
  decide +kernel

private theorem partP579k17h17_196 : entry false policyP579k17h17 17 17 62202 47726 5 365239 131905 1000000 = true := by
  decide +kernel

private theorem chainP579k17h17_197 : ChainAt false policyP579k17h17 17 17 47726 131905 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 47726) < 131905)

private theorem chainP579k17h17_195 : ChainAt false policyP579k17h17 17 17 69594 131905 1000000 :=
  ChainAt.cons partP579k17h17_195 (ChainAt.cons partP579k17h17_196 (chainP579k17h17_197))

private theorem chainP579k17h17_174 : ChainAt false policyP579k17h17 17 17 74806 100934 1000000 :=
  ChainAt.split (mid:=131905) (ChainAt.cons partP579k17h17_175 (chainP579k17h17_176)) (ChainAt.cons partP579k17h17_194 (chainP579k17h17_195))

private theorem chainP579k17h17_13 : ChainAt false policyP579k17h17 17 17 90746 0 1000000 :=
  ChainAt.split (mid:=100934) (ChainAt.cons partP579k17h17_14 (ChainAt.cons partP579k17h17_15 (ChainAt.cons partP579k17h17_16 (ChainAt.cons partP579k17h17_17 (ChainAt.cons partP579k17h17_18 (chainP579k17h17_19)))))) (ChainAt.cons partP579k17h17_163 (ChainAt.cons partP579k17h17_164 (ChainAt.cons partP579k17h17_165 (ChainAt.cons partP579k17h17_166 (ChainAt.cons partP579k17h17_167 (ChainAt.cons partP579k17h17_168 (ChainAt.cons partP579k17h17_169 (ChainAt.cons partP579k17h17_170 (ChainAt.cons partP579k17h17_171 (ChainAt.cons partP579k17h17_172 (ChainAt.cons partP579k17h17_173 (chainP579k17h17_174))))))))))))

private theorem coverP579k17h17 : Covers false policyP579k17h17 17 17 :=
  ChainAt.cons partP579k17h17_0 (ChainAt.cons partP579k17h17_1 (ChainAt.cons partP579k17h17_2 (ChainAt.cons partP579k17h17_3 (ChainAt.cons partP579k17h17_4 (ChainAt.cons partP579k17h17_5 (ChainAt.cons partP579k17h17_6 (ChainAt.cons partP579k17h17_7 (ChainAt.cons partP579k17h17_8 (ChainAt.cons partP579k17h17_9 (ChainAt.cons partP579k17h17_10 (ChainAt.cons partP579k17h17_11 (ChainAt.cons partP579k17h17_12 (chainP579k17h17_13)))))))))))))

theorem rangeP579k17h17 : Section false 579 582 17 17 :=
  section_of (p:=10036) (u:=98965) (P:=35383) coverP579k17h17 tollP579k17h17 gainP579k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
