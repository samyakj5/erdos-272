module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 575 to 589, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 98000
set_option maxHeartbeats 36000000

def policyextraL575k18h18 : Mid.Policy := ⟨575, 589, 29, 18, 10546, 103199, false⟩

private theorem gainextraL575k18h18 : WorstPoint.Gram.checkGain true 17 41973 575 15 = true := by
  decide +kernel

private theorem tollextraL575k18h18 : WorstPoint.crestToll policyextraL575k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL575k18h18_0 : entry false policyextraL575k18h18 18 18 254000 171060 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_1 : entry false policyextraL575k18h18 18 18 171060 156472 4 1658379 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_2 : entry false policyextraL575k18h18 18 18 156472 149409 4 1586263 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_3 : entry false policyextraL575k18h18 18 18 149409 145708 4 1550141 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_4 : entry false policyextraL575k18h18 18 18 145708 143927 4 1530871 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_5 : entry false policyextraL575k18h18 18 18 143927 143129 4 1521511 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_6 : entry false policyextraL575k18h18 18 18 143129 142756 4 1517297 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_8 : entry false policyextraL575k18h18 18 18 142756 132049 4 1515325 0 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_9 : entry false policyextraL575k18h18 18 18 132049 128056 4 1457543 0 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_10 : entry false policyextraL575k18h18 18 18 128056 126403 5 1435399 0 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_11 : entry false policyextraL575k18h18 18 18 126403 125528 5 1426129 0 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_12 : entry false policyextraL575k18h18 18 18 125528 125168 5 1421199 0 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_14 : entry false policyextraL575k18h18 18 18 125168 116231 5 1419165 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_15 : entry false policyextraL575k18h18 18 18 116231 107554 5 1367709 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_16 : entry false policyextraL575k18h18 18 18 107554 102002 5 1315819 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_17 : entry false policyextraL575k18h18 18 18 102002 98406 5 1281513 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_18 : entry false policyextraL575k18h18 18 18 98406 96268 5 1258791 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_19 : entry false policyextraL575k18h18 18 18 96268 94907 5 1245085 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_20 : entry false policyextraL575k18h18 18 18 94907 94081 5 1236281 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_21 : entry false policyextraL575k18h18 18 18 94081 93614 5 1230907 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_22 : entry false policyextraL575k18h18 18 18 93614 93347 5 1227859 0 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_24 : entry false policyextraL575k18h18 18 18 93347 90507 5 638119864228 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_25 : entry false policyextraL575k18h18 18 18 90507 86832 5 649351856726 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_26 : entry false policyextraL575k18h18 18 18 86832 81941 4 706559889250 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_27 : entry false policyextraL575k18h18 18 18 81941 75434 4 726623875636 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_28 : entry false policyextraL575k18h18 18 18 75434 66804 4 753643856254 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_29 : entry false policyextraL575k18h18 18 18 66804 55368 4 790079827938 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_30 : entry false policyextraL575k18h18 18 18 55368 40249 4 839483784700 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_31 : entry false policyextraL575k18h18 18 18 40249 18466 4 806488 0 43129 = true := by
  decide +kernel

private theorem partextraL575k18h18_32 : entry false policyextraL575k18h18 18 18 18466 0 3 547560 0 43129 = true := by
  decide +kernel

private theorem chainextraL575k18h18_27 : ChainAt false policyextraL575k18h18 18 18 81941 0 43129 :=
  ChainAt.cons partextraL575k18h18_27 (ChainAt.cons partextraL575k18h18_28 (ChainAt.cons partextraL575k18h18_29 (ChainAt.cons partextraL575k18h18_30 (ChainAt.cons partextraL575k18h18_31 (ChainAt.endAt partextraL575k18h18_32)))))

private theorem partextraL575k18h18_33 : entry false policyextraL575k18h18 18 18 93347 91480 5 1165417 43129 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_34 : entry false policyextraL575k18h18 18 18 91480 90397 5 1151433 43129 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_35 : entry false policyextraL575k18h18 18 18 90397 89746 5 1143237 43129 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_36 : entry false policyextraL575k18h18 18 18 89746 89302 5 1138279 43129 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_37 : entry false policyextraL575k18h18 18 18 89302 89011 5 1134885 43129 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_39 : entry false policyextraL575k18h18 18 18 89011 84869 5 494189626840 43129 64694 = true := by
  decide +kernel

private theorem partextraL575k18h18_40 : entry false policyextraL575k18h18 18 18 84869 79456 5 510359610722 43129 64694 = true := by
  decide +kernel

private theorem partextraL575k18h18_41 : entry false policyextraL575k18h18 18 18 79456 72290 4 573891630432 43129 64694 = true := by
  decide +kernel

private theorem partextraL575k18h18_42 : entry false policyextraL575k18h18 18 18 72290 62734 4 603093598364 43129 64694 = true := by
  decide +kernel

private theorem partextraL575k18h18_43 : entry false policyextraL575k18h18 18 18 62734 49936 4 642729549168 43129 64694 = true := by
  decide +kernel

private theorem partextraL575k18h18_44 : entry false policyextraL575k18h18 18 18 49936 32658 4 697139466650 43129 64694 = true := by
  decide +kernel

private theorem partextraL575k18h18_45 : entry false policyextraL575k18h18 18 18 32658 6352 4 520302 43129 64694 = true := by
  decide +kernel

private theorem chainextraL575k18h18_46 : ChainAt false policyextraL575k18h18 18 18 6352 43129 64694 :=
  ChainAt.close (by decide +kernel : min 64694 (Maple.exteriorCost 6352) < 43129)

private theorem partextraL575k18h18_47 : entry false policyextraL575k18h18 18 18 89011 87108 5 414763509070 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_48 : entry false policyextraL575k18h18 18 18 87108 84642 5 422097500428 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_49 : entry false policyextraL575k18h18 18 18 84642 81395 5 431639488856 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_50 : entry false policyextraL575k18h18 18 18 81395 77164 5 444273472932 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_51 : entry false policyextraL575k18h18 18 18 77164 71623 5 460851450868 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_52 : entry false policyextraL575k18h18 18 18 71623 64386 5 482771419376 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_53 : entry false policyextraL575k18h18 18 18 64386 54758 5 511765372728 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_54 : entry false policyextraL575k18h18 18 18 54758 41691 5 551007297026 64694 86259 = true := by
  decide +kernel

private theorem partextraL575k18h18_55 : entry false policyextraL575k18h18 18 18 41691 21761 5 541120 64694 86259 = true := by
  decide +kernel

private theorem chainextraL575k18h18_56 : ChainAt false policyextraL575k18h18 18 18 21761 64694 86259 :=
  ChainAt.close (by decide +kernel : min 86259 (Maple.exteriorCost 21761) < 64694)

private theorem chainextraL575k18h18_38 : ChainAt false policyextraL575k18h18 18 18 89011 43129 86259 :=
  ChainAt.split (mid:=64694) (ChainAt.cons partextraL575k18h18_39 (ChainAt.cons partextraL575k18h18_40 (ChainAt.cons partextraL575k18h18_41 (ChainAt.cons partextraL575k18h18_42 (ChainAt.cons partextraL575k18h18_43 (ChainAt.cons partextraL575k18h18_44 (ChainAt.cons partextraL575k18h18_45 (chainextraL575k18h18_46)))))))) (ChainAt.cons partextraL575k18h18_47 (ChainAt.cons partextraL575k18h18_48 (ChainAt.cons partextraL575k18h18_49 (ChainAt.cons partextraL575k18h18_50 (ChainAt.cons partextraL575k18h18_51 (ChainAt.cons partextraL575k18h18_52 (ChainAt.cons partextraL575k18h18_53 (ChainAt.cons partextraL575k18h18_54 (ChainAt.cons partextraL575k18h18_55 (chainextraL575k18h18_56))))))))))

private theorem chainextraL575k18h18_36 : ChainAt false policyextraL575k18h18 18 18 89746 43129 86259 :=
  ChainAt.cons partextraL575k18h18_36 (ChainAt.cons partextraL575k18h18_37 (chainextraL575k18h18_38))

private theorem chainextraL575k18h18_23 : ChainAt false policyextraL575k18h18 18 18 93347 0 86259 :=
  ChainAt.split (mid:=43129) (ChainAt.cons partextraL575k18h18_24 (ChainAt.cons partextraL575k18h18_25 (ChainAt.cons partextraL575k18h18_26 (chainextraL575k18h18_27)))) (ChainAt.cons partextraL575k18h18_33 (ChainAt.cons partextraL575k18h18_34 (ChainAt.cons partextraL575k18h18_35 (chainextraL575k18h18_36))))

private theorem partextraL575k18h18_57 : entry false policyextraL575k18h18 18 18 125168 114912 5 1335131 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_58 : entry false policyextraL575k18h18 18 18 114912 108549 5 1262007 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_59 : entry false policyextraL575k18h18 18 18 108549 104435 5 1214053 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_60 : entry false policyextraL575k18h18 18 18 104435 101507 5 1181831 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_61 : entry false policyextraL575k18h18 18 18 101507 99743 5 1158255 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_62 : entry false policyextraL575k18h18 18 18 99743 98608 5 1143773 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_63 : entry false policyextraL575k18h18 18 18 98608 97864 5 1134339 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_64 : entry false policyextraL575k18h18 18 18 97864 97437 5 1128105 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_65 : entry false policyextraL575k18h18 18 18 97437 97203 5 1124509 86259 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_67 : entry false policyextraL575k18h18 18 18 97203 94490 5 1122531 86259 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_68 : entry false policyextraL575k18h18 18 18 94490 92589 5 1099305 86259 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_69 : entry false policyextraL575k18h18 18 18 92589 91447 5 1082673 86259 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_70 : entry false policyextraL575k18h18 18 18 91447 90708 5 1072535 86259 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_71 : entry false policyextraL575k18h18 18 18 90708 90259 5 1065913 86259 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_72 : entry false policyextraL575k18h18 18 18 90259 89984 5 1061865 86259 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_74 : entry false policyextraL575k18h18 18 18 89984 88343 5 1059375 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_75 : entry false policyextraL575k18h18 18 18 88343 87275 5 1044379 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_76 : entry false policyextraL575k18h18 18 18 87275 86600 5 1034477 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_77 : entry false policyextraL575k18h18 18 18 86600 85986 5 345259373416 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_78 : entry false policyextraL575k18h18 18 18 85986 85134 5 347609369980 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_79 : entry false policyextraL575k18h18 18 18 85134 84044 5 350875365148 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_80 : entry false policyextraL575k18h18 18 18 84044 82612 5 355059358858 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_81 : entry false policyextraL575k18h18 18 18 82612 80753 5 360571350404 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_82 : entry false policyextraL575k18h18 18 18 80753 78324 5 367747339084 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_83 : entry false policyextraL575k18h18 18 18 78324 75117 5 377161323662 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_84 : entry false policyextraL575k18h18 18 18 75117 70929 5 389655302082 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_85 : entry false policyextraL575k18h18 18 18 70929 65319 5 406089271486 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_86 : entry false policyextraL575k18h18 18 18 65319 57806 5 428313225150 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_87 : entry false policyextraL575k18h18 18 18 57806 47443 5 458467149364 86259 107824 = true := by
  decide +kernel

private theorem partextraL575k18h18_88 : entry false policyextraL575k18h18 18 18 47443 29512 5 490810 86259 107824 = true := by
  decide +kernel

private theorem chainextraL575k18h18_89 : ChainAt false policyextraL575k18h18 18 18 29512 86259 107824 :=
  ChainAt.close (by decide +kernel : min 107824 (Maple.exteriorCost 29512) < 86259)

private theorem chainextraL575k18h18_84 : ChainAt false policyextraL575k18h18 18 18 75117 86259 107824 :=
  ChainAt.cons partextraL575k18h18_84 (ChainAt.cons partextraL575k18h18_85 (ChainAt.cons partextraL575k18h18_86 (ChainAt.cons partextraL575k18h18_87 (ChainAt.cons partextraL575k18h18_88 (chainextraL575k18h18_89)))))

private theorem partextraL575k18h18_90 : entry false policyextraL575k18h18 18 18 89984 88120 5 1009369 107824 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_91 : entry false policyextraL575k18h18 18 18 88120 86802 5 990255 107824 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_92 : entry false policyextraL575k18h18 18 18 86802 85990 5 976449 107824 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_93 : entry false policyextraL575k18h18 18 18 85990 85429 5 967815 107824 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_94 : entry false policyextraL575k18h18 18 18 85429 85058 5 961793 107824 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_95 : entry false policyextraL575k18h18 18 18 85058 84814 5 957783 107824 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_97 : entry false policyextraL575k18h18 18 18 84814 82773 5 273941229072 107824 118606 = true := by
  decide +kernel

private theorem partextraL575k18h18_98 : entry false policyextraL575k18h18 18 18 82773 80040 5 281711214296 107824 118606 = true := by
  decide +kernel

private theorem partextraL575k18h18_99 : entry false policyextraL575k18h18 18 18 80040 76406 5 292161193390 107824 118606 = true := by
  decide +kernel

private theorem partextraL575k18h18_100 : entry false policyextraL575k18h18 18 18 76406 71470 5 306139163288 107824 118606 = true := by
  decide +kernel

private theorem partextraL575k18h18_101 : entry false policyextraL575k18h18 18 18 71470 64709 5 325275117140 107824 118606 = true := by
  decide +kernel

private theorem partextraL575k18h18_102 : entry false policyextraL575k18h18 18 18 64709 55091 5 351781039676 107824 118606 = true := by
  decide +kernel

private theorem partextraL575k18h18_103 : entry false policyextraL575k18h18 18 18 55091 39405 5 390096865416 107824 118606 = true := by
  decide +kernel

private theorem chainextraL575k18h18_104 : ChainAt false policyextraL575k18h18 18 18 39405 107824 118606 :=
  ChainAt.close (by decide +kernel : min 118606 (Maple.exteriorCost 39405) < 107824)

private theorem chainextraL575k18h18_100 : ChainAt false policyextraL575k18h18 18 18 76406 107824 118606 :=
  ChainAt.cons partextraL575k18h18_100 (ChainAt.cons partextraL575k18h18_101 (ChainAt.cons partextraL575k18h18_102 (ChainAt.cons partextraL575k18h18_103 (chainextraL575k18h18_104))))

private theorem partextraL575k18h18_105 : entry false policyextraL575k18h18 18 18 84814 83450 5 922717 118606 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_106 : entry false policyextraL575k18h18 18 18 83450 81602 5 240283146794 118606 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_107 : entry false policyextraL575k18h18 18 18 81602 79094 5 247301131206 118606 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_108 : entry false policyextraL575k18h18 18 18 79094 75709 5 256863108752 118606 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_109 : entry false policyextraL575k18h18 18 18 75709 71009 5 269839075644 118606 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_110 : entry false policyextraL575k18h18 18 18 71009 64360 5 287991022726 118606 129389 = true := by
  decide +kernel

private theorem partextraL575k18h18_111 : entry false policyextraL575k18h18 18 18 64360 54450 5 313944925538 118606 129389 = true := by
  decide +kernel

private theorem chainextraL575k18h18_112 : ChainAt false policyextraL575k18h18 18 18 54450 118606 129389 :=
  ChainAt.close (by decide +kernel : min 129389 (Maple.exteriorCost 54450) < 118606)

private theorem chainextraL575k18h18_108 : ChainAt false policyextraL575k18h18 18 18 79094 118606 129389 :=
  ChainAt.cons partextraL575k18h18_108 (ChainAt.cons partextraL575k18h18_109 (ChainAt.cons partextraL575k18h18_110 (ChainAt.cons partextraL575k18h18_111 (chainextraL575k18h18_112))))

private theorem chainextraL575k18h18_96 : ChainAt false policyextraL575k18h18 18 18 84814 107824 129389 :=
  ChainAt.split (mid:=118606) (ChainAt.cons partextraL575k18h18_97 (ChainAt.cons partextraL575k18h18_98 (ChainAt.cons partextraL575k18h18_99 (chainextraL575k18h18_100)))) (ChainAt.cons partextraL575k18h18_105 (ChainAt.cons partextraL575k18h18_106 (ChainAt.cons partextraL575k18h18_107 (chainextraL575k18h18_108))))

private theorem chainextraL575k18h18_73 : ChainAt false policyextraL575k18h18 18 18 89984 86259 129389 :=
  ChainAt.split (mid:=107824) (ChainAt.cons partextraL575k18h18_74 (ChainAt.cons partextraL575k18h18_75 (ChainAt.cons partextraL575k18h18_76 (ChainAt.cons partextraL575k18h18_77 (ChainAt.cons partextraL575k18h18_78 (ChainAt.cons partextraL575k18h18_79 (ChainAt.cons partextraL575k18h18_80 (ChainAt.cons partextraL575k18h18_81 (ChainAt.cons partextraL575k18h18_82 (ChainAt.cons partextraL575k18h18_83 (chainextraL575k18h18_84))))))))))) (ChainAt.cons partextraL575k18h18_90 (ChainAt.cons partextraL575k18h18_91 (ChainAt.cons partextraL575k18h18_92 (ChainAt.cons partextraL575k18h18_93 (ChainAt.cons partextraL575k18h18_94 (ChainAt.cons partextraL575k18h18_95 (chainextraL575k18h18_96)))))))

private theorem chainextraL575k18h18_70 : ChainAt false policyextraL575k18h18 18 18 91447 86259 129389 :=
  ChainAt.cons partextraL575k18h18_70 (ChainAt.cons partextraL575k18h18_71 (ChainAt.cons partextraL575k18h18_72 (chainextraL575k18h18_73)))

private theorem partextraL575k18h18_113 : entry false policyextraL575k18h18 18 18 97203 94173 5 1029005 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_114 : entry false policyextraL575k18h18 18 18 94173 91897 5 996689 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_115 : entry false policyextraL575k18h18 18 18 91897 90293 5 971445 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_116 : entry false policyextraL575k18h18 18 18 90293 89171 5 953101 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_117 : entry false policyextraL575k18h18 18 18 89171 88338 5 939973 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_118 : entry false policyextraL575k18h18 18 18 88338 87759 5 930059 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_119 : entry false policyextraL575k18h18 18 18 87759 87337 5 923081 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_120 : entry false policyextraL575k18h18 18 18 87337 87052 5 917949 129389 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_122 : entry false policyextraL575k18h18 18 18 87052 85469 5 914459 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_123 : entry false policyextraL575k18h18 18 18 85469 84285 5 894727 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_124 : entry false policyextraL575k18h18 18 18 84285 83382 5 879557 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_125 : entry false policyextraL575k18h18 18 18 83382 82735 5 867731 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_126 : entry false policyextraL575k18h18 18 18 82735 82213 5 859113 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_127 : entry false policyextraL575k18h18 18 18 82213 81839 5 852069 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_128 : entry false policyextraL575k18h18 18 18 81839 81506 5 846971 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_129 : entry false policyextraL575k18h18 18 18 81506 81270 5 842391 129389 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_131 : entry false policyextraL575k18h18 18 18 81270 79104 5 209847048970 129389 140171 = true := by
  decide +kernel

private theorem partextraL575k18h18_132 : entry false policyextraL575k18h18 18 18 79104 76096 5 218069026300 129389 140171 = true := by
  decide +kernel

private theorem partextraL575k18h18_133 : entry false policyextraL575k18h18 18 18 76096 71785 5 229538991706 129389 140171 = true := by
  decide +kernel

private theorem partextraL575k18h18_134 : entry false policyextraL575k18h18 18 18 71785 65546 5 246088933618 129389 140171 = true := by
  decide +kernel

private theorem partextraL575k18h18_135 : entry false policyextraL575k18h18 18 18 65546 55549 5 270276816938 129389 140171 = true := by
  decide +kernel

private theorem chainextraL575k18h18_136 : ChainAt false policyextraL575k18h18 18 18 55549 129389 140171 :=
  ChainAt.close (by decide +kernel : min 140171 (Maple.exteriorCost 55549) < 129389)

private theorem partextraL575k18h18_137 : entry false policyextraL575k18h18 18 18 81270 79312 5 171300963130 140171 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_138 : entry false policyextraL575k18h18 18 18 79312 76535 5 178696938660 140171 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_139 : entry false policyextraL575k18h18 18 18 76535 72379 5 189230899934 140171 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_140 : entry false policyextraL575k18h18 18 18 72379 65945 5 205094828978 140171 150954 = true := by
  decide +kernel

private theorem partextraL575k18h18_141 : entry false policyextraL575k18h18 18 18 65945 51447 5 229896625340 140171 150954 = true := by
  decide +kernel

private theorem chainextraL575k18h18_142 : ChainAt false policyextraL575k18h18 18 18 51447 140171 150954 :=
  ChainAt.close (by decide +kernel : min 150954 (Maple.exteriorCost 51447) < 140171)

private theorem chainextraL575k18h18_130 : ChainAt false policyextraL575k18h18 18 18 81270 129389 150954 :=
  ChainAt.split (mid:=140171) (ChainAt.cons partextraL575k18h18_131 (ChainAt.cons partextraL575k18h18_132 (ChainAt.cons partextraL575k18h18_133 (ChainAt.cons partextraL575k18h18_134 (ChainAt.cons partextraL575k18h18_135 (chainextraL575k18h18_136)))))) (ChainAt.cons partextraL575k18h18_137 (ChainAt.cons partextraL575k18h18_138 (ChainAt.cons partextraL575k18h18_139 (ChainAt.cons partextraL575k18h18_140 (ChainAt.cons partextraL575k18h18_141 (chainextraL575k18h18_142))))))

private theorem partextraL575k18h18_143 : entry false policyextraL575k18h18 18 18 87052 84035 5 831599 150954 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_144 : entry false policyextraL575k18h18 18 18 84035 81373 5 783483 150954 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_145 : entry false policyextraL575k18h18 18 18 81373 78931 5 736589 150954 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_146 : entry false policyextraL575k18h18 18 18 78931 76508 5 688549 150954 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_147 : entry false policyextraL575k18h18 18 18 76508 72926 5 150868784870 150954 172519 = true := by
  decide +kernel

private theorem partextraL575k18h18_148 : entry false policyextraL575k18h18 18 18 72926 64643 5 164472694730 150954 172519 = true := by
  decide +kernel

private theorem chainextraL575k18h18_149 : ChainAt false policyextraL575k18h18 18 18 64643 150954 172519 :=
  ChainAt.close (by decide +kernel : min 172519 (Maple.exteriorCost 64643) < 150954)

private theorem chainextraL575k18h18_121 : ChainAt false policyextraL575k18h18 18 18 87052 129389 172519 :=
  ChainAt.split (mid:=150954) (ChainAt.cons partextraL575k18h18_122 (ChainAt.cons partextraL575k18h18_123 (ChainAt.cons partextraL575k18h18_124 (ChainAt.cons partextraL575k18h18_125 (ChainAt.cons partextraL575k18h18_126 (ChainAt.cons partextraL575k18h18_127 (ChainAt.cons partextraL575k18h18_128 (ChainAt.cons partextraL575k18h18_129 (chainextraL575k18h18_130))))))))) (ChainAt.cons partextraL575k18h18_143 (ChainAt.cons partextraL575k18h18_144 (ChainAt.cons partextraL575k18h18_145 (ChainAt.cons partextraL575k18h18_146 (ChainAt.cons partextraL575k18h18_147 (ChainAt.cons partextraL575k18h18_148 (chainextraL575k18h18_149)))))))

private theorem chainextraL575k18h18_116 : ChainAt false policyextraL575k18h18 18 18 90293 129389 172519 :=
  ChainAt.cons partextraL575k18h18_116 (ChainAt.cons partextraL575k18h18_117 (ChainAt.cons partextraL575k18h18_118 (ChainAt.cons partextraL575k18h18_119 (ChainAt.cons partextraL575k18h18_120 (chainextraL575k18h18_121)))))

private theorem chainextraL575k18h18_66 : ChainAt false policyextraL575k18h18 18 18 97203 86259 172519 :=
  ChainAt.split (mid:=129389) (ChainAt.cons partextraL575k18h18_67 (ChainAt.cons partextraL575k18h18_68 (ChainAt.cons partextraL575k18h18_69 (chainextraL575k18h18_70)))) (ChainAt.cons partextraL575k18h18_113 (ChainAt.cons partextraL575k18h18_114 (ChainAt.cons partextraL575k18h18_115 (chainextraL575k18h18_116))))

private theorem chainextraL575k18h18_13 : ChainAt false policyextraL575k18h18 18 18 125168 0 172519 :=
  ChainAt.split (mid:=86259) (ChainAt.cons partextraL575k18h18_14 (ChainAt.cons partextraL575k18h18_15 (ChainAt.cons partextraL575k18h18_16 (ChainAt.cons partextraL575k18h18_17 (ChainAt.cons partextraL575k18h18_18 (ChainAt.cons partextraL575k18h18_19 (ChainAt.cons partextraL575k18h18_20 (ChainAt.cons partextraL575k18h18_21 (ChainAt.cons partextraL575k18h18_22 (chainextraL575k18h18_23)))))))))) (ChainAt.cons partextraL575k18h18_57 (ChainAt.cons partextraL575k18h18_58 (ChainAt.cons partextraL575k18h18_59 (ChainAt.cons partextraL575k18h18_60 (ChainAt.cons partextraL575k18h18_61 (ChainAt.cons partextraL575k18h18_62 (ChainAt.cons partextraL575k18h18_63 (ChainAt.cons partextraL575k18h18_64 (ChainAt.cons partextraL575k18h18_65 (chainextraL575k18h18_66))))))))))

private theorem partextraL575k18h18_150 : entry false policyextraL575k18h18 18 18 142756 132026 4 1360473 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_151 : entry false policyextraL575k18h18 18 18 132026 123052 5 1271707 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_152 : entry false policyextraL575k18h18 18 18 123052 115480 5 1190307 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_153 : entry false policyextraL575k18h18 18 18 115480 108893 5 1114925 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_154 : entry false policyextraL575k18h18 18 18 108893 103161 5 1042717 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_155 : entry false policyextraL575k18h18 18 18 103161 97795 5 973119 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_156 : entry false policyextraL575k18h18 18 18 97795 92644 5 900057 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_157 : entry false policyextraL575k18h18 18 18 92644 87322 5 819363 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_158 : entry false policyextraL575k18h18 18 18 87322 81180 5 717891 172519 1000000 = true := by
  decide +kernel

private theorem partextraL575k18h18_159 : entry false policyextraL575k18h18 18 18 81180 72353 5 543409 172519 1000000 = true := by
  decide +kernel

private theorem chainextraL575k18h18_160 : ChainAt false policyextraL575k18h18 18 18 72353 172519 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 72353) < 172519)

private theorem chainextraL575k18h18_155 : ChainAt false policyextraL575k18h18 18 18 103161 172519 1000000 :=
  ChainAt.cons partextraL575k18h18_155 (ChainAt.cons partextraL575k18h18_156 (ChainAt.cons partextraL575k18h18_157 (ChainAt.cons partextraL575k18h18_158 (ChainAt.cons partextraL575k18h18_159 (chainextraL575k18h18_160)))))

private theorem chainextraL575k18h18_7 : ChainAt false policyextraL575k18h18 18 18 142756 0 1000000 :=
  ChainAt.split (mid:=172519) (ChainAt.cons partextraL575k18h18_8 (ChainAt.cons partextraL575k18h18_9 (ChainAt.cons partextraL575k18h18_10 (ChainAt.cons partextraL575k18h18_11 (ChainAt.cons partextraL575k18h18_12 (chainextraL575k18h18_13)))))) (ChainAt.cons partextraL575k18h18_150 (ChainAt.cons partextraL575k18h18_151 (ChainAt.cons partextraL575k18h18_152 (ChainAt.cons partextraL575k18h18_153 (ChainAt.cons partextraL575k18h18_154 (chainextraL575k18h18_155))))))

private theorem coverextraL575k18h18 : Covers false policyextraL575k18h18 18 18 :=
  ChainAt.cons partextraL575k18h18_0 (ChainAt.cons partextraL575k18h18_1 (ChainAt.cons partextraL575k18h18_2 (ChainAt.cons partextraL575k18h18_3 (ChainAt.cons partextraL575k18h18_4 (ChainAt.cons partextraL575k18h18_5 (ChainAt.cons partextraL575k18h18_6 (chainextraL575k18h18_7)))))))

theorem rangeextraL575k18h18 : Section 575 589 18 18 :=
  section_of (k:=18) (H:=18) (N:=575) (M:=589) (p:=10546) (u:=103199) (P:=41973) coverextraL575k18h18 tollextraL575k18h18 gainextraL575k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
