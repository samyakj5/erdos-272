module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 604 to 617, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL604k17h17 : Mid.Policy := ⟨604, 617, 8, 5, 9799, 101549, false⟩

private theorem gainL604k17h17 : WorstPoint.Gram.checkGain true 16 39827 604 14 = true := by
  decide +kernel

private theorem tollL604k17h17 : WorstPoint.crestToll policyL604k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL604k17h17_0 : entry false policyL604k17h17 17 17 254000 156965 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_1 : entry false policyL604k17h17 17 17 156965 136372 4 1588265 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_2 : entry false policyL604k17h17 17 17 136372 125157 4 1480655 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_3 : entry false policyL604k17h17 17 17 125157 118988 4 1418613 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_4 : entry false policyL604k17h17 17 17 118988 109413 4 1383297 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_5 : entry false policyL604k17h17 17 17 109413 102451 4 1326617 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_6 : entry false policyL604k17h17 17 17 102451 97543 4 1283831 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_7 : entry false policyL604k17h17 17 17 97543 94306 4 1252787 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_8 : entry false policyL604k17h17 17 17 94306 92274 4 1231883 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_9 : entry false policyL604k17h17 17 17 92274 90963 4 1218577 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_10 : entry false policyL604k17h17 17 17 90963 89905 4 1209915 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_11 : entry false policyL604k17h17 17 17 89905 89245 4 1202879 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_12 : entry false policyL604k17h17 17 17 89245 88843 4 1198469 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_13 : entry false policyL604k17h17 17 17 88843 88619 4 1195773 0 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_15 : entry false policyL604k17h17 17 17 88619 83107 4 1194269 0 98278 = true := by
  decide +kernel

private theorem partL604k17h17_16 : entry false policyL604k17h17 17 17 83107 80307 4 1156643 0 98278 = true := by
  decide +kernel

private theorem partL604k17h17_17 : entry false policyL604k17h17 17 17 80307 78609 4 1137051 0 98278 = true := by
  decide +kernel

private theorem partL604k17h17_18 : entry false policyL604k17h17 17 17 78609 77742 4 1125003 0 98278 = true := by
  decide +kernel

private theorem partL604k17h17_19 : entry false policyL604k17h17 17 17 77742 77363 4 1118803 0 98278 = true := by
  decide +kernel

private theorem partL604k17h17_21 : entry false policyL604k17h17 17 17 77363 74419 4 1116081 0 49139 = true := by
  decide +kernel

private theorem partL604k17h17_22 : entry false policyL604k17h17 17 17 74419 72889 4 1094705 0 49139 = true := by
  decide +kernel

private theorem partL604k17h17_23 : entry false policyL604k17h17 17 17 72889 72135 4 1083431 0 49139 = true := by
  decide +kernel

private theorem partL604k17h17_24 : entry false policyL604k17h17 17 17 72135 71734 4 1077831 0 49139 = true := by
  decide +kernel

private theorem partL604k17h17_25 : entry false policyL604k17h17 17 17 71734 71469 4 1074841 0 49139 = true := by
  decide +kernel

private theorem partL604k17h17_27 : entry false policyL604k17h17 17 17 71469 69827 4 1072859 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_28 : entry false policyL604k17h17 17 17 69827 68996 4 1060503 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_29 : entry false policyL604k17h17 17 17 68996 68248 4 793477847670 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_30 : entry false policyL604k17h17 17 17 68248 67066 4 796673845156 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_31 : entry false policyL604k17h17 17 17 67066 65292 4 801737841132 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_32 : entry false policyL604k17h17 17 17 65292 62566 4 809363834964 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_33 : entry false policyL604k17h17 17 17 62566 58403 4 821141825178 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_34 : entry false policyL604k17h17 17 17 58403 52003 4 839277809456 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_35 : entry false policyL604k17h17 17 17 52003 42103 4 867513783190 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_36 : entry false policyL604k17h17 17 17 42103 26588 4 912085736356 0 24569 = true := by
  decide +kernel

private theorem partL604k17h17_37 : entry false policyL604k17h17 17 17 26588 0 4 655744 0 24569 = true := by
  decide +kernel

private theorem chainL604k17h17_27 : ChainAt false policyL604k17h17 17 17 71469 0 24569 :=
  ChainAt.cons partL604k17h17_27 (ChainAt.cons partL604k17h17_28 (ChainAt.cons partL604k17h17_29 (ChainAt.cons partL604k17h17_30 (ChainAt.cons partL604k17h17_31 (ChainAt.cons partL604k17h17_32 (ChainAt.cons partL604k17h17_33 (ChainAt.cons partL604k17h17_34 (ChainAt.cons partL604k17h17_35 (ChainAt.cons partL604k17h17_36 (ChainAt.endAt partL604k17h17_37))))))))))

private theorem partL604k17h17_38 : entry false policyL604k17h17 17 17 71469 70310 4 1027005 24569 49139 = true := by
  decide +kernel

private theorem partL604k17h17_39 : entry false policyL604k17h17 17 17 70310 69711 4 1017441 24569 49139 = true := by
  decide +kernel

private theorem partL604k17h17_40 : entry false policyL604k17h17 17 17 69711 69413 4 1012461 24569 49139 = true := by
  decide +kernel

private theorem partL604k17h17_42 : entry false policyL604k17h17 17 17 69413 67597 4 697635707608 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_43 : entry false policyL604k17h17 17 17 67597 64820 4 705283699958 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_44 : entry false policyL604k17h17 17 17 64820 60514 4 717037687826 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_45 : entry false policyL604k17h17 17 17 60514 53822 4 735411667880 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_46 : entry false policyL604k17h17 17 17 53822 43405 4 764329633686 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_47 : entry false policyL604k17h17 17 17 43405 26861 4 810273570270 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_48 : entry false policyL604k17h17 17 17 26861 0 4 885767423842 24569 36854 = true := by
  decide +kernel

private theorem partL604k17h17_49 : entry false policyL604k17h17 17 17 69413 68505 4 651025634448 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_50 : entry false policyL604k17h17 17 17 68505 67103 4 654817630190 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_51 : entry false policyL604k17h17 17 17 67103 64967 4 660689623486 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_52 : entry false policyL604k17h17 17 17 64967 61652 4 669667612952 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_53 : entry false policyL604k17h17 17 17 61652 56547 4 683685595788 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_54 : entry false policyL604k17h17 17 17 56547 48591 4 705481567144 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_55 : entry false policyL604k17h17 17 17 48591 36014 4 739965515794 36854 49139 = true := by
  decide +kernel

private theorem partL604k17h17_56 : entry false policyL604k17h17 17 17 36014 15531 4 795849408628 36854 49139 = true := by
  decide +kernel

private theorem chainL604k17h17_57 : ChainAt false policyL604k17h17 17 17 15531 36854 49139 :=
  ChainAt.close (by decide +kernel : min 49139 (Maple.exteriorCost 15531) < 36854)

private theorem chainL604k17h17_41 : ChainAt false policyL604k17h17 17 17 69413 24569 49139 :=
  ChainAt.split (mid:=36854) (ChainAt.cons partL604k17h17_42 (ChainAt.cons partL604k17h17_43 (ChainAt.cons partL604k17h17_44 (ChainAt.cons partL604k17h17_45 (ChainAt.cons partL604k17h17_46 (ChainAt.cons partL604k17h17_47 (ChainAt.endAt partL604k17h17_48))))))) (ChainAt.cons partL604k17h17_49 (ChainAt.cons partL604k17h17_50 (ChainAt.cons partL604k17h17_51 (ChainAt.cons partL604k17h17_52 (ChainAt.cons partL604k17h17_53 (ChainAt.cons partL604k17h17_54 (ChainAt.cons partL604k17h17_55 (ChainAt.cons partL604k17h17_56 (chainL604k17h17_57)))))))))

private theorem chainL604k17h17_38 : ChainAt false policyL604k17h17 17 17 71469 24569 49139 :=
  ChainAt.cons partL604k17h17_38 (ChainAt.cons partL604k17h17_39 (ChainAt.cons partL604k17h17_40 (chainL604k17h17_41)))

private theorem chainL604k17h17_26 : ChainAt false policyL604k17h17 17 17 71469 0 49139 :=
  ChainAt.split (mid:=24569) (chainL604k17h17_27) (chainL604k17h17_38)

private theorem partL604k17h17_58 : entry false policyL604k17h17 17 17 77363 75233 4 1026103 49139 98278 = true := by
  decide +kernel

private theorem partL604k17h17_59 : entry false policyL604k17h17 17 17 75233 74060 4 1007481 49139 98278 = true := by
  decide +kernel

private theorem partL604k17h17_60 : entry false policyL604k17h17 17 17 74060 73408 4 997059 49139 98278 = true := by
  decide +kernel

private theorem partL604k17h17_61 : entry false policyL604k17h17 17 17 73408 73070 4 991213 49139 98278 = true := by
  decide +kernel

private theorem partL604k17h17_63 : entry false policyL604k17h17 17 17 73070 71415 4 988169 49139 73708 = true := by
  decide +kernel

private theorem partL604k17h17_64 : entry false policyL604k17h17 17 17 71415 70473 4 973103 49139 73708 = true := by
  decide +kernel

private theorem partL604k17h17_65 : entry false policyL604k17h17 17 17 70473 69972 4 964411 49139 73708 = true := by
  decide +kernel

private theorem partL604k17h17_66 : entry false policyL604k17h17 17 17 69972 69696 4 959751 49139 73708 = true := by
  decide +kernel

private theorem partL604k17h17_68 : entry false policyL604k17h17 17 17 69696 68672 4 957175 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_69 : entry false policyL604k17h17 17 17 68672 68044 5 947543 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_70 : entry false policyL604k17h17 17 17 68044 67228 4 610367551946 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_71 : entry false policyL604k17h17 17 17 67228 65993 4 613761547532 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_72 : entry false policyL604k17h17 17 17 65993 64095 4 618909540718 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_73 : entry false policyL604k17h17 17 17 64095 61144 4 626847529926 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_74 : entry false policyL604k17h17 17 17 61144 56587 4 639255512308 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_75 : entry false policyL604k17h17 17 17 56587 49470 4 658577482818 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_76 : entry false policyL604k17h17 17 17 49470 38233 4 689159429748 49139 61423 = true := by
  decide +kernel

private theorem partL604k17h17_77 : entry false policyL604k17h17 17 17 38233 19860 4 738505318074 49139 61423 = true := by
  decide +kernel

private theorem chainL604k17h17_78 : ChainAt false policyL604k17h17 17 17 19860 49139 61423 :=
  ChainAt.close (by decide +kernel : min 61423 (Maple.exteriorCost 19860) < 49139)

private theorem partL604k17h17_79 : entry false policyL604k17h17 17 17 69696 68471 5 925635 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_80 : entry false policyL604k17h17 17 17 68471 67530 5 913279 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_81 : entry false policyL604k17h17 17 17 67530 66727 5 903653 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_82 : entry false policyL604k17h17 17 17 66727 66012 4 569703465044 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_83 : entry false policyL604k17h17 17 17 66012 64891 4 572665460532 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_84 : entry false policyL604k17h17 17 17 64891 63148 4 577317453316 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_85 : entry false policyL604k17h17 17 17 63148 60452 4 584571441732 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_86 : entry false policyL604k17h17 17 17 60452 56219 4 595849422876 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_87 : entry false policyL604k17h17 17 17 56219 49620 4 613689390592 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_88 : entry false policyL604k17h17 17 17 49620 39081 4 641843331784 61423 73708 = true := by
  decide +kernel

private theorem partL604k17h17_89 : entry false policyL604k17h17 17 17 39081 21468 4 687713200078 61423 73708 = true := by
  decide +kernel

private theorem chainL604k17h17_90 : ChainAt false policyL604k17h17 17 17 21468 61423 73708 :=
  ChainAt.close (by decide +kernel : min 73708 (Maple.exteriorCost 21468) < 61423)

private theorem chainL604k17h17_89 : ChainAt false policyL604k17h17 17 17 39081 61423 73708 :=
  ChainAt.cons partL604k17h17_89 (chainL604k17h17_90)

private theorem chainL604k17h17_67 : ChainAt false policyL604k17h17 17 17 69696 49139 73708 :=
  ChainAt.split (mid:=61423) (ChainAt.cons partL604k17h17_68 (ChainAt.cons partL604k17h17_69 (ChainAt.cons partL604k17h17_70 (ChainAt.cons partL604k17h17_71 (ChainAt.cons partL604k17h17_72 (ChainAt.cons partL604k17h17_73 (ChainAt.cons partL604k17h17_74 (ChainAt.cons partL604k17h17_75 (ChainAt.cons partL604k17h17_76 (ChainAt.cons partL604k17h17_77 (chainL604k17h17_78))))))))))) (ChainAt.cons partL604k17h17_79 (ChainAt.cons partL604k17h17_80 (ChainAt.cons partL604k17h17_81 (ChainAt.cons partL604k17h17_82 (ChainAt.cons partL604k17h17_83 (ChainAt.cons partL604k17h17_84 (ChainAt.cons partL604k17h17_85 (ChainAt.cons partL604k17h17_86 (ChainAt.cons partL604k17h17_87 (ChainAt.cons partL604k17h17_88 (chainL604k17h17_89)))))))))))

private theorem chainL604k17h17_64 : ChainAt false policyL604k17h17 17 17 71415 49139 73708 :=
  ChainAt.cons partL604k17h17_64 (ChainAt.cons partL604k17h17_65 (ChainAt.cons partL604k17h17_66 (chainL604k17h17_67)))

private theorem partL604k17h17_91 : entry false policyL604k17h17 17 17 73070 71323 4 926291 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_92 : entry false policyL604k17h17 17 17 71323 70266 4 908051 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_93 : entry false policyL604k17h17 17 17 70266 69504 5 896799 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_94 : entry false policyL604k17h17 17 17 69504 68903 5 888581 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_95 : entry false policyL604k17h17 17 17 68903 68435 5 882033 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_96 : entry false policyL604k17h17 17 17 68435 68059 5 876895 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_97 : entry false policyL604k17h17 17 17 68059 67735 5 872739 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_98 : entry false policyL604k17h17 17 17 67735 67480 5 869139 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_99 : entry false policyL604k17h17 17 17 67480 67129 5 866293 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_100 : entry false policyL604k17h17 17 17 67129 66834 5 862357 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_101 : entry false policyL604k17h17 17 17 66834 66585 5 859033 73708 98278 = true := by
  decide +kernel

private theorem partL604k17h17_103 : entry false policyL604k17h17 17 17 66585 65284 5 856213 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_104 : entry false policyL604k17h17 17 17 65284 64222 5 841299 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_105 : entry false policyL604k17h17 17 17 64222 62747 4 534145363024 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_106 : entry false policyL604k17h17 17 17 62747 60472 4 540249351492 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_107 : entry false policyL604k17h17 17 17 60472 56837 4 549703332784 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_108 : entry false policyL604k17h17 17 17 56837 51101 4 564905300176 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_109 : entry false policyL604k17h17 17 17 51101 41842 4 589145239754 73708 85993 = true := by
  decide +kernel

private theorem partL604k17h17_110 : entry false policyL604k17h17 17 17 41842 25646 4 469580 73708 85993 = true := by
  decide +kernel

private theorem chainL604k17h17_111 : ChainAt false policyL604k17h17 17 17 25646 73708 85993 :=
  ChainAt.close (by decide +kernel : min 85993 (Maple.exteriorCost 25646) < 73708)

private theorem chainL604k17h17_106 : ChainAt false policyL604k17h17 17 17 62747 73708 85993 :=
  ChainAt.cons partL604k17h17_106 (ChainAt.cons partL604k17h17_107 (ChainAt.cons partL604k17h17_108 (ChainAt.cons partL604k17h17_109 (ChainAt.cons partL604k17h17_110 (chainL604k17h17_111)))))

private theorem partL604k17h17_112 : entry false policyL604k17h17 17 17 66585 64380 5 813459 85993 98278 = true := by
  decide +kernel

private theorem partL604k17h17_113 : entry false policyL604k17h17 17 17 64380 62408 5 785183 85993 98278 = true := by
  decide +kernel

private theorem partL604k17h17_114 : entry false policyL604k17h17 17 17 62408 60359 4 495913254644 85993 98278 = true := by
  decide +kernel

private theorem partL604k17h17_115 : entry false policyL604k17h17 17 17 60359 57021 4 504375234288 85993 98278 = true := by
  decide +kernel

private theorem partL604k17h17_116 : entry false policyL604k17h17 17 17 57021 51678 4 518239197690 85993 98278 = true := by
  decide +kernel

private theorem partL604k17h17_117 : entry false policyL604k17h17 17 17 51678 42743 4 540643126606 85993 98278 = true := by
  decide +kernel

private theorem partL604k17h17_118 : entry false policyL604k17h17 17 17 42743 23220 4 578710913966 85993 98278 = true := by
  decide +kernel

private theorem chainL604k17h17_119 : ChainAt false policyL604k17h17 17 17 23220 85993 98278 :=
  ChainAt.close (by decide +kernel : min 98278 (Maple.exteriorCost 23220) < 85993)

private theorem chainL604k17h17_115 : ChainAt false policyL604k17h17 17 17 60359 85993 98278 :=
  ChainAt.cons partL604k17h17_115 (ChainAt.cons partL604k17h17_116 (ChainAt.cons partL604k17h17_117 (ChainAt.cons partL604k17h17_118 (chainL604k17h17_119))))

private theorem chainL604k17h17_102 : ChainAt false policyL604k17h17 17 17 66585 73708 98278 :=
  ChainAt.split (mid:=85993) (ChainAt.cons partL604k17h17_103 (ChainAt.cons partL604k17h17_104 (ChainAt.cons partL604k17h17_105 (chainL604k17h17_106)))) (ChainAt.cons partL604k17h17_112 (ChainAt.cons partL604k17h17_113 (ChainAt.cons partL604k17h17_114 (chainL604k17h17_115))))

private theorem chainL604k17h17_92 : ChainAt false policyL604k17h17 17 17 71323 73708 98278 :=
  ChainAt.cons partL604k17h17_92 (ChainAt.cons partL604k17h17_93 (ChainAt.cons partL604k17h17_94 (ChainAt.cons partL604k17h17_95 (ChainAt.cons partL604k17h17_96 (ChainAt.cons partL604k17h17_97 (ChainAt.cons partL604k17h17_98 (ChainAt.cons partL604k17h17_99 (ChainAt.cons partL604k17h17_100 (ChainAt.cons partL604k17h17_101 (chainL604k17h17_102))))))))))

private theorem chainL604k17h17_62 : ChainAt false policyL604k17h17 17 17 73070 49139 98278 :=
  ChainAt.split (mid:=73708) (ChainAt.cons partL604k17h17_63 (chainL604k17h17_64)) (ChainAt.cons partL604k17h17_91 (chainL604k17h17_92))

private theorem chainL604k17h17_20 : ChainAt false policyL604k17h17 17 17 77363 0 98278 :=
  ChainAt.split (mid:=49139) (ChainAt.cons partL604k17h17_21 (ChainAt.cons partL604k17h17_22 (ChainAt.cons partL604k17h17_23 (ChainAt.cons partL604k17h17_24 (ChainAt.cons partL604k17h17_25 (chainL604k17h17_26)))))) (ChainAt.cons partL604k17h17_58 (ChainAt.cons partL604k17h17_59 (ChainAt.cons partL604k17h17_60 (ChainAt.cons partL604k17h17_61 (chainL604k17h17_62)))))

private theorem partL604k17h17_120 : entry false policyL604k17h17 17 17 88619 84362 4 1018795 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_121 : entry false policyL604k17h17 17 17 84362 81286 4 976085 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_122 : entry false policyL604k17h17 17 17 81286 78923 4 943699 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_123 : entry false policyL604k17h17 17 17 78923 77155 4 917827 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_124 : entry false policyL604k17h17 17 17 77155 75850 4 897843 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_125 : entry false policyL604k17h17 17 17 75850 74853 4 882717 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_126 : entry false policyL604k17h17 17 17 74853 74125 4 870931 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_127 : entry false policyL604k17h17 17 17 74125 73551 4 862193 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_128 : entry false policyL604k17h17 17 17 73551 73124 4 855221 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_129 : entry false policyL604k17h17 17 17 73124 72717 5 849987 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_130 : entry false policyL604k17h17 17 17 72717 72316 5 844957 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_131 : entry false policyL604k17h17 17 17 72316 71922 5 839963 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_132 : entry false policyL604k17h17 17 17 71922 71530 5 835019 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_133 : entry false policyL604k17h17 17 17 71530 70991 5 830061 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_134 : entry false policyL604k17h17 17 17 70991 70447 5 823179 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_135 : entry false policyL604k17h17 17 17 70447 69894 5 816155 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_136 : entry false policyL604k17h17 17 17 69894 69288 5 808931 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_137 : entry false policyL604k17h17 17 17 69288 68690 5 800915 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_138 : entry false policyL604k17h17 17 17 68690 68105 5 792901 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_139 : entry false policyL604k17h17 17 17 68105 67451 5 784953 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_140 : entry false policyL604k17h17 17 17 67451 66451 5 775939 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_141 : entry false policyL604k17h17 17 17 66451 65388 5 761875 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_142 : entry false policyL604k17h17 17 17 65388 64132 5 746527 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_143 : entry false policyL604k17h17 17 17 64132 62763 5 727821 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_144 : entry false policyL604k17h17 17 17 62763 61135 5 706643 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_145 : entry false policyL604k17h17 17 17 61135 59248 5 680245 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_146 : entry false policyL604k17h17 17 17 59248 56801 5 647705 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_147 : entry false policyL604k17h17 17 17 56801 53570 4 601596 98278 1000000 = true := by
  decide +kernel

private theorem partL604k17h17_148 : entry false policyL604k17h17 17 17 53570 46361 4 486951017970 98278 1000000 = true := by
  decide +kernel

private theorem chainL604k17h17_149 : ChainAt false policyL604k17h17 17 17 46361 98278 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46361) < 98278)

private theorem chainL604k17h17_146 : ChainAt false policyL604k17h17 17 17 59248 98278 1000000 :=
  ChainAt.cons partL604k17h17_146 (ChainAt.cons partL604k17h17_147 (ChainAt.cons partL604k17h17_148 (chainL604k17h17_149)))

private theorem chainL604k17h17_132 : ChainAt false policyL604k17h17 17 17 71922 98278 1000000 :=
  ChainAt.cons partL604k17h17_132 (ChainAt.cons partL604k17h17_133 (ChainAt.cons partL604k17h17_134 (ChainAt.cons partL604k17h17_135 (ChainAt.cons partL604k17h17_136 (ChainAt.cons partL604k17h17_137 (ChainAt.cons partL604k17h17_138 (ChainAt.cons partL604k17h17_139 (ChainAt.cons partL604k17h17_140 (ChainAt.cons partL604k17h17_141 (ChainAt.cons partL604k17h17_142 (ChainAt.cons partL604k17h17_143 (ChainAt.cons partL604k17h17_144 (ChainAt.cons partL604k17h17_145 (chainL604k17h17_146))))))))))))))

private theorem chainL604k17h17_14 : ChainAt false policyL604k17h17 17 17 88619 0 1000000 :=
  ChainAt.split (mid:=98278) (ChainAt.cons partL604k17h17_15 (ChainAt.cons partL604k17h17_16 (ChainAt.cons partL604k17h17_17 (ChainAt.cons partL604k17h17_18 (ChainAt.cons partL604k17h17_19 (chainL604k17h17_20)))))) (ChainAt.cons partL604k17h17_120 (ChainAt.cons partL604k17h17_121 (ChainAt.cons partL604k17h17_122 (ChainAt.cons partL604k17h17_123 (ChainAt.cons partL604k17h17_124 (ChainAt.cons partL604k17h17_125 (ChainAt.cons partL604k17h17_126 (ChainAt.cons partL604k17h17_127 (ChainAt.cons partL604k17h17_128 (ChainAt.cons partL604k17h17_129 (ChainAt.cons partL604k17h17_130 (ChainAt.cons partL604k17h17_131 (chainL604k17h17_132)))))))))))))

private theorem chainL604k17h17_13 : ChainAt false policyL604k17h17 17 17 88843 0 1000000 :=
  ChainAt.cons partL604k17h17_13 (chainL604k17h17_14)

private theorem coverL604k17h17 : Covers false policyL604k17h17 17 17 :=
  ChainAt.cons partL604k17h17_0 (ChainAt.cons partL604k17h17_1 (ChainAt.cons partL604k17h17_2 (ChainAt.cons partL604k17h17_3 (ChainAt.cons partL604k17h17_4 (ChainAt.cons partL604k17h17_5 (ChainAt.cons partL604k17h17_6 (ChainAt.cons partL604k17h17_7 (ChainAt.cons partL604k17h17_8 (ChainAt.cons partL604k17h17_9 (ChainAt.cons partL604k17h17_10 (ChainAt.cons partL604k17h17_11 (ChainAt.cons partL604k17h17_12 (chainL604k17h17_13)))))))))))))

theorem rangeL604k17h17 : Section 604 617 17 17 :=
  section_of (p:=9799) (u:=101549) (P:=39827) coverL604k17h17 tollL604k17h17 gainL604k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
