module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 697 to 702, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP697k19h19 : Mid.Policy := ⟨697, 702, 8, 5, 9487, 98659, false⟩

private theorem gainP697k19h19 : WorstPoint.Gram.checkGain false 19 40749 697 6 = true := by
  decide +kernel

private theorem tollP697k19h19 : WorstPoint.hitToll policyP697k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP697k19h19_0 : entry false policyP697k19h19 19 19 254000 148173 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_1 : entry false policyP697k19h19 19 19 148173 125003 4 1542931 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_2 : entry false policyP697k19h19 19 19 125003 115657 5 1417433 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_3 : entry false policyP697k19h19 19 19 115657 103531 5 1363537 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_4 : entry false policyP697k19h19 19 19 103531 95525 5 1290251 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_5 : entry false policyP697k19h19 19 19 95525 90433 5 1239487 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_6 : entry false policyP697k19h19 19 19 90433 87148 5 1206085 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_7 : entry false policyP697k19h19 19 19 87148 84892 5 1184035 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_8 : entry false policyP697k19h19 19 19 84892 83627 5 1168651 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_9 : entry false policyP697k19h19 19 19 83627 82702 5 1159935 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_10 : entry false policyP697k19h19 19 19 82702 82112 5 1153521 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_11 : entry false policyP697k19h19 19 19 82112 81784 5 1149409 0 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_13 : entry false policyP697k19h19 19 19 81784 76930 5 1147119 0 89859 = true := by
  decide +kernel

private theorem partP697k19h19_14 : entry false policyP697k19h19 19 19 76930 74476 5 1112653 0 89859 = true := by
  decide +kernel

private theorem partP697k19h19_15 : entry false policyP697k19h19 19 19 74476 73024 5 1094813 0 89859 = true := by
  decide +kernel

private theorem partP697k19h19_16 : entry false policyP697k19h19 19 19 73024 72150 5 1084121 0 89859 = true := by
  decide +kernel

private theorem partP697k19h19_17 : entry false policyP697k19h19 19 19 72150 71692 5 1077633 0 89859 = true := by
  decide +kernel

private theorem partP697k19h19_18 : entry false policyP697k19h19 19 19 71692 71442 5 1074217 0 89859 = true := by
  decide +kernel

private theorem partP697k19h19_20 : entry false policyP697k19h19 19 19 71442 68830 5 1072347 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_21 : entry false policyP697k19h19 19 19 68830 67269 4 1052620 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_22 : entry false policyP697k19h19 19 19 67269 64805 4 1040652 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_23 : entry false policyP697k19h19 19 19 64805 60865 4 1021474 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_24 : entry false policyP697k19h19 19 19 60865 54505 4 990034 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_25 : entry false policyP697k19h19 19 19 54505 44142 4 937054 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_26 : entry false policyP697k19h19 19 19 44142 27000 4 843600 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_27 : entry false policyP697k19h19 19 19 27000 0 4 660468 0 44929 = true := by
  decide +kernel

private theorem partP697k19h19_28 : entry false policyP697k19h19 19 19 71442 70730 5 1072347 44929 89859 = true := by
  decide +kernel

private theorem partP697k19h19_29 : entry false policyP697k19h19 19 19 70730 70187 5 1067007 44929 89859 = true := by
  decide +kernel

private theorem partP697k19h19_30 : entry false policyP697k19h19 19 19 70187 69906 5 1062915 44929 89859 = true := by
  decide +kernel

private theorem partP697k19h19_32 : entry false policyP697k19h19 19 19 69906 68271 5 1060791 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_33 : entry false policyP697k19h19 19 19 68271 67094 4 1048350 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_34 : entry false policyP697k19h19 19 19 67094 65258 4 1039302 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_35 : entry false policyP697k19h19 19 19 65258 62315 4 1025026 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_36 : entry false policyP697k19h19 19 19 62315 57658 4 1001720 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_37 : entry false policyP697k19h19 19 19 57658 50172 4 963684 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_38 : entry false policyP697k19h19 19 19 50172 38051 4 899166 44929 67394 = true := by
  decide +kernel

private theorem partP697k19h19_39 : entry false policyP697k19h19 19 19 38051 17573 4 783468 44929 67394 = true := by
  decide +kernel

private theorem chainP697k19h19_40 : ChainAt false policyP697k19h19 19 19 17573 44929 67394 :=
  ChainAt.close (by decide +kernel : min 67394 (Maple.exteriorCost 17573) < 44929)

private theorem chainP697k19h19_35 : ChainAt false policyP697k19h19 19 19 65258 44929 67394 :=
  ChainAt.cons partP697k19h19_35 (ChainAt.cons partP697k19h19_36 (ChainAt.cons partP697k19h19_37 (ChainAt.cons partP697k19h19_38 (ChainAt.cons partP697k19h19_39 (chainP697k19h19_40)))))

private theorem partP697k19h19_41 : entry false policyP697k19h19 19 19 69906 68917 5 1060791 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_42 : entry false policyP697k19h19 19 19 68917 68304 5 1053283 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_43 : entry false policyP697k19h19 19 19 68304 67877 5 1048603 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_44 : entry false policyP697k19h19 19 19 67877 67333 4 1045330 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_45 : entry false policyP697k19h19 19 19 67333 66490 4 1041146 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_46 : entry false policyP697k19h19 19 19 66490 65177 4 1034628 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_47 : entry false policyP697k19h19 19 19 65177 63066 4 1024392 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_48 : entry false policyP697k19h19 19 19 63066 59731 4 1007718 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_49 : entry false policyP697k19h19 19 19 59731 54451 4 980798 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_50 : entry false policyP697k19h19 19 19 54451 45933 4 936590 67394 89859 = true := by
  decide +kernel

private theorem partP697k19h19_51 : entry false policyP697k19h19 19 19 45933 31832 4 860480 67394 89859 = true := by
  decide +kernel

private theorem chainP697k19h19_52 : ChainAt false policyP697k19h19 19 19 31832 67394 89859 :=
  ChainAt.close (by decide +kernel : min 89859 (Maple.exteriorCost 31832) < 67394)

private theorem chainP697k19h19_44 : ChainAt false policyP697k19h19 19 19 67877 67394 89859 :=
  ChainAt.cons partP697k19h19_44 (ChainAt.cons partP697k19h19_45 (ChainAt.cons partP697k19h19_46 (ChainAt.cons partP697k19h19_47 (ChainAt.cons partP697k19h19_48 (ChainAt.cons partP697k19h19_49 (ChainAt.cons partP697k19h19_50 (ChainAt.cons partP697k19h19_51 (chainP697k19h19_52))))))))

private theorem chainP697k19h19_31 : ChainAt false policyP697k19h19 19 19 69906 44929 89859 :=
  ChainAt.split (mid:=67394) (ChainAt.cons partP697k19h19_32 (ChainAt.cons partP697k19h19_33 (ChainAt.cons partP697k19h19_34 (chainP697k19h19_35)))) (ChainAt.cons partP697k19h19_41 (ChainAt.cons partP697k19h19_42 (ChainAt.cons partP697k19h19_43 (chainP697k19h19_44))))

private theorem chainP697k19h19_19 : ChainAt false policyP697k19h19 19 19 71442 0 89859 :=
  ChainAt.split (mid:=44929) (ChainAt.cons partP697k19h19_20 (ChainAt.cons partP697k19h19_21 (ChainAt.cons partP697k19h19_22 (ChainAt.cons partP697k19h19_23 (ChainAt.cons partP697k19h19_24 (ChainAt.cons partP697k19h19_25 (ChainAt.cons partP697k19h19_26 (ChainAt.endAt partP697k19h19_27)))))))) (ChainAt.cons partP697k19h19_28 (ChainAt.cons partP697k19h19_29 (ChainAt.cons partP697k19h19_30 (chainP697k19h19_31))))

private theorem chainP697k19h19_13 : ChainAt false policyP697k19h19 19 19 81784 0 89859 :=
  ChainAt.cons partP697k19h19_13 (ChainAt.cons partP697k19h19_14 (ChainAt.cons partP697k19h19_15 (ChainAt.cons partP697k19h19_16 (ChainAt.cons partP697k19h19_17 (ChainAt.cons partP697k19h19_18 (chainP697k19h19_19))))))

private theorem partP697k19h19_53 : entry false policyP697k19h19 19 19 81784 80378 5 1147119 89859 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_54 : entry false policyP697k19h19 19 19 80378 79352 5 1137243 89859 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_55 : entry false policyP697k19h19 19 19 79352 78739 5 1129981 89859 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_56 : entry false policyP697k19h19 19 19 78739 78366 5 1125621 89859 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_57 : entry false policyP697k19h19 19 19 78366 78140 5 1122959 89859 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_58 : entry false policyP697k19h19 19 19 78140 77878 5 1121343 89859 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_60 : entry false policyP697k19h19 19 19 77878 75646 5 1119467 89859 130054 = true := by
  decide +kernel

private theorem partP697k19h19_61 : entry false policyP697k19h19 19 19 75646 74269 5 1103355 89859 130054 = true := by
  decide +kernel

private theorem partP697k19h19_62 : entry false policyP697k19h19 19 19 74269 73418 5 1093295 89859 130054 = true := by
  decide +kernel

private theorem partP697k19h19_63 : entry false policyP697k19h19 19 19 73418 72906 5 1087033 89859 130054 = true := by
  decide +kernel

private theorem partP697k19h19_64 : entry false policyP697k19h19 19 19 72906 72509 5 1083247 89859 130054 = true := by
  decide +kernel

private theorem partP697k19h19_65 : entry false policyP697k19h19 19 19 72509 72286 5 1080301 89859 130054 = true := by
  decide +kernel

private theorem partP697k19h19_67 : entry false policyP697k19h19 19 19 72286 70735 5 1078645 89859 109956 = true := by
  decide +kernel

private theorem partP697k19h19_68 : entry false policyP697k19h19 19 19 70735 69629 5 1067045 89859 109956 = true := by
  decide +kernel

private theorem partP697k19h19_69 : entry false policyP697k19h19 19 19 69629 68993 5 1058695 89859 109956 = true := by
  decide +kernel

private theorem partP697k19h19_70 : entry false policyP697k19h19 19 19 68993 68544 5 1053863 89859 109956 = true := by
  decide +kernel

private theorem partP697k19h19_71 : entry false policyP697k19h19 19 19 68544 68129 5 1050439 89859 109956 = true := by
  decide +kernel

private theorem partP697k19h19_72 : entry false policyP697k19h19 19 19 68129 67886 5 1047263 89859 109956 = true := by
  decide +kernel

private theorem partP697k19h19_74 : entry false policyP697k19h19 19 19 67886 66940 5 1045399 89859 99907 = true := by
  decide +kernel

private theorem partP697k19h19_75 : entry false policyP697k19h19 19 19 66940 65621 4 1038112 89859 99907 = true := by
  decide +kernel

private theorem partP697k19h19_76 : entry false policyP697k19h19 19 19 65621 63516 4 1027864 89859 99907 = true := by
  decide +kernel

private theorem partP697k19h19_77 : entry false policyP697k19h19 19 19 63516 60093 4 1011296 89859 99907 = true := by
  decide +kernel

private theorem partP697k19h19_78 : entry false policyP697k19h19 19 19 60093 54646 4 983756 89859 99907 = true := by
  decide +kernel

private theorem partP697k19h19_79 : entry false policyP697k19h19 19 19 54646 45704 4 938260 89859 99907 = true := by
  decide +kernel

private theorem partP697k19h19_80 : entry false policyP697k19h19 19 19 45704 29460 4 858340 89859 99907 = true := by
  decide +kernel

private theorem chainP697k19h19_81 : ChainAt false policyP697k19h19 19 19 29460 89859 99907 :=
  ChainAt.close (by decide +kernel : min 99907 (Maple.exteriorCost 29460) < 89859)

private theorem partP697k19h19_82 : entry false policyP697k19h19 19 19 67886 66898 5 1045399 99907 109956 = true := by
  decide +kernel

private theorem partP697k19h19_83 : entry false policyP697k19h19 19 19 66898 65736 4 1037786 99907 109956 = true := by
  decide +kernel

private theorem partP697k19h19_84 : entry false policyP697k19h19 19 19 65736 63872 4 1028762 99907 109956 = true := by
  decide +kernel

private theorem partP697k19h19_85 : entry false policyP697k19h19 19 19 63872 60854 4 1014118 99907 109956 = true := by
  decide +kernel

private theorem partP697k19h19_86 : entry false policyP697k19h19 19 19 60854 55973 4 989946 99907 109956 = true := by
  decide +kernel

private theorem partP697k19h19_87 : entry false policyP697k19h19 19 19 55973 47821 4 949546 99907 109956 = true := by
  decide +kernel

private theorem partP697k19h19_88 : entry false policyP697k19h19 19 19 47821 32100 4 877922 99907 109956 = true := by
  decide +kernel

private theorem chainP697k19h19_89 : ChainAt false policyP697k19h19 19 19 32100 99907 109956 :=
  ChainAt.close (by decide +kernel : min 109956 (Maple.exteriorCost 32100) < 99907)

private theorem chainP697k19h19_73 : ChainAt false policyP697k19h19 19 19 67886 89859 109956 :=
  ChainAt.split (mid:=99907) (ChainAt.cons partP697k19h19_74 (ChainAt.cons partP697k19h19_75 (ChainAt.cons partP697k19h19_76 (ChainAt.cons partP697k19h19_77 (ChainAt.cons partP697k19h19_78 (ChainAt.cons partP697k19h19_79 (ChainAt.cons partP697k19h19_80 (chainP697k19h19_81)))))))) (ChainAt.cons partP697k19h19_82 (ChainAt.cons partP697k19h19_83 (ChainAt.cons partP697k19h19_84 (ChainAt.cons partP697k19h19_85 (ChainAt.cons partP697k19h19_86 (ChainAt.cons partP697k19h19_87 (ChainAt.cons partP697k19h19_88 (chainP697k19h19_89))))))))

private theorem chainP697k19h19_67 : ChainAt false policyP697k19h19 19 19 72286 89859 109956 :=
  ChainAt.cons partP697k19h19_67 (ChainAt.cons partP697k19h19_68 (ChainAt.cons partP697k19h19_69 (ChainAt.cons partP697k19h19_70 (ChainAt.cons partP697k19h19_71 (ChainAt.cons partP697k19h19_72 (chainP697k19h19_73))))))

private theorem partP697k19h19_90 : entry false policyP697k19h19 19 19 72286 70906 5 1078645 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_91 : entry false policyP697k19h19 19 19 70906 69736 5 1068329 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_92 : entry false policyP697k19h19 19 19 69736 69025 5 1059505 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_93 : entry false policyP697k19h19 19 19 69025 68536 5 1054107 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_94 : entry false policyP697k19h19 19 19 68536 67962 5 1050377 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_95 : entry false policyP697k19h19 19 19 67962 67591 5 1045983 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_96 : entry false policyP697k19h19 19 19 67591 67340 5 1043133 109956 130054 = true := by
  decide +kernel

private theorem partP697k19h19_98 : entry false policyP697k19h19 19 19 67340 66392 5 1041201 109956 120005 = true := by
  decide +kernel

private theorem partP697k19h19_99 : entry false policyP697k19h19 19 19 66392 65029 4 1033866 109956 120005 = true := by
  decide +kernel

private theorem partP697k19h19_100 : entry false policyP697k19h19 19 19 65029 62765 4 1023232 109956 120005 = true := by
  decide +kernel

private theorem partP697k19h19_101 : entry false policyP697k19h19 19 19 62765 59045 4 1005318 109956 120005 = true := by
  decide +kernel

private theorem partP697k19h19_102 : entry false policyP697k19h19 19 19 59045 52796 4 975168 109956 120005 = true := by
  decide +kernel

private theorem partP697k19h19_103 : entry false policyP697k19h19 19 19 52796 40524 4 922296 109956 120005 = true := by
  decide +kernel

private theorem chainP697k19h19_104 : ChainAt false policyP697k19h19 19 19 40524 109956 120005 :=
  ChainAt.close (by decide +kernel : min 120005 (Maple.exteriorCost 40524) < 109956)

private theorem partP697k19h19_105 : entry false policyP697k19h19 19 19 67340 66008 5 1041201 120005 130054 = true := by
  decide +kernel

private theorem partP697k19h19_106 : entry false policyP697k19h19 19 19 66008 64265 4 1030882 120005 130054 = true := by
  decide +kernel

private theorem partP697k19h19_107 : entry false policyP697k19h19 19 19 64265 61346 4 1017222 120005 130054 = true := by
  decide +kernel

private theorem partP697k19h19_108 : entry false policyP697k19h19 19 19 61346 56382 4 993926 120005 130054 = true := by
  decide +kernel

private theorem chainP697k19h19_109 : ChainAt false policyP697k19h19 19 19 56382 120005 130054 :=
  ChainAt.close (by decide +kernel : min 130054 (Maple.exteriorCost 56382) < 120005)

private theorem chainP697k19h19_97 : ChainAt false policyP697k19h19 19 19 67340 109956 130054 :=
  ChainAt.split (mid:=120005) (ChainAt.cons partP697k19h19_98 (ChainAt.cons partP697k19h19_99 (ChainAt.cons partP697k19h19_100 (ChainAt.cons partP697k19h19_101 (ChainAt.cons partP697k19h19_102 (ChainAt.cons partP697k19h19_103 (chainP697k19h19_104))))))) (ChainAt.cons partP697k19h19_105 (ChainAt.cons partP697k19h19_106 (ChainAt.cons partP697k19h19_107 (ChainAt.cons partP697k19h19_108 (chainP697k19h19_109)))))

private theorem chainP697k19h19_90 : ChainAt false policyP697k19h19 19 19 72286 109956 130054 :=
  ChainAt.cons partP697k19h19_90 (ChainAt.cons partP697k19h19_91 (ChainAt.cons partP697k19h19_92 (ChainAt.cons partP697k19h19_93 (ChainAt.cons partP697k19h19_94 (ChainAt.cons partP697k19h19_95 (ChainAt.cons partP697k19h19_96 (chainP697k19h19_97)))))))

private theorem chainP697k19h19_66 : ChainAt false policyP697k19h19 19 19 72286 89859 130054 :=
  ChainAt.split (mid:=109956) (chainP697k19h19_67) (chainP697k19h19_90)

private theorem partP697k19h19_110 : entry false policyP697k19h19 19 19 77878 75859 5 1119467 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_111 : entry false policyP697k19h19 19 19 75859 74119 5 1104903 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_112 : entry false policyP697k19h19 19 19 74119 72507 5 1092195 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_113 : entry false policyP697k19h19 19 19 72507 70984 5 1080287 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_114 : entry false policyP697k19h19 19 19 70984 69339 5 1068915 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_115 : entry false policyP697k19h19 19 19 69339 67917 5 1056493 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_116 : entry false policyP697k19h19 19 19 67917 66230 5 1045637 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_117 : entry false policyP697k19h19 19 19 66230 64473 5 1032609 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_118 : entry false policyP697k19h19 19 19 64473 61069 4 1018862 130054 1000000 = true := by
  decide +kernel

private theorem partP697k19h19_119 : entry false policyP697k19h19 19 19 61069 54279 5 991686 130054 1000000 = true := by
  decide +kernel

private theorem chainP697k19h19_120 : ChainAt false policyP697k19h19 19 19 54279 130054 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 54279) < 130054)

private theorem chainP697k19h19_117 : ChainAt false policyP697k19h19 19 19 66230 130054 1000000 :=
  ChainAt.cons partP697k19h19_117 (ChainAt.cons partP697k19h19_118 (ChainAt.cons partP697k19h19_119 (chainP697k19h19_120)))

private theorem chainP697k19h19_59 : ChainAt false policyP697k19h19 19 19 77878 89859 1000000 :=
  ChainAt.split (mid:=130054) (ChainAt.cons partP697k19h19_60 (ChainAt.cons partP697k19h19_61 (ChainAt.cons partP697k19h19_62 (ChainAt.cons partP697k19h19_63 (ChainAt.cons partP697k19h19_64 (ChainAt.cons partP697k19h19_65 (chainP697k19h19_66))))))) (ChainAt.cons partP697k19h19_110 (ChainAt.cons partP697k19h19_111 (ChainAt.cons partP697k19h19_112 (ChainAt.cons partP697k19h19_113 (ChainAt.cons partP697k19h19_114 (ChainAt.cons partP697k19h19_115 (ChainAt.cons partP697k19h19_116 (chainP697k19h19_117))))))))

private theorem chainP697k19h19_53 : ChainAt false policyP697k19h19 19 19 81784 89859 1000000 :=
  ChainAt.cons partP697k19h19_53 (ChainAt.cons partP697k19h19_54 (ChainAt.cons partP697k19h19_55 (ChainAt.cons partP697k19h19_56 (ChainAt.cons partP697k19h19_57 (ChainAt.cons partP697k19h19_58 (chainP697k19h19_59))))))

private theorem chainP697k19h19_12 : ChainAt false policyP697k19h19 19 19 81784 0 1000000 :=
  ChainAt.split (mid:=89859) (chainP697k19h19_13) (chainP697k19h19_53)

private theorem coverP697k19h19 : Covers false policyP697k19h19 19 19 :=
  ChainAt.cons partP697k19h19_0 (ChainAt.cons partP697k19h19_1 (ChainAt.cons partP697k19h19_2 (ChainAt.cons partP697k19h19_3 (ChainAt.cons partP697k19h19_4 (ChainAt.cons partP697k19h19_5 (ChainAt.cons partP697k19h19_6 (ChainAt.cons partP697k19h19_7 (ChainAt.cons partP697k19h19_8 (ChainAt.cons partP697k19h19_9 (ChainAt.cons partP697k19h19_10 (ChainAt.cons partP697k19h19_11 (chainP697k19h19_12))))))))))))

theorem rangeP697k19h19 : Section false 697 702 19 19 :=
  section_of (p:=9487) (u:=98659) (P:=40749) coverP697k19h19 tollP697k19h19 gainP697k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
