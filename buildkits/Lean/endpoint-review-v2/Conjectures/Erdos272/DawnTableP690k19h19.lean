module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 690 to 691, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP690k19h19 : Mid.Policy := ⟨690, 691, 8, 5, 9570, 98846, false⟩

private theorem gainP690k19h19 : WorstPoint.Gram.checkGain false 19 40708 690 2 = true := by
  decide +kernel

private theorem tollP690k19h19 : WorstPoint.hitToll policyP690k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP690k19h19_0 : entry false policyP690k19h19 19 19 254000 148151 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_1 : entry false policyP690k19h19 19 19 148151 125196 4 1542817 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_2 : entry false policyP690k19h19 19 19 125196 115898 5 1418523 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_3 : entry false policyP690k19h19 19 19 115898 104122 5 1364953 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_4 : entry false policyP690k19h19 19 19 104122 96357 5 1293919 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_5 : entry false policyP690k19h19 19 19 96357 91372 5 1244859 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_6 : entry false policyP690k19h19 19 19 91372 88226 5 1212315 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_7 : entry false policyP690k19h19 19 19 88226 86117 5 1191317 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_8 : entry false policyP690k19h19 19 19 86117 84918 5 1177029 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_9 : entry false policyP690k19h19 19 19 84918 84030 5 1168829 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_10 : entry false policyP690k19h19 19 19 84030 83488 5 1162719 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_11 : entry false policyP690k19h19 19 19 83488 83143 5 1158973 0 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_13 : entry false policyP690k19h19 19 19 83143 78251 5 1156583 0 91519 = true := by
  decide +kernel

private theorem partP690k19h19_14 : entry false policyP690k19h19 19 19 78251 75804 5 1122137 0 91519 = true := by
  decide +kernel

private theorem partP690k19h19_15 : entry false policyP690k19h19 19 19 75804 74409 5 1104503 0 91519 = true := by
  decide +kernel

private theorem partP690k19h19_16 : entry false policyP690k19h19 19 19 74409 73613 5 1094323 0 91519 = true := by
  decide +kernel

private theorem partP690k19h19_17 : entry false policyP690k19h19 19 19 73613 73232 5 1088471 0 91519 = true := by
  decide +kernel

private theorem partP690k19h19_18 : entry false policyP690k19h19 19 19 73232 72980 5 1085659 0 91519 = true := by
  decide +kernel

private theorem partP690k19h19_20 : entry false policyP690k19h19 19 19 72980 70328 5 1083795 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_21 : entry false policyP690k19h19 19 19 70328 68518 4 1063978 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_22 : entry false policyP690k19h19 19 19 68518 65663 4 1050238 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_23 : entry false policyP690k19h19 19 19 65663 61093 4 1028192 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_24 : entry false policyP690k19h19 19 19 61093 53856 4 991880 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_25 : entry false policyP690k19h19 19 19 53856 42137 4 931476 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_26 : entry false policyP690k19h19 19 19 42137 22927 4 824292 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_27 : entry false policyP690k19h19 19 19 22927 0 3 608868 0 45759 = true := by
  decide +kernel

private theorem partP690k19h19_28 : entry false policyP690k19h19 19 19 72980 72294 5 1083795 45759 91519 = true := by
  decide +kernel

private theorem partP690k19h19_29 : entry false policyP690k19h19 19 19 72294 71920 5 1078703 45759 91519 = true := by
  decide +kernel

private theorem partP690k19h19_30 : entry false policyP690k19h19 19 19 71920 71548 5 1075919 45759 91519 = true := by
  decide +kernel

private theorem partP690k19h19_32 : entry false policyP690k19h19 19 19 71548 69861 5 1073141 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_33 : entry false policyP690k19h19 19 19 69861 68507 4 1060450 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_34 : entry false policyP690k19h19 19 19 68507 66414 4 1050154 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_35 : entry false policyP690k19h19 19 19 66414 63141 4 1034038 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_36 : entry false policyP690k19h19 19 19 63141 57966 4 1008316 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_37 : entry false policyP690k19h19 19 19 57966 49755 4 966246 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_38 : entry false policyP690k19h19 19 19 49755 36563 4 895434 45759 68639 = true := by
  decide +kernel

private theorem partP690k19h19_39 : entry false policyP690k19h19 19 19 36563 14518 4 768060 45759 68639 = true := by
  decide +kernel

private theorem chainP690k19h19_40 : ChainAt false policyP690k19h19 19 19 14518 45759 68639 :=
  ChainAt.close (by decide +kernel : min 68639 (Maple.exteriorCost 14518) < 45759)

private theorem chainP690k19h19_35 : ChainAt false policyP690k19h19 19 19 66414 45759 68639 :=
  ChainAt.cons partP690k19h19_35 (ChainAt.cons partP690k19h19_36 (ChainAt.cons partP690k19h19_37 (ChainAt.cons partP690k19h19_38 (ChainAt.cons partP690k19h19_39 (chainP690k19h19_40)))))

private theorem partP690k19h19_41 : entry false policyP690k19h19 19 19 71548 70532 5 1073141 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_42 : entry false policyP690k19h19 19 19 70532 69990 5 1065517 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_43 : entry false policyP690k19h19 19 19 69990 69586 4 1061426 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_44 : entry false policyP690k19h19 19 19 69586 68970 4 1058368 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_45 : entry false policyP690k19h19 19 19 68970 68015 4 1053686 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_46 : entry false policyP690k19h19 19 19 68015 66553 4 1046388 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_47 : entry false policyP690k19h19 19 19 66553 64268 4 1035116 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_48 : entry false policyP690k19h19 19 19 64268 60666 4 1017246 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_49 : entry false policyP690k19h19 19 19 60666 55052 4 988420 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_50 : entry false policyP690k19h19 19 19 55052 46114 4 941728 68639 91519 = true := by
  decide +kernel

private theorem partP690k19h19_51 : entry false policyP690k19h19 19 19 46114 31480 4 862168 68639 91519 = true := by
  decide +kernel

private theorem chainP690k19h19_52 : ChainAt false policyP690k19h19 19 19 31480 68639 91519 :=
  ChainAt.close (by decide +kernel : min 91519 (Maple.exteriorCost 31480) < 68639)

private theorem chainP690k19h19_44 : ChainAt false policyP690k19h19 19 19 69586 68639 91519 :=
  ChainAt.cons partP690k19h19_44 (ChainAt.cons partP690k19h19_45 (ChainAt.cons partP690k19h19_46 (ChainAt.cons partP690k19h19_47 (ChainAt.cons partP690k19h19_48 (ChainAt.cons partP690k19h19_49 (ChainAt.cons partP690k19h19_50 (ChainAt.cons partP690k19h19_51 (chainP690k19h19_52))))))))

private theorem chainP690k19h19_31 : ChainAt false policyP690k19h19 19 19 71548 45759 91519 :=
  ChainAt.split (mid:=68639) (ChainAt.cons partP690k19h19_32 (ChainAt.cons partP690k19h19_33 (ChainAt.cons partP690k19h19_34 (chainP690k19h19_35)))) (ChainAt.cons partP690k19h19_41 (ChainAt.cons partP690k19h19_42 (ChainAt.cons partP690k19h19_43 (chainP690k19h19_44))))

private theorem chainP690k19h19_19 : ChainAt false policyP690k19h19 19 19 72980 0 91519 :=
  ChainAt.split (mid:=45759) (ChainAt.cons partP690k19h19_20 (ChainAt.cons partP690k19h19_21 (ChainAt.cons partP690k19h19_22 (ChainAt.cons partP690k19h19_23 (ChainAt.cons partP690k19h19_24 (ChainAt.cons partP690k19h19_25 (ChainAt.cons partP690k19h19_26 (ChainAt.endAt partP690k19h19_27)))))))) (ChainAt.cons partP690k19h19_28 (ChainAt.cons partP690k19h19_29 (ChainAt.cons partP690k19h19_30 (chainP690k19h19_31))))

private theorem chainP690k19h19_13 : ChainAt false policyP690k19h19 19 19 83143 0 91519 :=
  ChainAt.cons partP690k19h19_13 (ChainAt.cons partP690k19h19_14 (ChainAt.cons partP690k19h19_15 (ChainAt.cons partP690k19h19_16 (ChainAt.cons partP690k19h19_17 (ChainAt.cons partP690k19h19_18 (chainP690k19h19_19))))))

private theorem partP690k19h19_53 : entry false policyP690k19h19 19 19 83143 81797 5 1156583 91519 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_54 : entry false policyP690k19h19 19 19 81797 80837 5 1147209 91519 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_55 : entry false policyP690k19h19 19 19 80837 80274 5 1140475 91519 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_56 : entry false policyP690k19h19 19 19 80274 79915 5 1136509 91519 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_57 : entry false policyP690k19h19 19 19 79915 79669 5 1133971 91519 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_59 : entry false policyP690k19h19 19 19 79669 77394 5 1132229 91519 133048 = true := by
  decide +kernel

private theorem partP690k19h19_60 : entry false policyP690k19h19 19 19 77394 75973 5 1115993 91519 133048 = true := by
  decide +kernel

private theorem partP690k19h19_61 : entry false policyP690k19h19 19 19 75973 75151 5 1105731 91519 133048 = true := by
  decide +kernel

private theorem partP690k19h19_62 : entry false policyP690k19h19 19 19 75151 74664 5 1099749 91519 133048 = true := by
  decide +kernel

private theorem partP690k19h19_63 : entry false policyP690k19h19 19 19 74664 74419 5 1096191 91519 133048 = true := by
  decide +kernel

private theorem partP690k19h19_64 : entry false policyP690k19h19 19 19 74419 74115 5 1094395 91519 133048 = true := by
  decide +kernel

private theorem partP690k19h19_66 : entry false policyP690k19h19 19 19 74115 72535 5 1092165 91519 112283 = true := by
  decide +kernel

private theorem partP690k19h19_67 : entry false policyP690k19h19 19 19 72535 71532 5 1080495 91519 112283 = true := by
  decide +kernel

private theorem partP690k19h19_68 : entry false policyP690k19h19 19 19 71532 70827 5 1073021 91519 112283 = true := by
  decide +kernel

private theorem partP690k19h19_69 : entry false policyP690k19h19 19 19 70827 70441 5 1067735 91519 112283 = true := by
  decide +kernel

private theorem partP690k19h19_70 : entry false policyP690k19h19 19 19 70441 70181 5 1064831 91519 112283 = true := by
  decide +kernel

private theorem partP690k19h19_72 : entry false policyP690k19h19 19 19 70181 69117 5 1062869 91519 101901 = true := by
  decide +kernel

private theorem partP690k19h19_73 : entry false policyP690k19h19 19 19 69117 68048 4 1054806 91519 101901 = true := by
  decide +kernel

private theorem partP690k19h19_74 : entry false policyP690k19h19 19 19 68048 66393 4 1046642 91519 101901 = true := by
  decide +kernel

private theorem partP690k19h19_75 : entry false policyP690k19h19 19 19 66393 63791 4 1033874 91519 101901 = true := by
  decide +kernel

private theorem partP690k19h19_76 : entry false policyP690k19h19 19 19 63791 59638 4 1013476 91519 101901 = true := by
  decide +kernel

private theorem partP690k19h19_77 : entry false policyP690k19h19 19 19 59638 53022 4 980036 91519 101901 = true := by
  decide +kernel

private theorem partP690k19h19_78 : entry false policyP690k19h19 19 19 53022 42127 4 924262 91519 101901 = true := by
  decide +kernel

private theorem chainP690k19h19_79 : ChainAt false policyP690k19h19 19 19 42127 91519 101901 :=
  ChainAt.close (by decide +kernel : min 101901 (Maple.exteriorCost 42127) < 91519)

private theorem partP690k19h19_80 : entry false policyP690k19h19 19 19 70181 69150 5 1062869 101901 112283 = true := by
  decide +kernel

private theorem partP690k19h19_81 : entry false policyP690k19h19 19 19 69150 68304 4 1055056 101901 112283 = true := by
  decide +kernel

private theorem partP690k19h19_82 : entry false policyP690k19h19 19 19 68304 66994 4 1048602 101901 112283 = true := by
  decide +kernel

private theorem partP690k19h19_83 : entry false policyP690k19h19 19 19 66994 64913 4 1038528 101901 112283 = true := by
  decide +kernel

private theorem partP690k19h19_84 : entry false policyP690k19h19 19 19 64913 61601 4 1022322 101901 112283 = true := by
  decide +kernel

private theorem partP690k19h19_85 : entry false policyP690k19h19 19 19 61601 56326 4 995982 101901 112283 = true := by
  decide +kernel

private theorem partP690k19h19_86 : entry false policyP690k19h19 19 19 56326 47591 4 952524 101901 112283 = true := by
  decide +kernel

private theorem chainP690k19h19_87 : ChainAt false policyP690k19h19 19 19 47591 101901 112283 :=
  ChainAt.close (by decide +kernel : min 112283 (Maple.exteriorCost 47591) < 101901)

private theorem chainP690k19h19_71 : ChainAt false policyP690k19h19 19 19 70181 91519 112283 :=
  ChainAt.split (mid:=101901) (ChainAt.cons partP690k19h19_72 (ChainAt.cons partP690k19h19_73 (ChainAt.cons partP690k19h19_74 (ChainAt.cons partP690k19h19_75 (ChainAt.cons partP690k19h19_76 (ChainAt.cons partP690k19h19_77 (ChainAt.cons partP690k19h19_78 (chainP690k19h19_79)))))))) (ChainAt.cons partP690k19h19_80 (ChainAt.cons partP690k19h19_81 (ChainAt.cons partP690k19h19_82 (ChainAt.cons partP690k19h19_83 (ChainAt.cons partP690k19h19_84 (ChainAt.cons partP690k19h19_85 (ChainAt.cons partP690k19h19_86 (chainP690k19h19_87))))))))

private theorem chainP690k19h19_67 : ChainAt false policyP690k19h19 19 19 72535 91519 112283 :=
  ChainAt.cons partP690k19h19_67 (ChainAt.cons partP690k19h19_68 (ChainAt.cons partP690k19h19_69 (ChainAt.cons partP690k19h19_70 (chainP690k19h19_71))))

private theorem partP690k19h19_88 : entry false policyP690k19h19 19 19 74115 72718 5 1092165 112283 133048 = true := by
  decide +kernel

private theorem partP690k19h19_89 : entry false policyP690k19h19 19 19 72718 71812 5 1081853 112283 133048 = true := by
  decide +kernel

private theorem partP690k19h19_90 : entry false policyP690k19h19 19 19 71812 71018 5 1075113 112283 133048 = true := by
  decide +kernel

private theorem partP690k19h19_91 : entry false policyP690k19h19 19 19 71018 70542 5 1069171 112283 133048 = true := by
  decide +kernel

private theorem partP690k19h19_92 : entry false policyP690k19h19 19 19 70542 70267 5 1065591 112283 133048 = true := by
  decide +kernel

private theorem partP690k19h19_94 : entry false policyP690k19h19 19 19 70267 69114 5 1063519 112283 122665 = true := by
  decide +kernel

private theorem partP690k19h19_95 : entry false policyP690k19h19 19 19 69114 68224 5 1054783 112283 122665 = true := by
  decide +kernel

private theorem partP690k19h19_96 : entry false policyP690k19h19 19 19 68224 66998 4 1047990 112283 122665 = true := by
  decide +kernel

private theorem partP690k19h19_97 : entry false policyP690k19h19 19 19 66998 65003 4 1038560 112283 122665 = true := by
  decide +kernel

private theorem partP690k19h19_98 : entry false policyP690k19h19 19 19 65003 61787 4 1023028 112283 122665 = true := by
  decide +kernel

private theorem partP690k19h19_99 : entry false policyP690k19h19 19 19 61787 56566 4 997480 112283 122665 = true := by
  decide +kernel

private theorem partP690k19h19_100 : entry false policyP690k19h19 19 19 56566 47292 4 954546 112283 122665 = true := by
  decide +kernel

private theorem chainP690k19h19_101 : ChainAt false policyP690k19h19 19 19 47292 112283 122665 :=
  ChainAt.close (by decide +kernel : min 122665 (Maple.exteriorCost 47292) < 112283)

private theorem partP690k19h19_102 : entry false policyP690k19h19 19 19 70267 68896 5 1063519 122665 133048 = true := by
  decide +kernel

private theorem partP690k19h19_103 : entry false policyP690k19h19 19 19 68896 67726 5 1053123 122665 133048 = true := by
  decide +kernel

private theorem partP690k19h19_104 : entry false policyP690k19h19 19 19 67726 66157 4 1044170 122665 133048 = true := by
  decide +kernel

private theorem partP690k19h19_105 : entry false policyP690k19h19 19 19 66157 63543 4 1032042 122665 133048 = true := by
  decide +kernel

private theorem partP690k19h19_106 : entry false policyP690k19h19 19 19 63543 59154 4 1011510 122665 133048 = true := by
  decide +kernel

private theorem partP690k19h19_107 : entry false policyP690k19h19 19 19 59154 50742 4 976064 122665 133048 = true := by
  decide +kernel

private theorem chainP690k19h19_108 : ChainAt false policyP690k19h19 19 19 50742 122665 133048 :=
  ChainAt.close (by decide +kernel : min 133048 (Maple.exteriorCost 50742) < 122665)

private theorem chainP690k19h19_93 : ChainAt false policyP690k19h19 19 19 70267 112283 133048 :=
  ChainAt.split (mid:=122665) (ChainAt.cons partP690k19h19_94 (ChainAt.cons partP690k19h19_95 (ChainAt.cons partP690k19h19_96 (ChainAt.cons partP690k19h19_97 (ChainAt.cons partP690k19h19_98 (ChainAt.cons partP690k19h19_99 (ChainAt.cons partP690k19h19_100 (chainP690k19h19_101)))))))) (ChainAt.cons partP690k19h19_102 (ChainAt.cons partP690k19h19_103 (ChainAt.cons partP690k19h19_104 (ChainAt.cons partP690k19h19_105 (ChainAt.cons partP690k19h19_106 (ChainAt.cons partP690k19h19_107 (chainP690k19h19_108)))))))

private theorem chainP690k19h19_89 : ChainAt false policyP690k19h19 19 19 72718 112283 133048 :=
  ChainAt.cons partP690k19h19_89 (ChainAt.cons partP690k19h19_90 (ChainAt.cons partP690k19h19_91 (ChainAt.cons partP690k19h19_92 (chainP690k19h19_93))))

private theorem chainP690k19h19_65 : ChainAt false policyP690k19h19 19 19 74115 91519 133048 :=
  ChainAt.split (mid:=112283) (ChainAt.cons partP690k19h19_66 (chainP690k19h19_67)) (ChainAt.cons partP690k19h19_88 (chainP690k19h19_89))

private theorem partP690k19h19_109 : entry false policyP690k19h19 19 19 79669 77703 5 1132229 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_110 : entry false policyP690k19h19 19 19 77703 76137 5 1118213 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_111 : entry false policyP690k19h19 19 19 76137 74590 5 1106919 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_112 : entry false policyP690k19h19 19 19 74590 73306 5 1095649 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_113 : entry false policyP690k19h19 19 19 73306 72039 5 1086205 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_114 : entry false policyP690k19h19 19 19 72039 70653 5 1076805 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_115 : entry false policyP690k19h19 19 19 70653 69436 5 1066427 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_116 : entry false policyP690k19h19 19 19 69436 67964 5 1057231 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_117 : entry false policyP690k19h19 19 19 67964 66466 5 1045999 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_118 : entry false policyP690k19h19 19 19 66466 63595 4 1034442 133048 1000000 = true := by
  decide +kernel

private theorem partP690k19h19_119 : entry false policyP690k19h19 19 19 63595 57918 5 1011922 133048 1000000 = true := by
  decide +kernel

private theorem chainP690k19h19_120 : ChainAt false policyP690k19h19 19 19 57918 133048 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 57918) < 133048)

private theorem chainP690k19h19_117 : ChainAt false policyP690k19h19 19 19 67964 133048 1000000 :=
  ChainAt.cons partP690k19h19_117 (ChainAt.cons partP690k19h19_118 (ChainAt.cons partP690k19h19_119 (chainP690k19h19_120)))

private theorem chainP690k19h19_58 : ChainAt false policyP690k19h19 19 19 79669 91519 1000000 :=
  ChainAt.split (mid:=133048) (ChainAt.cons partP690k19h19_59 (ChainAt.cons partP690k19h19_60 (ChainAt.cons partP690k19h19_61 (ChainAt.cons partP690k19h19_62 (ChainAt.cons partP690k19h19_63 (ChainAt.cons partP690k19h19_64 (chainP690k19h19_65))))))) (ChainAt.cons partP690k19h19_109 (ChainAt.cons partP690k19h19_110 (ChainAt.cons partP690k19h19_111 (ChainAt.cons partP690k19h19_112 (ChainAt.cons partP690k19h19_113 (ChainAt.cons partP690k19h19_114 (ChainAt.cons partP690k19h19_115 (ChainAt.cons partP690k19h19_116 (chainP690k19h19_117)))))))))

private theorem chainP690k19h19_53 : ChainAt false policyP690k19h19 19 19 83143 91519 1000000 :=
  ChainAt.cons partP690k19h19_53 (ChainAt.cons partP690k19h19_54 (ChainAt.cons partP690k19h19_55 (ChainAt.cons partP690k19h19_56 (ChainAt.cons partP690k19h19_57 (chainP690k19h19_58)))))

private theorem chainP690k19h19_12 : ChainAt false policyP690k19h19 19 19 83143 0 1000000 :=
  ChainAt.split (mid:=91519) (chainP690k19h19_13) (chainP690k19h19_53)

private theorem coverP690k19h19 : Covers false policyP690k19h19 19 19 :=
  ChainAt.cons partP690k19h19_0 (ChainAt.cons partP690k19h19_1 (ChainAt.cons partP690k19h19_2 (ChainAt.cons partP690k19h19_3 (ChainAt.cons partP690k19h19_4 (ChainAt.cons partP690k19h19_5 (ChainAt.cons partP690k19h19_6 (ChainAt.cons partP690k19h19_7 (ChainAt.cons partP690k19h19_8 (ChainAt.cons partP690k19h19_9 (ChainAt.cons partP690k19h19_10 (ChainAt.cons partP690k19h19_11 (chainP690k19h19_12))))))))))))

theorem rangeP690k19h19 : Section false 690 691 19 19 :=
  section_of (p:=9570) (u:=98846) (P:=40708) coverP690k19h19 tollP690k19h19 gainP690k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
