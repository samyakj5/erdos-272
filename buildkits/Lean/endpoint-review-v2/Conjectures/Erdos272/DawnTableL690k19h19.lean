module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 690 to 691, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL690k19h19 : Mid.Policy := ⟨690, 691, 8, 5, 9570, 102232, false⟩

private theorem gainL690k19h19 : WorstPoint.Gram.checkGain true 18 46317 690 2 = true := by
  decide +kernel

private theorem tollL690k19h19 : WorstPoint.hitToll policyL690k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL690k19h19_0 : entry false policyL690k19h19 19 19 254000 144765 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_1 : entry false policyL690k19h19 19 19 144765 126905 5 1525121 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_2 : entry false policyL690k19h19 19 19 126905 118668 5 1428151 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_3 : entry false policyL690k19h19 19 19 118668 108085 5 1381131 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_4 : entry false policyL690k19h19 19 19 108085 100963 5 1318253 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_5 : entry false policyL690k19h19 19 19 100963 96275 5 1274189 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_6 : entry false policyL690k19h19 19 19 96275 93384 5 1244331 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_7 : entry false policyL690k19h19 19 19 93384 91802 5 1225553 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_8 : entry false policyL690k19h19 19 19 91802 90524 5 1215155 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_9 : entry false policyL690k19h19 19 19 90524 89678 5 1206691 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_10 : entry false policyL690k19h19 19 19 89678 89037 5 1201053 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_11 : entry false policyL690k19h19 19 19 89037 88658 5 1196765 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_12 : entry false policyL690k19h19 19 19 88658 88399 5 1194221 0 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_14 : entry false policyL690k19h19 19 19 88399 83197 5 1192481 0 98004 = true := by
  decide +kernel

private theorem partL690k19h19_15 : entry false policyL690k19h19 19 19 83197 80667 5 1156957 0 98004 = true := by
  decide +kernel

private theorem partL690k19h19_16 : entry false policyL690k19h19 19 19 80667 79425 5 1139279 0 98004 = true := by
  decide +kernel

private theorem partL690k19h19_17 : entry false policyL690k19h19 19 19 79425 78852 5 1130499 0 98004 = true := by
  decide +kernel

private theorem partL690k19h19_18 : entry false policyL690k19h19 19 19 78852 78494 5 1126425 0 98004 = true := by
  decide +kernel

private theorem partL690k19h19_20 : entry false policyL690k19h19 19 19 78494 75611 5 1123873 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_21 : entry false policyL690k19h19 19 19 75611 73747 4 1103100 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_22 : entry false policyL690k19h19 19 19 73747 70790 4 1089456 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_23 : entry false policyL690k19h19 19 19 70790 66050 4 1067456 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_24 : entry false policyL690k19h19 19 19 66050 58532 4 1031208 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_25 : entry false policyL690k19h19 19 19 58532 46604 4 970936 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_26 : entry false policyL690k19h19 19 19 46604 27141 4 866720 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_27 : entry false policyL690k19h19 19 19 27141 0 3 662182 0 49002 = true := by
  decide +kernel

private theorem partL690k19h19_28 : entry false policyL690k19h19 19 19 78494 77768 5 1123873 49002 98004 = true := by
  decide +kernel

private theorem partL690k19h19_29 : entry false policyL690k19h19 19 19 77768 77456 5 1118679 49002 98004 = true := by
  decide +kernel

private theorem partL690k19h19_30 : entry false policyL690k19h19 19 19 77456 77184 5 1116439 49002 98004 = true := by
  decide +kernel

private theorem partL690k19h19_32 : entry false policyL690k19h19 19 19 77184 75470 5 1114483 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_33 : entry false policyL690k19h19 19 19 75470 74239 4 1102074 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_34 : entry false policyL690k19h19 19 19 74239 72261 4 1093074 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_35 : entry false policyL690k19h19 19 19 72261 69141 4 1078458 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_36 : entry false policyL690k19h19 19 19 69141 64248 4 1054988 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_37 : entry false policyL690k19h19 19 19 64248 56571 4 1017088 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_38 : entry false policyL690k19h19 19 19 56571 44432 4 954588 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_39 : entry false policyL690k19h19 19 19 44432 24699 4 846356 49002 73503 = true := by
  decide +kernel

private theorem partL690k19h19_40 : entry false policyL690k19h19 19 19 24699 0 3 631838 49002 73503 = true := by
  decide +kernel

private theorem chainL690k19h19_35 : ChainAt false policyL690k19h19 19 19 72261 49002 73503 :=
  ChainAt.cons partL690k19h19_35 (ChainAt.cons partL690k19h19_36 (ChainAt.cons partL690k19h19_37 (ChainAt.cons partL690k19h19_38 (ChainAt.cons partL690k19h19_39 (ChainAt.endAt partL690k19h19_40)))))

private theorem partL690k19h19_41 : entry false policyL690k19h19 19 19 77184 76362 5 1114483 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_42 : entry false policyL690k19h19 19 19 76362 75927 5 1108549 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_43 : entry false policyL690k19h19 19 19 75927 75619 5 1105397 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_44 : entry false policyL690k19h19 19 19 75619 75373 4 1103158 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_45 : entry false policyL690k19h19 19 19 75373 74990 4 1101366 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_46 : entry false policyL690k19h19 19 19 74990 74393 4 1098574 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_47 : entry false policyL690k19h19 19 19 74393 73391 4 1094204 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_48 : entry false policyL690k19h19 19 19 73391 71864 4 1086832 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_49 : entry false policyL690k19h19 19 19 71864 69369 4 1075500 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_50 : entry false policyL690k19h19 19 19 69369 65525 4 1056720 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_51 : entry false policyL690k19h19 19 19 65525 59575 4 1027116 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_52 : entry false policyL690k19h19 19 19 59575 50226 4 979520 73503 98004 = true := by
  decide +kernel

private theorem partL690k19h19_53 : entry false policyL690k19h19 19 19 50226 35252 4 899648 73503 98004 = true := by
  decide +kernel

private theorem chainL690k19h19_54 : ChainAt false policyL690k19h19 19 19 35252 73503 98004 :=
  ChainAt.close (by decide +kernel : min 98004 (Maple.exteriorCost 35252) < 73503)

private theorem chainL690k19h19_44 : ChainAt false policyL690k19h19 19 19 75619 73503 98004 :=
  ChainAt.cons partL690k19h19_44 (ChainAt.cons partL690k19h19_45 (ChainAt.cons partL690k19h19_46 (ChainAt.cons partL690k19h19_47 (ChainAt.cons partL690k19h19_48 (ChainAt.cons partL690k19h19_49 (ChainAt.cons partL690k19h19_50 (ChainAt.cons partL690k19h19_51 (ChainAt.cons partL690k19h19_52 (ChainAt.cons partL690k19h19_53 (chainL690k19h19_54))))))))))

private theorem chainL690k19h19_31 : ChainAt false policyL690k19h19 19 19 77184 49002 98004 :=
  ChainAt.split (mid:=73503) (ChainAt.cons partL690k19h19_32 (ChainAt.cons partL690k19h19_33 (ChainAt.cons partL690k19h19_34 (chainL690k19h19_35)))) (ChainAt.cons partL690k19h19_41 (ChainAt.cons partL690k19h19_42 (ChainAt.cons partL690k19h19_43 (chainL690k19h19_44))))

private theorem chainL690k19h19_19 : ChainAt false policyL690k19h19 19 19 78494 0 98004 :=
  ChainAt.split (mid:=49002) (ChainAt.cons partL690k19h19_20 (ChainAt.cons partL690k19h19_21 (ChainAt.cons partL690k19h19_22 (ChainAt.cons partL690k19h19_23 (ChainAt.cons partL690k19h19_24 (ChainAt.cons partL690k19h19_25 (ChainAt.cons partL690k19h19_26 (ChainAt.endAt partL690k19h19_27)))))))) (ChainAt.cons partL690k19h19_28 (ChainAt.cons partL690k19h19_29 (ChainAt.cons partL690k19h19_30 (chainL690k19h19_31))))

private theorem partL690k19h19_55 : entry false policyL690k19h19 19 19 88399 87144 5 1192481 98004 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_56 : entry false policyL690k19h19 19 19 87144 86428 5 1184009 98004 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_57 : entry false policyL690k19h19 19 19 86428 85956 5 1179147 98004 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_58 : entry false policyL690k19h19 19 19 85956 85651 5 1175933 98004 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_60 : entry false policyL690k19h19 19 19 85651 83124 5 1173849 98004 143602 = true := by
  decide +kernel

private theorem partL690k19h19_61 : entry false policyL690k19h19 19 19 83124 81668 5 1156451 98004 143602 = true := by
  decide +kernel

private theorem partL690k19h19_62 : entry false policyL690k19h19 19 19 81668 80809 5 1146307 98004 143602 = true := by
  decide +kernel

private theorem partL690k19h19_63 : entry false policyL690k19h19 19 19 80809 80397 5 1140279 98004 143602 = true := by
  decide +kernel

private theorem partL690k19h19_64 : entry false policyL690k19h19 19 19 80397 80174 5 1137377 98004 143602 = true := by
  decide +kernel

private theorem partL690k19h19_66 : entry false policyL690k19h19 19 19 80174 78600 5 1135803 98004 120803 = true := by
  decide +kernel

private theorem partL690k19h19_67 : entry false policyL690k19h19 19 19 78600 77692 5 1124629 98004 120803 = true := by
  decide +kernel

private theorem partL690k19h19_68 : entry false policyL690k19h19 19 19 77692 77242 5 1118133 98004 120803 = true := by
  decide +kernel

private theorem partL690k19h19_69 : entry false policyL690k19h19 19 19 77242 76916 5 1114899 98004 120803 = true := by
  decide +kernel

private theorem partL690k19h19_71 : entry false policyL690k19h19 19 19 76916 75550 5 1112551 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_72 : entry false policyL690k19h19 19 19 75550 74705 5 1102657 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_73 : entry false policyL690k19h19 19 19 74705 73682 4 1096490 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_74 : entry false policyL690k19h19 19 19 73682 72054 4 1088978 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_75 : entry false policyL690k19h19 19 19 72054 69499 4 1076916 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_76 : entry false policyL690k19h19 19 19 69499 65483 4 1057708 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_77 : entry false policyL690k19h19 19 19 65483 59162 4 1026786 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_78 : entry false policyL690k19h19 19 19 59162 49038 4 976130 98004 109403 = true := by
  decide +kernel

private theorem partL690k19h19_79 : entry false policyL690k19h19 19 19 49038 30905 4 888982 98004 109403 = true := by
  decide +kernel

private theorem chainL690k19h19_80 : ChainAt false policyL690k19h19 19 19 30905 98004 109403 :=
  ChainAt.close (by decide +kernel : min 109403 (Maple.exteriorCost 30905) < 98004)

private theorem partL690k19h19_81 : entry false policyL690k19h19 19 19 76916 75764 5 1112551 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_82 : entry false policyL690k19h19 19 19 75764 74974 5 1104213 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_83 : entry false policyL690k19h19 19 19 74974 74328 4 1098456 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_84 : entry false policyL690k19h19 19 19 74328 73280 4 1093728 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_85 : entry false policyL690k19h19 19 19 73280 71650 4 1086012 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_86 : entry false policyL690k19h19 19 19 71650 69032 4 1073902 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_87 : entry false policyL690k19h19 19 19 69032 64937 4 1054158 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_88 : entry false policyL690k19h19 19 19 64937 58385 4 1022510 109403 120803 = true := by
  decide +kernel

private theorem partL690k19h19_89 : entry false policyL690k19h19 19 19 58385 47585 4 969720 109403 120803 = true := by
  decide +kernel

private theorem chainL690k19h19_90 : ChainAt false policyL690k19h19 19 19 47585 109403 120803 :=
  ChainAt.close (by decide +kernel : min 120803 (Maple.exteriorCost 47585) < 109403)

private theorem chainL690k19h19_70 : ChainAt false policyL690k19h19 19 19 76916 98004 120803 :=
  ChainAt.split (mid:=109403) (ChainAt.cons partL690k19h19_71 (ChainAt.cons partL690k19h19_72 (ChainAt.cons partL690k19h19_73 (ChainAt.cons partL690k19h19_74 (ChainAt.cons partL690k19h19_75 (ChainAt.cons partL690k19h19_76 (ChainAt.cons partL690k19h19_77 (ChainAt.cons partL690k19h19_78 (ChainAt.cons partL690k19h19_79 (chainL690k19h19_80)))))))))) (ChainAt.cons partL690k19h19_81 (ChainAt.cons partL690k19h19_82 (ChainAt.cons partL690k19h19_83 (ChainAt.cons partL690k19h19_84 (ChainAt.cons partL690k19h19_85 (ChainAt.cons partL690k19h19_86 (ChainAt.cons partL690k19h19_87 (ChainAt.cons partL690k19h19_88 (ChainAt.cons partL690k19h19_89 (chainL690k19h19_90))))))))))

private theorem chainL690k19h19_68 : ChainAt false policyL690k19h19 19 19 77692 98004 120803 :=
  ChainAt.cons partL690k19h19_68 (ChainAt.cons partL690k19h19_69 (chainL690k19h19_70))

private theorem partL690k19h19_91 : entry false policyL690k19h19 19 19 80174 78996 5 1135803 120803 143602 = true := by
  decide +kernel

private theorem partL690k19h19_92 : entry false policyL690k19h19 19 19 78996 78229 5 1127451 120803 143602 = true := by
  decide +kernel

private theorem partL690k19h19_93 : entry false policyL690k19h19 19 19 78229 77784 5 1121979 120803 143602 = true := by
  decide +kernel

private theorem partL690k19h19_94 : entry false policyL690k19h19 19 19 77784 77555 5 1118793 120803 143602 = true := by
  decide +kernel

private theorem partL690k19h19_96 : entry false policyL690k19h19 19 19 77555 76305 5 1117149 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_97 : entry false policyL690k19h19 19 19 76305 75447 5 1108137 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_98 : entry false policyL690k19h19 19 19 75447 74843 5 1101907 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_99 : entry false policyL690k19h19 19 19 74843 74310 4 1097498 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_100 : entry false policyL690k19h19 19 19 74310 73401 4 1093596 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_101 : entry false policyL690k19h19 19 19 73401 71966 4 1086906 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_102 : entry false policyL690k19h19 19 19 71966 69587 4 1076260 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_103 : entry false policyL690k19h19 19 19 69587 65853 4 1058374 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_104 : entry false policyL690k19h19 19 19 65853 59756 4 1029674 120803 132202 = true := by
  decide +kernel

private theorem partL690k19h19_105 : entry false policyL690k19h19 19 19 59756 48986 4 981002 120803 132202 = true := by
  decide +kernel

private theorem chainL690k19h19_106 : ChainAt false policyL690k19h19 19 19 48986 120803 132202 :=
  ChainAt.close (by decide +kernel : min 132202 (Maple.exteriorCost 48986) < 120803)

private theorem partL690k19h19_107 : entry false policyL690k19h19 19 19 77555 76233 5 1117149 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_108 : entry false policyL690k19h19 19 19 76233 75232 5 1107615 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_109 : entry false policyL690k19h19 19 19 75232 74521 5 1100341 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_110 : entry false policyL690k19h19 19 19 74521 73883 4 1095142 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_111 : entry false policyL690k19h19 19 19 73883 72780 4 1090458 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_112 : entry false policyL690k19h19 19 19 72780 71005 4 1082312 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_113 : entry false policyL690k19h19 19 19 71005 67936 4 1069072 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_114 : entry false policyL690k19h19 19 19 67936 62925 4 1045782 132202 143602 = true := by
  decide +kernel

private theorem partL690k19h19_115 : entry false policyL690k19h19 19 19 62925 53357 5 1006596 132202 143602 = true := by
  decide +kernel

private theorem chainL690k19h19_116 : ChainAt false policyL690k19h19 19 19 53357 132202 143602 :=
  ChainAt.close (by decide +kernel : min 143602 (Maple.exteriorCost 53357) < 132202)

private theorem chainL690k19h19_95 : ChainAt false policyL690k19h19 19 19 77555 120803 143602 :=
  ChainAt.split (mid:=132202) (ChainAt.cons partL690k19h19_96 (ChainAt.cons partL690k19h19_97 (ChainAt.cons partL690k19h19_98 (ChainAt.cons partL690k19h19_99 (ChainAt.cons partL690k19h19_100 (ChainAt.cons partL690k19h19_101 (ChainAt.cons partL690k19h19_102 (ChainAt.cons partL690k19h19_103 (ChainAt.cons partL690k19h19_104 (ChainAt.cons partL690k19h19_105 (chainL690k19h19_106))))))))))) (ChainAt.cons partL690k19h19_107 (ChainAt.cons partL690k19h19_108 (ChainAt.cons partL690k19h19_109 (ChainAt.cons partL690k19h19_110 (ChainAt.cons partL690k19h19_111 (ChainAt.cons partL690k19h19_112 (ChainAt.cons partL690k19h19_113 (ChainAt.cons partL690k19h19_114 (ChainAt.cons partL690k19h19_115 (chainL690k19h19_116))))))))))

private theorem chainL690k19h19_93 : ChainAt false policyL690k19h19 19 19 78229 120803 143602 :=
  ChainAt.cons partL690k19h19_93 (ChainAt.cons partL690k19h19_94 (chainL690k19h19_95))

private theorem chainL690k19h19_65 : ChainAt false policyL690k19h19 19 19 80174 98004 143602 :=
  ChainAt.split (mid:=120803) (ChainAt.cons partL690k19h19_66 (ChainAt.cons partL690k19h19_67 (chainL690k19h19_68))) (ChainAt.cons partL690k19h19_91 (ChainAt.cons partL690k19h19_92 (chainL690k19h19_93)))

private theorem partL690k19h19_117 : entry false policyL690k19h19 19 19 85651 83704 5 1173849 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_118 : entry false policyL690k19h19 19 19 83704 82068 5 1160467 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_119 : entry false policyL690k19h19 19 19 82068 80732 5 1149103 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_120 : entry false policyL690k19h19 19 19 80732 79716 5 1139737 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_121 : entry false policyL690k19h19 19 19 79716 78918 5 1132563 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_122 : entry false policyL690k19h19 19 19 78918 78151 5 1126895 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_123 : entry false policyL690k19h19 19 19 78151 77552 5 1121423 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_124 : entry false policyL690k19h19 19 19 77552 77037 5 1117129 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_125 : entry false policyL690k19h19 19 19 77037 76434 5 1113423 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_126 : entry false policyL690k19h19 19 19 76434 75926 5 1109069 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_127 : entry false policyL690k19h19 19 19 75926 75298 5 1105389 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_128 : entry false policyL690k19h19 19 19 75298 74712 5 1100821 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_129 : entry false policyL690k19h19 19 19 74712 74181 5 1096541 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_130 : entry false policyL690k19h19 19 19 74181 73277 5 1092648 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_131 : entry false policyL690k19h19 19 19 73277 71679 5 1085990 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_132 : entry false policyL690k19h19 19 19 71679 68528 5 1074118 143602 1000000 = true := by
  decide +kernel

private theorem partL690k19h19_133 : entry false policyL690k19h19 19 19 68528 62191 5 1050316 143602 1000000 = true := by
  decide +kernel

private theorem chainL690k19h19_134 : ChainAt false policyL690k19h19 19 19 62191 143602 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62191) < 143602)

private theorem chainL690k19h19_125 : ChainAt false policyL690k19h19 19 19 77037 143602 1000000 :=
  ChainAt.cons partL690k19h19_125 (ChainAt.cons partL690k19h19_126 (ChainAt.cons partL690k19h19_127 (ChainAt.cons partL690k19h19_128 (ChainAt.cons partL690k19h19_129 (ChainAt.cons partL690k19h19_130 (ChainAt.cons partL690k19h19_131 (ChainAt.cons partL690k19h19_132 (ChainAt.cons partL690k19h19_133 (chainL690k19h19_134)))))))))

private theorem chainL690k19h19_59 : ChainAt false policyL690k19h19 19 19 85651 98004 1000000 :=
  ChainAt.split (mid:=143602) (ChainAt.cons partL690k19h19_60 (ChainAt.cons partL690k19h19_61 (ChainAt.cons partL690k19h19_62 (ChainAt.cons partL690k19h19_63 (ChainAt.cons partL690k19h19_64 (chainL690k19h19_65)))))) (ChainAt.cons partL690k19h19_117 (ChainAt.cons partL690k19h19_118 (ChainAt.cons partL690k19h19_119 (ChainAt.cons partL690k19h19_120 (ChainAt.cons partL690k19h19_121 (ChainAt.cons partL690k19h19_122 (ChainAt.cons partL690k19h19_123 (ChainAt.cons partL690k19h19_124 (chainL690k19h19_125)))))))))

private theorem chainL690k19h19_13 : ChainAt false policyL690k19h19 19 19 88399 0 1000000 :=
  ChainAt.split (mid:=98004) (ChainAt.cons partL690k19h19_14 (ChainAt.cons partL690k19h19_15 (ChainAt.cons partL690k19h19_16 (ChainAt.cons partL690k19h19_17 (ChainAt.cons partL690k19h19_18 (chainL690k19h19_19)))))) (ChainAt.cons partL690k19h19_55 (ChainAt.cons partL690k19h19_56 (ChainAt.cons partL690k19h19_57 (ChainAt.cons partL690k19h19_58 (chainL690k19h19_59)))))

private theorem coverL690k19h19 : Covers false policyL690k19h19 19 19 :=
  ChainAt.cons partL690k19h19_0 (ChainAt.cons partL690k19h19_1 (ChainAt.cons partL690k19h19_2 (ChainAt.cons partL690k19h19_3 (ChainAt.cons partL690k19h19_4 (ChainAt.cons partL690k19h19_5 (ChainAt.cons partL690k19h19_6 (ChainAt.cons partL690k19h19_7 (ChainAt.cons partL690k19h19_8 (ChainAt.cons partL690k19h19_9 (ChainAt.cons partL690k19h19_10 (ChainAt.cons partL690k19h19_11 (ChainAt.cons partL690k19h19_12 (chainL690k19h19_13)))))))))))))

theorem rangeL690k19h19 : Section 690 691 19 19 :=
  section_of (p:=9570) (u:=102232) (P:=46317) coverL690k19h19 tollL690k19h19 gainL690k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
