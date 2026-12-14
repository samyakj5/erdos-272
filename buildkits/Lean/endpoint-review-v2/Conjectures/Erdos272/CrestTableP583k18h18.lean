module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 583 to 589, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP583k18h18 : Mid.Policy := ⟨583, 589, 8, 5, 10270, 99537, false⟩

private theorem gainP583k18h18 : WorstPoint.Gram.checkGain false 18 37095 583 7 = true := by
  decide +kernel

private theorem tollP583k18h18 : WorstPoint.crestToll policyP583k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP583k18h18_0 : entry false policyP583k18h18 18 18 254000 169969 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_1 : entry false policyP583k18h18 18 18 169969 148592 4 1652603 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_2 : entry false policyP583k18h18 18 18 148592 138201 4 1545417 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_3 : entry false policyP583k18h18 18 18 138201 132988 4 1490527 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_4 : entry false policyP583k18h18 18 18 132988 130287 4 1462213 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_5 : entry false policyP583k18h18 18 18 130287 128900 4 1447323 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_6 : entry false policyP583k18h18 18 18 128900 128196 4 1439617 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_7 : entry false policyP583k18h18 18 18 128196 127894 4 1435691 0 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_9 : entry false policyP583k18h18 18 18 127894 119063 4 1434003 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_10 : entry false policyP583k18h18 18 18 119063 110415 4 1383733 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_11 : entry false policyP583k18h18 18 18 110415 105576 4 1332663 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_12 : entry false policyP583k18h18 18 18 105576 102984 4 1303211 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_13 : entry false policyP583k18h18 18 18 102984 101664 5 1287157 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_14 : entry false policyP583k18h18 18 18 101664 100938 5 1278903 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_15 : entry false policyP583k18h18 18 18 100938 100457 5 1274341 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_16 : entry false policyP583k18h18 18 18 100457 100212 5 1271311 0 150564 = true := by
  decide +kernel

private theorem partP583k18h18_18 : entry false policyP583k18h18 18 18 100212 95744 5 1269763 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_19 : entry false policyP583k18h18 18 18 95744 92966 5 1241213 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_20 : entry false policyP583k18h18 18 18 92966 91334 5 1223125 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_21 : entry false policyP583k18h18 18 18 91334 90261 5 1212373 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_22 : entry false policyP583k18h18 18 18 90261 89626 5 1205251 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_23 : entry false policyP583k18h18 18 18 89626 89268 5 1201017 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_24 : entry false policyP583k18h18 18 18 89268 89009 5 1198623 0 75282 = true := by
  decide +kernel

private theorem partP583k18h18_26 : entry false policyP583k18h18 18 18 89009 86272 5 1196887 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_27 : entry false policyP583k18h18 18 18 86272 83617 4 713361891754 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_28 : entry false policyP583k18h18 18 18 83617 80004 4 724265884440 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_29 : entry false policyP583k18h18 18 18 80004 75164 4 739203874112 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_30 : entry false policyP583k18h18 18 18 75164 68683 4 759397859550 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_31 : entry false policyP583k18h18 18 18 68683 59979 4 786779838586 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_32 : entry false policyP583k18h18 18 18 59979 48260 4 824191807326 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_33 : entry false policyP583k18h18 18 18 48260 32391 4 875797758034 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_34 : entry false policyP583k18h18 18 18 32391 7764 4 723410 0 37641 = true := by
  decide +kernel

private theorem partP583k18h18_35 : entry false policyP583k18h18 18 18 7764 0 2 355966 0 37641 = true := by
  decide +kernel

private theorem chainP583k18h18_27 : ChainAt false policyP583k18h18 18 18 86272 0 37641 :=
  ChainAt.cons partP583k18h18_27 (ChainAt.cons partP583k18h18_28 (ChainAt.cons partP583k18h18_29 (ChainAt.cons partP583k18h18_30 (ChainAt.cons partP583k18h18_31 (ChainAt.cons partP583k18h18_32 (ChainAt.cons partP583k18h18_33 (ChainAt.cons partP583k18h18_34 (ChainAt.endAt partP583k18h18_35))))))))

private theorem partP583k18h18_36 : entry false policyP583k18h18 18 18 89009 86964 5 1141189 37641 75282 = true := by
  decide +kernel

private theorem partP583k18h18_37 : entry false policyP583k18h18 18 18 86964 85796 5 1125677 37641 75282 = true := by
  decide +kernel

private theorem partP583k18h18_38 : entry false policyP583k18h18 18 18 85796 84987 5 1116713 37641 75282 = true := by
  decide +kernel

private theorem partP583k18h18_39 : entry false policyP583k18h18 18 18 84987 84520 5 1110459 37641 75282 = true := by
  decide +kernel

private theorem partP583k18h18_40 : entry false policyP583k18h18 18 18 84520 84136 5 1106831 37641 75282 = true := by
  decide +kernel

private theorem partP583k18h18_41 : entry false policyP583k18h18 18 18 84136 83892 5 1103839 37641 75282 = true := by
  decide +kernel

private theorem partP583k18h18_43 : entry false policyP583k18h18 18 18 83892 80178 4 580979682910 37641 56461 = true := by
  decide +kernel

private theorem partP583k18h18_44 : entry false policyP583k18h18 18 18 80178 75199 4 596001668466 37641 56461 = true := by
  decide +kernel

private theorem partP583k18h18_45 : entry false policyP583k18h18 18 18 75199 68518 4 616323647860 37641 56461 = true := by
  decide +kernel

private theorem partP583k18h18_46 : entry false policyP583k18h18 18 18 68518 59491 4 643927617608 37641 56461 = true := by
  decide +kernel

private theorem partP583k18h18_47 : entry false policyP583k18h18 18 18 59491 47204 4 681869570844 37641 56461 = true := by
  decide +kernel

private theorem partP583k18h18_48 : entry false policyP583k18h18 18 18 47204 30215 4 734773491654 37641 56461 = true := by
  decide +kernel

private theorem partP583k18h18_49 : entry false policyP583k18h18 18 18 30215 4081 4 512358 37641 56461 = true := by
  decide +kernel

private theorem chainP583k18h18_50 : ChainAt false policyP583k18h18 18 18 4081 37641 56461 :=
  ChainAt.close (by decide +kernel : min 56461 (Maple.exteriorCost 4081) < 37641)

private theorem partP583k18h18_51 : entry false policyP583k18h18 18 18 83892 82427 4 510817577688 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_52 : entry false policyP583k18h18 18 18 82427 80475 4 516671571130 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_53 : entry false policyP583k18h18 18 18 80475 77863 4 524495562156 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_54 : entry false policyP583k18h18 18 18 77863 74372 4 535015549708 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_55 : entry false policyP583k18h18 18 18 74372 69692 4 549163532206 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_56 : entry false policyP583k18h18 18 18 69692 63404 4 568291506998 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_57 : entry false policyP583k18h18 18 18 63404 54948 4 594291469358 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_58 : entry false policyP583k18h18 18 18 54948 43406 4 629819409750 56461 75282 = true := by
  decide +kernel

private theorem partP583k18h18_59 : entry false policyP583k18h18 18 18 43406 27121 4 679423301384 56461 75282 = true := by
  decide +kernel

private theorem chainP583k18h18_60 : ChainAt false policyP583k18h18 18 18 27121 56461 75282 :=
  ChainAt.close (by decide +kernel : min 75282 (Maple.exteriorCost 27121) < 56461)

private theorem chainP583k18h18_59 : ChainAt false policyP583k18h18 18 18 43406 56461 75282 :=
  ChainAt.cons partP583k18h18_59 (chainP583k18h18_60)

private theorem chainP583k18h18_42 : ChainAt false policyP583k18h18 18 18 83892 37641 75282 :=
  ChainAt.split (mid:=56461) (ChainAt.cons partP583k18h18_43 (ChainAt.cons partP583k18h18_44 (ChainAt.cons partP583k18h18_45 (ChainAt.cons partP583k18h18_46 (ChainAt.cons partP583k18h18_47 (ChainAt.cons partP583k18h18_48 (ChainAt.cons partP583k18h18_49 (chainP583k18h18_50)))))))) (ChainAt.cons partP583k18h18_51 (ChainAt.cons partP583k18h18_52 (ChainAt.cons partP583k18h18_53 (ChainAt.cons partP583k18h18_54 (ChainAt.cons partP583k18h18_55 (ChainAt.cons partP583k18h18_56 (ChainAt.cons partP583k18h18_57 (ChainAt.cons partP583k18h18_58 (chainP583k18h18_59)))))))))

private theorem chainP583k18h18_37 : ChainAt false policyP583k18h18 18 18 86964 37641 75282 :=
  ChainAt.cons partP583k18h18_37 (ChainAt.cons partP583k18h18_38 (ChainAt.cons partP583k18h18_39 (ChainAt.cons partP583k18h18_40 (ChainAt.cons partP583k18h18_41 (chainP583k18h18_42)))))

private theorem chainP583k18h18_25 : ChainAt false policyP583k18h18 18 18 89009 0 75282 :=
  ChainAt.split (mid:=37641) (ChainAt.cons partP583k18h18_26 (chainP583k18h18_27)) (ChainAt.cons partP583k18h18_36 (chainP583k18h18_37))

private theorem partP583k18h18_61 : entry false policyP583k18h18 18 18 100212 97075 5 1165909 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_62 : entry false policyP583k18h18 18 18 97075 94883 5 1140795 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_63 : entry false policyP583k18h18 18 18 94883 93351 5 1122859 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_64 : entry false policyP583k18h18 18 18 93351 92422 5 1110125 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_65 : entry false policyP583k18h18 18 18 92422 91863 5 1102319 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_66 : entry false policyP583k18h18 18 18 91863 91299 5 1097591 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_67 : entry false policyP583k18h18 18 18 91299 90967 5 1092797 75282 150564 = true := by
  decide +kernel

private theorem partP583k18h18_69 : entry false policyP583k18h18 18 18 90967 88549 5 1089963 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_70 : entry false policyP583k18h18 18 18 88549 86951 5 1069061 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_71 : entry false policyP583k18h18 18 18 86951 85939 5 1054981 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_72 : entry false policyP583k18h18 18 18 85939 85201 5 1045949 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_73 : entry false policyP583k18h18 18 18 85201 84714 5 1039305 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_74 : entry false policyP583k18h18 18 18 84714 84416 5 1034893 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_75 : entry false policyP583k18h18 18 18 84416 84096 5 1032181 75282 112923 = true := by
  decide +kernel

private theorem partP583k18h18_77 : entry false policyP583k18h18 18 18 84096 82442 5 1029261 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_78 : entry false policyP583k18h18 18 18 82442 81330 5 1014009 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_79 : entry false policyP583k18h18 18 18 81330 80596 5 1003601 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_80 : entry false policyP583k18h18 18 18 80596 80090 5 996661 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_81 : entry false policyP583k18h18 18 18 80090 79452 4 456317448158 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_82 : entry false policyP583k18h18 18 18 79452 78604 4 458859444586 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_83 : entry false policyP583k18h18 18 18 78604 77451 4 462243439772 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_84 : entry false policyP583k18h18 18 18 77451 75907 4 466851433100 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_85 : entry false policyP583k18h18 18 18 75907 73881 4 473039423936 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_86 : entry false policyP583k18h18 18 18 73881 71137 4 481189411478 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_87 : entry false policyP583k18h18 18 18 71137 67479 4 492281393754 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_88 : entry false policyP583k18h18 18 18 67479 62527 4 507165368400 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_89 : entry false policyP583k18h18 18 18 62527 55810 4 527495330296 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_90 : entry false policyP583k18h18 18 18 55810 46547 4 555417269288 75282 94102 = true := by
  decide +kernel

private theorem partP583k18h18_91 : entry false policyP583k18h18 18 18 46547 32672 4 560480 75282 94102 = true := by
  decide +kernel

private theorem chainP583k18h18_92 : ChainAt false policyP583k18h18 18 18 32672 75282 94102 :=
  ChainAt.close (by decide +kernel : min 94102 (Maple.exteriorCost 32672) < 75282)

private theorem chainP583k18h18_84 : ChainAt false policyP583k18h18 18 18 77451 75282 94102 :=
  ChainAt.cons partP583k18h18_84 (ChainAt.cons partP583k18h18_85 (ChainAt.cons partP583k18h18_86 (ChainAt.cons partP583k18h18_87 (ChainAt.cons partP583k18h18_88 (ChainAt.cons partP583k18h18_89 (ChainAt.cons partP583k18h18_90 (ChainAt.cons partP583k18h18_91 (chainP583k18h18_92))))))))

private theorem partP583k18h18_93 : entry false policyP583k18h18 18 18 84096 82111 5 984269 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_94 : entry false policyP583k18h18 18 18 82111 80682 5 963973 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_95 : entry false policyP583k18h18 18 18 80682 79637 5 949025 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_96 : entry false policyP583k18h18 18 18 79637 78950 5 937905 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_97 : entry false policyP583k18h18 18 18 78950 78430 5 930501 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_98 : entry false policyP583k18h18 18 18 78430 78011 5 924849 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_99 : entry false policyP583k18h18 18 18 78011 77717 5 920263 94102 112923 = true := by
  decide +kernel

private theorem partP583k18h18_101 : entry false policyP583k18h18 18 18 77717 75652 4 396553313578 94102 103512 = true := by
  decide +kernel

private theorem partP583k18h18_102 : entry false policyP583k18h18 18 18 75652 72855 4 404751298630 94102 103512 = true := by
  decide +kernel

private theorem partP583k18h18_103 : entry false policyP583k18h18 18 18 72855 69000 4 415909277164 94102 103512 = true := by
  decide +kernel

private theorem partP583k18h18_104 : entry false policyP583k18h18 18 18 69000 63700 4 431389244878 94102 103512 = true := by
  decide +kernel

private theorem partP583k18h18_105 : entry false policyP583k18h18 18 18 63700 56287 4 452873193954 94102 103512 = true := by
  decide +kernel

private theorem partP583k18h18_106 : entry false policyP583k18h18 18 18 56287 45485 5 441263060992 94102 103512 = true := by
  decide +kernel

private theorem partP583k18h18_107 : entry false policyP583k18h18 18 18 45485 23590 5 485526779048 94102 103512 = true := by
  decide +kernel

private theorem chainP583k18h18_108 : ChainAt false policyP583k18h18 18 18 23590 94102 103512 :=
  ChainAt.close (by decide +kernel : min 103512 (Maple.exteriorCost 23590) < 94102)

private theorem partP583k18h18_109 : entry false policyP583k18h18 18 18 77717 76198 5 887467 103512 112923 = true := by
  decide +kernel

private theorem partP583k18h18_110 : entry false policyP583k18h18 18 18 76198 74400 4 368147237416 103512 112923 = true := by
  decide +kernel

private theorem partP583k18h18_111 : entry false policyP583k18h18 18 18 74400 71913 4 375271222330 103512 112923 = true := by
  decide +kernel

private theorem partP583k18h18_112 : entry false policyP583k18h18 18 18 71913 68496 4 385169200162 103512 112923 = true := by
  decide +kernel

private theorem partP583k18h18_113 : entry false policyP583k18h18 18 18 68496 63700 4 398845166782 103512 112923 = true := by
  decide +kernel

private theorem partP583k18h18_114 : entry false policyP583k18h18 18 18 63700 56848 5 376979071210 103512 112923 = true := by
  decide +kernel

private theorem partP583k18h18_115 : entry false policyP583k18h18 18 18 56848 45994 5 404388967528 103512 112923 = true := by
  decide +kernel

private theorem chainP583k18h18_116 : ChainAt false policyP583k18h18 18 18 45994 103512 112923 :=
  ChainAt.close (by decide +kernel : min 112923 (Maple.exteriorCost 45994) < 103512)

private theorem chainP583k18h18_100 : ChainAt false policyP583k18h18 18 18 77717 94102 112923 :=
  ChainAt.split (mid:=103512) (ChainAt.cons partP583k18h18_101 (ChainAt.cons partP583k18h18_102 (ChainAt.cons partP583k18h18_103 (ChainAt.cons partP583k18h18_104 (ChainAt.cons partP583k18h18_105 (ChainAt.cons partP583k18h18_106 (ChainAt.cons partP583k18h18_107 (chainP583k18h18_108)))))))) (ChainAt.cons partP583k18h18_109 (ChainAt.cons partP583k18h18_110 (ChainAt.cons partP583k18h18_111 (ChainAt.cons partP583k18h18_112 (ChainAt.cons partP583k18h18_113 (ChainAt.cons partP583k18h18_114 (ChainAt.cons partP583k18h18_115 (chainP583k18h18_116))))))))

private theorem chainP583k18h18_76 : ChainAt false policyP583k18h18 18 18 84096 75282 112923 :=
  ChainAt.split (mid:=94102) (ChainAt.cons partP583k18h18_77 (ChainAt.cons partP583k18h18_78 (ChainAt.cons partP583k18h18_79 (ChainAt.cons partP583k18h18_80 (ChainAt.cons partP583k18h18_81 (ChainAt.cons partP583k18h18_82 (ChainAt.cons partP583k18h18_83 (chainP583k18h18_84)))))))) (ChainAt.cons partP583k18h18_93 (ChainAt.cons partP583k18h18_94 (ChainAt.cons partP583k18h18_95 (ChainAt.cons partP583k18h18_96 (ChainAt.cons partP583k18h18_97 (ChainAt.cons partP583k18h18_98 (ChainAt.cons partP583k18h18_99 (chainP583k18h18_100))))))))

private theorem chainP583k18h18_70 : ChainAt false policyP583k18h18 18 18 88549 75282 112923 :=
  ChainAt.cons partP583k18h18_70 (ChainAt.cons partP583k18h18_71 (ChainAt.cons partP583k18h18_72 (ChainAt.cons partP583k18h18_73 (ChainAt.cons partP583k18h18_74 (ChainAt.cons partP583k18h18_75 (chainP583k18h18_76))))))

private theorem partP583k18h18_117 : entry false policyP583k18h18 18 18 90967 87992 5 1005949 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_118 : entry false policyP583k18h18 18 18 87992 85843 5 974673 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_119 : entry false policyP583k18h18 18 18 85843 84282 5 951237 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_120 : entry false policyP583k18h18 18 18 84282 82912 5 933727 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_121 : entry false policyP583k18h18 18 18 82912 81901 5 917991 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_122 : entry false policyP583k18h18 18 18 81901 81120 5 906143 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_123 : entry false policyP583k18h18 18 18 81120 80493 5 896847 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_124 : entry false policyP583k18h18 18 18 80493 80040 5 889291 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_125 : entry false policyP583k18h18 18 18 80040 79691 5 883775 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_126 : entry false policyP583k18h18 18 18 79691 79414 5 879495 112923 150564 = true := by
  decide +kernel

private theorem partP583k18h18_128 : entry false policyP583k18h18 18 18 79414 77838 5 876077 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_129 : entry false policyP583k18h18 18 18 77838 76587 5 856279 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_130 : entry false policyP583k18h18 18 18 76587 75441 5 840107 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_131 : entry false policyP583k18h18 18 18 75441 74551 5 824907 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_132 : entry false policyP583k18h18 18 18 74551 73786 5 812829 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_133 : entry false policyP583k18h18 18 18 73786 73146 5 802245 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_134 : entry false policyP583k18h18 18 18 73146 72652 5 793237 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_135 : entry false policyP583k18h18 18 18 72652 72251 5 786183 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_136 : entry false policyP583k18h18 18 18 72251 71893 5 780391 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_137 : entry false policyP583k18h18 18 18 71893 71609 5 310497085664 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_138 : entry false policyP583k18h18 18 18 71609 71196 5 311603082592 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_139 : entry false policyP583k18h18 18 18 71196 70540 5 313211078066 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_140 : entry false policyP583k18h18 18 18 70540 69530 5 315771070734 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_141 : entry false policyP583k18h18 18 18 69530 68089 5 319715059074 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_142 : entry false policyP583k18h18 18 18 68089 65949 5 325359041590 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_143 : entry false policyP583k18h18 18 18 65949 62701 5 333767013464 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_144 : entry false policyP583k18h18 18 18 62701 57646 5 346596964332 112923 131743 = true := by
  decide +kernel

private theorem partP583k18h18_145 : entry false policyP583k18h18 18 18 57646 46504 5 366726860580 112923 131743 = true := by
  decide +kernel

private theorem chainP583k18h18_146 : ChainAt false policyP583k18h18 18 18 46504 112923 131743 :=
  ChainAt.close (by decide +kernel : min 131743 (Maple.exteriorCost 46504) < 112923)

private theorem chainP583k18h18_132 : ChainAt false policyP583k18h18 18 18 74551 112923 131743 :=
  ChainAt.cons partP583k18h18_132 (ChainAt.cons partP583k18h18_133 (ChainAt.cons partP583k18h18_134 (ChainAt.cons partP583k18h18_135 (ChainAt.cons partP583k18h18_136 (ChainAt.cons partP583k18h18_137 (ChainAt.cons partP583k18h18_138 (ChainAt.cons partP583k18h18_139 (ChainAt.cons partP583k18h18_140 (ChainAt.cons partP583k18h18_141 (ChainAt.cons partP583k18h18_142 (ChainAt.cons partP583k18h18_143 (ChainAt.cons partP583k18h18_144 (ChainAt.cons partP583k18h18_145 (chainP583k18h18_146))))))))))))))

private theorem partP583k18h18_147 : entry false policyP583k18h18 18 18 79414 76251 5 801885 131743 150564 = true := by
  decide +kernel

private theorem partP583k18h18_148 : entry false policyP583k18h18 18 18 76251 73146 5 752279 131743 150564 = true := by
  decide +kernel

private theorem partP583k18h18_149 : entry false policyP583k18h18 18 18 73146 70154 5 698063 131743 150564 = true := by
  decide +kernel

private theorem partP583k18h18_150 : entry false policyP583k18h18 18 18 70154 66887 5 638407 131743 150564 = true := by
  decide +kernel

private theorem partP583k18h18_151 : entry false policyP583k18h18 18 18 66887 61155 5 261936821632 131743 150564 = true := by
  decide +kernel

private theorem chainP583k18h18_152 : ChainAt false policyP583k18h18 18 18 61155 131743 150564 :=
  ChainAt.close (by decide +kernel : min 150564 (Maple.exteriorCost 61155) < 131743)

private theorem chainP583k18h18_151 : ChainAt false policyP583k18h18 18 18 66887 131743 150564 :=
  ChainAt.cons partP583k18h18_151 (chainP583k18h18_152)

private theorem chainP583k18h18_127 : ChainAt false policyP583k18h18 18 18 79414 112923 150564 :=
  ChainAt.split (mid:=131743) (ChainAt.cons partP583k18h18_128 (ChainAt.cons partP583k18h18_129 (ChainAt.cons partP583k18h18_130 (ChainAt.cons partP583k18h18_131 (chainP583k18h18_132))))) (ChainAt.cons partP583k18h18_147 (ChainAt.cons partP583k18h18_148 (ChainAt.cons partP583k18h18_149 (ChainAt.cons partP583k18h18_150 (chainP583k18h18_151)))))

private theorem chainP583k18h18_118 : ChainAt false policyP583k18h18 18 18 87992 112923 150564 :=
  ChainAt.cons partP583k18h18_118 (ChainAt.cons partP583k18h18_119 (ChainAt.cons partP583k18h18_120 (ChainAt.cons partP583k18h18_121 (ChainAt.cons partP583k18h18_122 (ChainAt.cons partP583k18h18_123 (ChainAt.cons partP583k18h18_124 (ChainAt.cons partP583k18h18_125 (ChainAt.cons partP583k18h18_126 (chainP583k18h18_127)))))))))

private theorem chainP583k18h18_68 : ChainAt false policyP583k18h18 18 18 90967 75282 150564 :=
  ChainAt.split (mid:=112923) (ChainAt.cons partP583k18h18_69 (chainP583k18h18_70)) (ChainAt.cons partP583k18h18_117 (chainP583k18h18_118))

private theorem chainP583k18h18_17 : ChainAt false policyP583k18h18 18 18 100212 0 150564 :=
  ChainAt.split (mid:=75282) (ChainAt.cons partP583k18h18_18 (ChainAt.cons partP583k18h18_19 (ChainAt.cons partP583k18h18_20 (ChainAt.cons partP583k18h18_21 (ChainAt.cons partP583k18h18_22 (ChainAt.cons partP583k18h18_23 (ChainAt.cons partP583k18h18_24 (chainP583k18h18_25)))))))) (ChainAt.cons partP583k18h18_61 (ChainAt.cons partP583k18h18_62 (ChainAt.cons partP583k18h18_63 (ChainAt.cons partP583k18h18_64 (ChainAt.cons partP583k18h18_65 (ChainAt.cons partP583k18h18_66 (ChainAt.cons partP583k18h18_67 (chainP583k18h18_68))))))))

private theorem chainP583k18h18_13 : ChainAt false policyP583k18h18 18 18 102984 0 150564 :=
  ChainAt.cons partP583k18h18_13 (ChainAt.cons partP583k18h18_14 (ChainAt.cons partP583k18h18_15 (ChainAt.cons partP583k18h18_16 (chainP583k18h18_17))))

private theorem partP583k18h18_153 : entry false policyP583k18h18 18 18 127894 117375 4 1270285 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_154 : entry false policyP583k18h18 18 18 117375 110186 4 1178805 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_155 : entry false policyP583k18h18 18 18 110186 104730 5 1110333 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_156 : entry false policyP583k18h18 18 18 104730 99754 5 1054203 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_157 : entry false policyP583k18h18 18 18 99754 95362 5 999067 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_158 : entry false policyP583k18h18 18 18 95362 90966 5 946479 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_159 : entry false policyP583k18h18 18 18 90966 86646 5 889125 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_160 : entry false policyP583k18h18 18 18 86646 82175 5 826657 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_161 : entry false policyP583k18h18 18 18 82175 76949 5 752933 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_162 : entry false policyP583k18h18 18 18 76949 70186 5 647203 150564 1000000 = true := by
  decide +kernel

private theorem partP583k18h18_163 : entry false policyP583k18h18 18 18 70186 57976 5 400255 150564 1000000 = true := by
  decide +kernel

private theorem chainP583k18h18_164 : ChainAt false policyP583k18h18 18 18 57976 150564 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 57976) < 150564)

private theorem chainP583k18h18_157 : ChainAt false policyP583k18h18 18 18 99754 150564 1000000 :=
  ChainAt.cons partP583k18h18_157 (ChainAt.cons partP583k18h18_158 (ChainAt.cons partP583k18h18_159 (ChainAt.cons partP583k18h18_160 (ChainAt.cons partP583k18h18_161 (ChainAt.cons partP583k18h18_162 (ChainAt.cons partP583k18h18_163 (chainP583k18h18_164)))))))

private theorem chainP583k18h18_8 : ChainAt false policyP583k18h18 18 18 127894 0 1000000 :=
  ChainAt.split (mid:=150564) (ChainAt.cons partP583k18h18_9 (ChainAt.cons partP583k18h18_10 (ChainAt.cons partP583k18h18_11 (ChainAt.cons partP583k18h18_12 (chainP583k18h18_13))))) (ChainAt.cons partP583k18h18_153 (ChainAt.cons partP583k18h18_154 (ChainAt.cons partP583k18h18_155 (ChainAt.cons partP583k18h18_156 (chainP583k18h18_157)))))

private theorem coverP583k18h18 : Covers false policyP583k18h18 18 18 :=
  ChainAt.cons partP583k18h18_0 (ChainAt.cons partP583k18h18_1 (ChainAt.cons partP583k18h18_2 (ChainAt.cons partP583k18h18_3 (ChainAt.cons partP583k18h18_4 (ChainAt.cons partP583k18h18_5 (ChainAt.cons partP583k18h18_6 (ChainAt.cons partP583k18h18_7 (chainP583k18h18_8))))))))

theorem rangeP583k18h18 : Section false 583 589 18 18 :=
  section_of (p:=10270) (u:=99537) (P:=37095) coverP583k18h18 tollP583k18h18 gainP583k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
