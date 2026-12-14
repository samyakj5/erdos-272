module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 579 to 582, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL579k18h18 : Mid.Policy := ⟨579, 582, 8, 5, 10268, 103790, false⟩

private theorem gainL579k18h18 : WorstPoint.Gram.checkGain true 17 42867 579 4 = true := by
  decide +kernel

private theorem tollL579k18h18 : WorstPoint.crestToll policyL579k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL579k18h18_0 : entry false policyL579k18h18 18 18 254000 165566 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_1 : entry false policyL579k18h18 18 18 165566 149965 4 1631105 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_2 : entry false policyL579k18h18 18 18 149965 142381 4 1552525 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_3 : entry false policyL579k18h18 18 18 142381 138518 4 1512849 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_4 : entry false policyL579k18h18 18 18 138518 136723 4 1492233 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_5 : entry false policyL579k18h18 18 18 136723 135802 4 1482555 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_6 : entry false policyL579k18h18 18 18 135802 135227 4 1477565 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_7 : entry false policyL579k18h18 18 18 135227 134930 4 1474441 0 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_9 : entry false policyL579k18h18 18 18 134930 126106 4 1472825 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_10 : entry false policyL579k18h18 18 18 126106 122832 4 1423969 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_11 : entry false policyL579k18h18 18 18 122832 117336 4 1405407 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_12 : entry false policyL579k18h18 18 18 117336 113222 5 1373685 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_13 : entry false policyL579k18h18 18 18 113222 110590 5 1349451 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_14 : entry false policyL579k18h18 18 18 110590 109093 5 1333715 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_15 : entry false policyL579k18h18 18 18 109093 108227 5 1324681 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_16 : entry false policyL579k18h18 18 18 108227 107548 5 1319427 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_17 : entry false policyL579k18h18 18 18 107548 106988 5 1315293 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_18 : entry false policyL579k18h18 18 18 106988 106650 5 1311873 0 160781 = true := by
  decide +kernel

private theorem partL579k18h18_20 : entry false policyL579k18h18 18 18 106650 101988 5 1309805 0 80390 = true := by
  decide +kernel

private theorem partL579k18h18_21 : entry false policyL579k18h18 18 18 101988 99321 5 1280935 0 80390 = true := by
  decide +kernel

private theorem partL579k18h18_22 : entry false policyL579k18h18 18 18 99321 97695 5 1264121 0 80390 = true := by
  decide +kernel

private theorem partL579k18h18_23 : entry false policyL579k18h18 18 18 97695 96693 5 1253759 0 80390 = true := by
  decide +kernel

private theorem partL579k18h18_24 : entry false policyL579k18h18 18 18 96693 96134 5 1247331 0 80390 = true := by
  decide +kernel

private theorem partL579k18h18_25 : entry false policyL579k18h18 18 18 96134 95744 5 1243731 0 80390 = true := by
  decide +kernel

private theorem partL579k18h18_27 : entry false policyL579k18h18 18 18 95744 91510 4 674977916188 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_28 : entry false policyL579k18h18 18 18 91510 85849 4 692057905592 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_29 : entry false policyL579k18h18 18 18 85849 78276 4 715127890638 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_30 : entry false policyL579k18h18 18 18 78276 68220 4 746423869046 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_31 : entry false policyL579k18h18 18 18 68220 54889 4 788785837054 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_32 : entry false policyL579k18h18 18 18 54889 37130 4 846461787108 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_33 : entry false policyL579k18h18 18 18 37130 11249 4 774276 0 40195 = true := by
  decide +kernel

private theorem partL579k18h18_34 : entry false policyL579k18h18 18 18 11249 0 2 427756 0 40195 = true := by
  decide +kernel

private theorem chainL579k18h18_27 : ChainAt false policyL579k18h18 18 18 95744 0 40195 :=
  ChainAt.cons partL579k18h18_27 (ChainAt.cons partL579k18h18_28 (ChainAt.cons partL579k18h18_29 (ChainAt.cons partL579k18h18_30 (ChainAt.cons partL579k18h18_31 (ChainAt.cons partL579k18h18_32 (ChainAt.cons partL579k18h18_33 (ChainAt.endAt partL579k18h18_34)))))))

private theorem partL579k18h18_35 : entry false policyL579k18h18 18 18 95744 93737 5 1186991 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_36 : entry false policyL579k18h18 18 18 93737 92514 5 1172339 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_37 : entry false policyL579k18h18 18 18 92514 91442 4 537057700368 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_38 : entry false policyL579k18h18 18 18 91442 90082 4 541301696636 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_39 : entry false policyL579k18h18 18 18 90082 88292 4 546699691832 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_40 : entry false policyL579k18h18 18 18 88292 86016 4 553827685378 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_41 : entry false policyL579k18h18 18 18 86016 83036 4 562925676950 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_42 : entry false policyL579k18h18 18 18 83036 79209 4 574901665518 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_43 : entry false policyL579k18h18 18 18 79209 74254 4 590389650120 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_44 : entry false policyL579k18h18 18 18 74254 67887 4 610625628852 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_45 : entry false policyL579k18h18 18 18 67887 59717 4 636939598958 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_46 : entry false policyL579k18h18 18 18 59717 49139 4 671241555376 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_47 : entry false policyL579k18h18 18 18 49139 33707 4 770288 40195 80390 = true := by
  decide +kernel

private theorem partL579k18h18_48 : entry false policyL579k18h18 18 18 33707 7051 4 557414 40195 80390 = true := by
  decide +kernel

private theorem chainL579k18h18_49 : ChainAt false policyL579k18h18 18 18 7051 40195 80390 :=
  ChainAt.close (by decide +kernel : min 80390 (Maple.exteriorCost 7051) < 40195)

private theorem chainL579k18h18_35 : ChainAt false policyL579k18h18 18 18 95744 40195 80390 :=
  ChainAt.cons partL579k18h18_35 (ChainAt.cons partL579k18h18_36 (ChainAt.cons partL579k18h18_37 (ChainAt.cons partL579k18h18_38 (ChainAt.cons partL579k18h18_39 (ChainAt.cons partL579k18h18_40 (ChainAt.cons partL579k18h18_41 (ChainAt.cons partL579k18h18_42 (ChainAt.cons partL579k18h18_43 (ChainAt.cons partL579k18h18_44 (ChainAt.cons partL579k18h18_45 (ChainAt.cons partL579k18h18_46 (ChainAt.cons partL579k18h18_47 (ChainAt.cons partL579k18h18_48 (chainL579k18h18_49))))))))))))))

private theorem chainL579k18h18_26 : ChainAt false policyL579k18h18 18 18 95744 0 80390 :=
  ChainAt.split (mid:=40195) (chainL579k18h18_27) (chainL579k18h18_35)

private theorem partL579k18h18_50 : entry false policyL579k18h18 18 18 106650 103544 5 1207907 80390 160781 = true := by
  decide +kernel

private theorem partL579k18h18_51 : entry false policyL579k18h18 18 18 103544 101695 5 1183819 80390 160781 = true := by
  decide +kernel

private theorem partL579k18h18_52 : entry false policyL579k18h18 18 18 101695 100489 5 1169205 80390 160781 = true := by
  decide +kernel

private theorem partL579k18h18_53 : entry false policyL579k18h18 18 18 100489 99553 5 1159557 80390 160781 = true := by
  decide +kernel

private theorem partL579k18h18_54 : entry false policyL579k18h18 18 18 99553 98955 5 1152005 80390 160781 = true := by
  decide +kernel

private theorem partL579k18h18_55 : entry false policyL579k18h18 18 18 98955 98613 5 1147151 80390 160781 = true := by
  decide +kernel

private theorem partL579k18h18_57 : entry false policyL579k18h18 18 18 98613 95997 5 1144363 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_58 : entry false policyL579k18h18 18 18 95997 94285 5 1122771 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_59 : entry false policyL579k18h18 18 18 94285 93217 5 1108373 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_60 : entry false policyL579k18h18 18 18 93217 92544 5 1099279 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_61 : entry false policyL579k18h18 18 18 92544 91999 5 1093503 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_62 : entry false policyL579k18h18 18 18 91999 91653 5 1088799 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_63 : entry false policyL579k18h18 18 18 91653 91414 5 1085801 80390 120585 = true := by
  decide +kernel

private theorem partL579k18h18_65 : entry false policyL579k18h18 18 18 91414 89744 5 1083723 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_66 : entry false policyL579k18h18 18 18 89744 87816 4 399551468626 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_67 : entry false policyL579k18h18 18 18 87816 85284 4 407079458942 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_68 : entry false policyL579k18h18 18 18 85284 81912 4 417007445748 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_69 : entry false policyL579k18h18 18 18 81912 77465 4 430305427254 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_70 : entry false policyL579k18h18 18 18 77465 71582 4 447977401044 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_71 : entry false policyL579k18h18 18 18 71582 63745 4 471597362552 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_72 : entry false policyL579k18h18 18 18 63745 53211 4 503509302346 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_73 : entry false policyL579k18h18 18 18 53211 38715 5 504601152736 80390 100487 = true := by
  decide +kernel

private theorem partL579k18h18_74 : entry false policyL579k18h18 18 18 38715 7012 5 565080775956 80390 100487 = true := by
  decide +kernel

private theorem chainL579k18h18_75 : ChainAt false policyL579k18h18 18 18 7012 80390 100487 :=
  ChainAt.close (by decide +kernel : min 100487 (Maple.exteriorCost 7012) < 80390)

private theorem chainL579k18h18_71 : ChainAt false policyL579k18h18 18 18 71582 80390 100487 :=
  ChainAt.cons partL579k18h18_71 (ChainAt.cons partL579k18h18_72 (ChainAt.cons partL579k18h18_73 (ChainAt.cons partL579k18h18_74 (chainL579k18h18_75))))

private theorem partL579k18h18_76 : entry false policyL579k18h18 18 18 91414 89566 5 1040619 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_77 : entry false policyL579k18h18 18 18 89566 88293 5 1022747 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_78 : entry false policyL579k18h18 18 18 88293 87395 5 1010205 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_79 : entry false policyL579k18h18 18 18 87395 86711 4 335353336590 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_80 : entry false policyL579k18h18 18 18 86711 85750 4 338005332344 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_81 : entry false policyL579k18h18 18 18 85750 84489 4 341741326286 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_82 : entry false policyL579k18h18 18 18 84489 82802 4 346651318154 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_83 : entry false policyL579k18h18 18 18 82802 80579 4 353237306938 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_84 : entry false policyL579k18h18 18 18 80579 77651 4 361951291528 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_85 : entry false policyL579k18h18 18 18 77651 73726 4 373483270000 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_86 : entry false policyL579k18h18 18 18 73726 68501 4 389049238600 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_87 : entry false policyL579k18h18 18 18 68501 61349 5 369073150194 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_88 : entry false policyL579k18h18 18 18 61349 50900 5 397461068934 100487 120585 = true := by
  decide +kernel

private theorem partL579k18h18_89 : entry false policyL579k18h18 18 18 50900 29797 5 439676869760 100487 120585 = true := by
  decide +kernel

private theorem chainL579k18h18_90 : ChainAt false policyL579k18h18 18 18 29797 100487 120585 :=
  ChainAt.close (by decide +kernel : min 120585 (Maple.exteriorCost 29797) < 100487)

private theorem chainL579k18h18_82 : ChainAt false policyL579k18h18 18 18 84489 100487 120585 :=
  ChainAt.cons partL579k18h18_82 (ChainAt.cons partL579k18h18_83 (ChainAt.cons partL579k18h18_84 (ChainAt.cons partL579k18h18_85 (ChainAt.cons partL579k18h18_86 (ChainAt.cons partL579k18h18_87 (ChainAt.cons partL579k18h18_88 (ChainAt.cons partL579k18h18_89 (chainL579k18h18_90))))))))

private theorem chainL579k18h18_64 : ChainAt false policyL579k18h18 18 18 91414 80390 120585 :=
  ChainAt.split (mid:=100487) (ChainAt.cons partL579k18h18_65 (ChainAt.cons partL579k18h18_66 (ChainAt.cons partL579k18h18_67 (ChainAt.cons partL579k18h18_68 (ChainAt.cons partL579k18h18_69 (ChainAt.cons partL579k18h18_70 (chainL579k18h18_71))))))) (ChainAt.cons partL579k18h18_76 (ChainAt.cons partL579k18h18_77 (ChainAt.cons partL579k18h18_78 (ChainAt.cons partL579k18h18_79 (ChainAt.cons partL579k18h18_80 (ChainAt.cons partL579k18h18_81 (chainL579k18h18_82)))))))

private theorem chainL579k18h18_57 : ChainAt false policyL579k18h18 18 18 98613 80390 120585 :=
  ChainAt.cons partL579k18h18_57 (ChainAt.cons partL579k18h18_58 (ChainAt.cons partL579k18h18_59 (ChainAt.cons partL579k18h18_60 (ChainAt.cons partL579k18h18_61 (ChainAt.cons partL579k18h18_62 (ChainAt.cons partL579k18h18_63 (chainL579k18h18_64)))))))

private theorem partL579k18h18_91 : entry false policyL579k18h18 18 18 98613 95749 5 1064005 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_92 : entry false policyL579k18h18 18 18 95749 93696 5 1035547 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_93 : entry false policyL579k18h18 18 18 93696 92266 5 1014499 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_94 : entry false policyL579k18h18 18 18 92266 91111 5 999493 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_95 : entry false policyL579k18h18 18 18 91111 90241 5 987151 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_96 : entry false policyL579k18h18 18 18 90241 89592 5 977717 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_97 : entry false policyL579k18h18 18 18 89592 89126 5 970599 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_98 : entry false policyL579k18h18 18 18 89126 88811 5 965445 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_99 : entry false policyL579k18h18 18 18 88811 88574 5 961939 120585 160781 = true := by
  decide +kernel

private theorem partL579k18h18_101 : entry false policyL579k18h18 18 18 88574 86939 5 959291 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_102 : entry false policyL579k18h18 18 18 86939 85697 5 940747 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_103 : entry false policyL579k18h18 18 18 85697 84799 5 926323 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_104 : entry false policyL579k18h18 18 18 84799 84011 5 915701 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_105 : entry false policyL579k18h18 18 18 84011 83379 5 906239 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_106 : entry false policyL579k18h18 18 18 83379 82942 5 898553 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_107 : entry false policyL579k18h18 18 18 82942 82354 5 240375133558 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_108 : entry false policyL579k18h18 18 18 82354 81519 5 242611128498 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_109 : entry false policyL579k18h18 18 18 81519 80383 5 245791121174 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_110 : entry false policyL579k18h18 18 18 80383 78816 5 250123110928 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_111 : entry false policyL579k18h18 18 18 78816 76593 5 256117096228 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_112 : entry false policyL579k18h18 18 18 76593 73298 5 264647074102 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_113 : entry false policyL579k18h18 18 18 73298 68619 5 277355038030 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_114 : entry false policyL579k18h18 18 18 68619 61590 5 295538977696 120585 140683 = true := by
  decide +kernel

private theorem partL579k18h18_115 : entry false policyL579k18h18 18 18 61590 47595 5 323160848774 120585 140683 = true := by
  decide +kernel

private theorem chainL579k18h18_116 : ChainAt false policyL579k18h18 18 18 47595 120585 140683 :=
  ChainAt.close (by decide +kernel : min 140683 (Maple.exteriorCost 47595) < 120585)

private theorem chainL579k18h18_105 : ChainAt false policyL579k18h18 18 18 84011 120585 140683 :=
  ChainAt.cons partL579k18h18_105 (ChainAt.cons partL579k18h18_106 (ChainAt.cons partL579k18h18_107 (ChainAt.cons partL579k18h18_108 (ChainAt.cons partL579k18h18_109 (ChainAt.cons partL579k18h18_110 (ChainAt.cons partL579k18h18_111 (ChainAt.cons partL579k18h18_112 (ChainAt.cons partL579k18h18_113 (ChainAt.cons partL579k18h18_114 (ChainAt.cons partL579k18h18_115 (chainL579k18h18_116)))))))))))

private theorem partL579k18h18_117 : entry false policyL579k18h18 18 18 88574 85798 5 893883 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_118 : entry false policyL579k18h18 18 18 85798 83458 5 856255 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_119 : entry false policyL579k18h18 18 18 83458 81214 5 822493 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_120 : entry false policyL579k18h18 18 18 81214 79152 5 787995 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_121 : entry false policyL579k18h18 18 18 79152 77121 5 182740936802 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_122 : entry false policyL579k18h18 18 18 77121 73848 5 190458908508 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_123 : entry false policyL579k18h18 18 18 73848 68609 5 202958855626 140683 160781 = true := by
  decide +kernel

private theorem partL579k18h18_124 : entry false policyL579k18h18 18 18 68609 56077 5 223124734820 140683 160781 = true := by
  decide +kernel

private theorem chainL579k18h18_125 : ChainAt false policyL579k18h18 18 18 56077 140683 160781 :=
  ChainAt.close (by decide +kernel : min 160781 (Maple.exteriorCost 56077) < 140683)

private theorem chainL579k18h18_121 : ChainAt false policyL579k18h18 18 18 79152 140683 160781 :=
  ChainAt.cons partL579k18h18_121 (ChainAt.cons partL579k18h18_122 (ChainAt.cons partL579k18h18_123 (ChainAt.cons partL579k18h18_124 (chainL579k18h18_125))))

private theorem chainL579k18h18_100 : ChainAt false policyL579k18h18 18 18 88574 120585 160781 :=
  ChainAt.split (mid:=140683) (ChainAt.cons partL579k18h18_101 (ChainAt.cons partL579k18h18_102 (ChainAt.cons partL579k18h18_103 (ChainAt.cons partL579k18h18_104 (chainL579k18h18_105))))) (ChainAt.cons partL579k18h18_117 (ChainAt.cons partL579k18h18_118 (ChainAt.cons partL579k18h18_119 (ChainAt.cons partL579k18h18_120 (chainL579k18h18_121)))))

private theorem chainL579k18h18_91 : ChainAt false policyL579k18h18 18 18 98613 120585 160781 :=
  ChainAt.cons partL579k18h18_91 (ChainAt.cons partL579k18h18_92 (ChainAt.cons partL579k18h18_93 (ChainAt.cons partL579k18h18_94 (ChainAt.cons partL579k18h18_95 (ChainAt.cons partL579k18h18_96 (ChainAt.cons partL579k18h18_97 (ChainAt.cons partL579k18h18_98 (ChainAt.cons partL579k18h18_99 (chainL579k18h18_100)))))))))

private theorem chainL579k18h18_56 : ChainAt false policyL579k18h18 18 18 98613 80390 160781 :=
  ChainAt.split (mid:=120585) (chainL579k18h18_57) (chainL579k18h18_91)

private theorem chainL579k18h18_19 : ChainAt false policyL579k18h18 18 18 106650 0 160781 :=
  ChainAt.split (mid:=80390) (ChainAt.cons partL579k18h18_20 (ChainAt.cons partL579k18h18_21 (ChainAt.cons partL579k18h18_22 (ChainAt.cons partL579k18h18_23 (ChainAt.cons partL579k18h18_24 (ChainAt.cons partL579k18h18_25 (chainL579k18h18_26))))))) (ChainAt.cons partL579k18h18_50 (ChainAt.cons partL579k18h18_51 (ChainAt.cons partL579k18h18_52 (ChainAt.cons partL579k18h18_53 (ChainAt.cons partL579k18h18_54 (ChainAt.cons partL579k18h18_55 (chainL579k18h18_56)))))))

private theorem chainL579k18h18_13 : ChainAt false policyL579k18h18 18 18 113222 0 160781 :=
  ChainAt.cons partL579k18h18_13 (ChainAt.cons partL579k18h18_14 (ChainAt.cons partL579k18h18_15 (ChainAt.cons partL579k18h18_16 (ChainAt.cons partL579k18h18_17 (ChainAt.cons partL579k18h18_18 (chainL579k18h18_19))))))

private theorem partL579k18h18_126 : entry false policyL579k18h18 18 18 134930 125103 4 1313019 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_127 : entry false policyL579k18h18 18 18 125103 118785 5 1229951 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_128 : entry false policyL579k18h18 18 18 118785 113537 5 1172255 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_129 : entry false policyL579k18h18 18 18 113537 108926 5 1121155 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_130 : entry false policyL579k18h18 18 18 108926 104937 5 1073385 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_131 : entry false policyL579k18h18 18 18 104937 101128 5 1029451 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_132 : entry false policyL579k18h18 18 18 101128 97696 5 984773 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_133 : entry false policyL579k18h18 18 18 97696 94215 5 941751 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_134 : entry false policyL579k18h18 18 18 94215 90755 5 894805 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_135 : entry false policyL579k18h18 18 18 90755 86915 5 843951 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_136 : entry false policyL579k18h18 18 18 86915 82593 5 780919 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_137 : entry false policyL579k18h18 18 18 82593 77040 5 697421 160781 1000000 = true := by
  decide +kernel

private theorem partL579k18h18_138 : entry false policyL579k18h18 18 18 77040 68022 5 119196667414 160781 1000000 = true := by
  decide +kernel

private theorem chainL579k18h18_139 : ChainAt false policyL579k18h18 18 18 68022 160781 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 68022) < 160781)

private theorem chainL579k18h18_130 : ChainAt false policyL579k18h18 18 18 108926 160781 1000000 :=
  ChainAt.cons partL579k18h18_130 (ChainAt.cons partL579k18h18_131 (ChainAt.cons partL579k18h18_132 (ChainAt.cons partL579k18h18_133 (ChainAt.cons partL579k18h18_134 (ChainAt.cons partL579k18h18_135 (ChainAt.cons partL579k18h18_136 (ChainAt.cons partL579k18h18_137 (ChainAt.cons partL579k18h18_138 (chainL579k18h18_139)))))))))

private theorem chainL579k18h18_8 : ChainAt false policyL579k18h18 18 18 134930 0 1000000 :=
  ChainAt.split (mid:=160781) (ChainAt.cons partL579k18h18_9 (ChainAt.cons partL579k18h18_10 (ChainAt.cons partL579k18h18_11 (ChainAt.cons partL579k18h18_12 (chainL579k18h18_13))))) (ChainAt.cons partL579k18h18_126 (ChainAt.cons partL579k18h18_127 (ChainAt.cons partL579k18h18_128 (ChainAt.cons partL579k18h18_129 (chainL579k18h18_130)))))

private theorem coverL579k18h18 : Covers false policyL579k18h18 18 18 :=
  ChainAt.cons partL579k18h18_0 (ChainAt.cons partL579k18h18_1 (ChainAt.cons partL579k18h18_2 (ChainAt.cons partL579k18h18_3 (ChainAt.cons partL579k18h18_4 (ChainAt.cons partL579k18h18_5 (ChainAt.cons partL579k18h18_6 (ChainAt.cons partL579k18h18_7 (chainL579k18h18_8))))))))

theorem rangeL579k18h18 : Section 579 582 18 18 :=
  section_of (p:=10268) (u:=103790) (P:=42867) coverL579k18h18 tollL579k18h18 gainL579k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
