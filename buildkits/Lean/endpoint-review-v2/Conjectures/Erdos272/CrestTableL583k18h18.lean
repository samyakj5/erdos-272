module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 583 to 589, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL583k18h18 : Mid.Policy := ⟨583, 589, 8, 5, 10270, 103481, false⟩

private theorem gainL583k18h18 : WorstPoint.Gram.checkGain true 17 42636 583 7 = true := by
  decide +kernel

private theorem tollL583k18h18 : WorstPoint.crestToll policyL583k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL583k18h18_0 : entry false policyL583k18h18 18 18 254000 166025 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_1 : entry false policyL583k18h18 18 18 166025 150217 4 1633359 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_2 : entry false policyL583k18h18 18 18 150217 142533 4 1553825 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_3 : entry false policyL583k18h18 18 18 142533 138570 4 1513653 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_4 : entry false policyL583k18h18 18 18 138570 136746 4 1492511 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_5 : entry false policyL583k18h18 18 18 136746 135917 4 1482679 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_6 : entry false policyL583k18h18 18 18 135917 135362 4 1478189 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_7 : entry false policyL583k18h18 18 18 135362 135113 4 1475175 0 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_9 : entry false policyL583k18h18 18 18 135113 126125 4 1473821 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_10 : entry false policyL583k18h18 18 18 126125 122652 4 1424075 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_11 : entry false policyL583k18h18 18 18 122652 117138 4 1404381 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_12 : entry false policyL583k18h18 18 18 117138 113038 5 1372529 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_13 : entry false policyL583k18h18 18 18 113038 110438 5 1348357 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_14 : entry false policyL583k18h18 18 18 110438 108920 5 1332801 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_15 : entry false policyL583k18h18 18 18 108920 108035 5 1323633 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_16 : entry false policyL583k18h18 18 18 108035 107564 5 1318259 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_17 : entry false policyL583k18h18 18 18 107564 107317 5 1315391 0 161050 = true := by
  decide +kernel

private theorem partL583k18h18_19 : entry false policyL583k18h18 18 18 107317 102512 5 1313883 0 80525 = true := by
  decide +kernel

private theorem partL583k18h18_20 : entry false policyL583k18h18 18 18 102512 99530 5 1284211 0 80525 = true := by
  decide +kernel

private theorem partL583k18h18_21 : entry false policyL583k18h18 18 18 99530 97782 5 1265447 0 80525 = true := by
  decide +kernel

private theorem partL583k18h18_22 : entry false policyL583k18h18 18 18 97782 96678 5 1254317 0 80525 = true := by
  decide +kernel

private theorem partL583k18h18_23 : entry false policyL583k18h18 18 18 96678 95962 5 1247235 0 80525 = true := by
  decide +kernel

private theorem partL583k18h18_24 : entry false policyL583k18h18 18 18 95962 95545 5 1242621 0 80525 = true := by
  decide +kernel

private theorem partL583k18h18_26 : entry false policyL583k18h18 18 18 95545 92506 5 1239927 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_27 : entry false policyL583k18h18 18 18 92506 88638 4 687993908094 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_28 : entry false policyL583k18h18 18 18 88638 83430 4 703695898090 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_29 : entry false policyL583k18h18 18 18 83430 76449 4 725035883916 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_30 : entry false policyL583k18h18 18 18 76449 67109 4 754015863502 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_31 : entry false policyL583k18h18 18 18 67109 54659 4 793489833216 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_32 : entry false policyL583k18h18 18 18 54659 37945 4 847437786118 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_33 : entry false policyL583k18h18 18 18 37945 13563 4 782690 0 40262 = true := by
  decide +kernel

private theorem partL583k18h18_34 : entry false policyL583k18h18 18 18 13563 0 2 469352 0 40262 = true := by
  decide +kernel

private theorem chainL583k18h18_27 : ChainAt false policyL583k18h18 18 18 92506 0 40262 :=
  ChainAt.cons partL583k18h18_27 (ChainAt.cons partL583k18h18_28 (ChainAt.cons partL583k18h18_29 (ChainAt.cons partL583k18h18_30 (ChainAt.cons partL583k18h18_31 (ChainAt.cons partL583k18h18_32 (ChainAt.cons partL583k18h18_33 (ChainAt.endAt partL583k18h18_34)))))))

private theorem partL583k18h18_35 : entry false policyL583k18h18 18 18 95545 93470 5 1185447 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_36 : entry false policyL583k18h18 18 18 93470 92202 5 1170271 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_37 : entry false policyL583k18h18 18 18 92202 91447 5 1160893 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_38 : entry false policyL583k18h18 18 18 91447 90887 5 1155269 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_39 : entry false policyL583k18h18 18 18 90887 90546 5 1151079 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_40 : entry false policyL583k18h18 18 18 90546 90316 5 1148519 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_41 : entry false policyL583k18h18 18 18 90316 90079 4 545489692276 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_42 : entry false policyL583k18h18 18 18 90079 89788 4 546431691432 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_43 : entry false policyL583k18h18 18 18 89788 89367 4 547587690392 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_44 : entry false policyL583k18h18 18 18 89367 88792 4 549263688882 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_45 : entry false policyL583k18h18 18 18 88792 88071 4 551551686804 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_46 : entry false policyL583k18h18 18 18 88071 87119 4 554427684178 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_47 : entry false policyL583k18h18 18 18 87119 85921 4 558229680672 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_48 : entry false policyL583k18h18 18 18 85921 84288 4 563025676196 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_49 : entry false policyL583k18h18 18 18 84288 82169 4 569579669978 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_50 : entry false policyL583k18h18 18 18 82169 79465 4 578117661696 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_51 : entry false policyL583k18h18 18 18 79465 75968 4 589067650766 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_52 : entry false policyL583k18h18 18 18 75968 71412 4 603317635970 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_53 : entry false policyL583k18h18 18 18 71412 65543 4 622041615460 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_54 : entry false policyL583k18h18 18 18 65543 57949 4 646431586664 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_55 : entry false policyL583k18h18 18 18 57949 48060 4 678459544524 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_56 : entry false policyL583k18h18 18 18 48060 33049 4 757346 40262 80525 = true := by
  decide +kernel

private theorem partL583k18h18_57 : entry false policyL583k18h18 18 18 33049 6622 4 545740 40262 80525 = true := by
  decide +kernel

private theorem chainL583k18h18_58 : ChainAt false policyL583k18h18 18 18 6622 40262 80525 :=
  ChainAt.close (by decide +kernel : min 80525 (Maple.exteriorCost 6622) < 40262)

private theorem chainL583k18h18_50 : ChainAt false policyL583k18h18 18 18 82169 40262 80525 :=
  ChainAt.cons partL583k18h18_50 (ChainAt.cons partL583k18h18_51 (ChainAt.cons partL583k18h18_52 (ChainAt.cons partL583k18h18_53 (ChainAt.cons partL583k18h18_54 (ChainAt.cons partL583k18h18_55 (ChainAt.cons partL583k18h18_56 (ChainAt.cons partL583k18h18_57 (chainL583k18h18_58))))))))

private theorem chainL583k18h18_36 : ChainAt false policyL583k18h18 18 18 93470 40262 80525 :=
  ChainAt.cons partL583k18h18_36 (ChainAt.cons partL583k18h18_37 (ChainAt.cons partL583k18h18_38 (ChainAt.cons partL583k18h18_39 (ChainAt.cons partL583k18h18_40 (ChainAt.cons partL583k18h18_41 (ChainAt.cons partL583k18h18_42 (ChainAt.cons partL583k18h18_43 (ChainAt.cons partL583k18h18_44 (ChainAt.cons partL583k18h18_45 (ChainAt.cons partL583k18h18_46 (ChainAt.cons partL583k18h18_47 (ChainAt.cons partL583k18h18_48 (ChainAt.cons partL583k18h18_49 (chainL583k18h18_50))))))))))))))

private theorem chainL583k18h18_25 : ChainAt false policyL583k18h18 18 18 95545 0 80525 :=
  ChainAt.split (mid:=40262) (ChainAt.cons partL583k18h18_26 (chainL583k18h18_27)) (ChainAt.cons partL583k18h18_35 (chainL583k18h18_36))

private theorem partL583k18h18_59 : entry false policyL583k18h18 18 18 107317 104273 5 1212803 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_60 : entry false policyL583k18h18 18 18 104273 102005 5 1189309 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_61 : entry false policyL583k18h18 18 18 102005 100664 5 1171447 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_62 : entry false policyL583k18h18 18 18 100664 99767 5 1160735 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_63 : entry false policyL583k18h18 18 18 99767 99157 5 1153505 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_64 : entry false policyL583k18h18 18 18 99157 98586 5 1148559 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_65 : entry false policyL583k18h18 18 18 98586 98229 5 1143905 80525 161050 = true := by
  decide +kernel

private theorem partL583k18h18_67 : entry false policyL583k18h18 18 18 98229 95602 5 1140985 80525 120787 = true := by
  decide +kernel

private theorem partL583k18h18_68 : entry false policyL583k18h18 18 18 95602 93907 5 1119219 80525 120787 = true := by
  decide +kernel

private theorem partL583k18h18_69 : entry false policyL583k18h18 18 18 93907 92802 5 1104907 80525 120787 = true := by
  decide +kernel

private theorem partL583k18h18_70 : entry false policyL583k18h18 18 18 92802 92102 5 1095459 80525 120787 = true := by
  decide +kernel

private theorem partL583k18h18_71 : entry false policyL583k18h18 18 18 92102 91562 5 1089423 80525 120787 = true := by
  decide +kernel

private theorem partL583k18h18_72 : entry false policyL583k18h18 18 18 91562 91209 5 1084741 80525 120787 = true := by
  decide +kernel

private theorem partL583k18h18_74 : entry false policyL583k18h18 18 18 91209 89454 5 1081667 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_75 : entry false policyL583k18h18 18 18 89454 88241 5 1066227 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_76 : entry false policyL583k18h18 18 18 88241 87254 4 404893460292 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_77 : entry false policyL583k18h18 18 18 87254 85929 4 408753455244 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_78 : entry false policyL583k18h18 18 18 85929 84128 4 413947448336 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_79 : entry false policyL583k18h18 18 18 84128 81751 4 421029438692 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_80 : entry false policyL583k18h18 18 18 81751 78592 4 430415425488 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_81 : entry false policyL583k18h18 18 18 78592 74380 4 442955407020 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_82 : entry false policyL583k18h18 18 18 74380 68760 4 459799380544 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_83 : entry false policyL583k18h18 18 18 68760 61211 4 482497341246 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_84 : entry false policyL583k18h18 18 18 61211 50965 4 513403278890 80525 100656 = true := by
  decide +kernel

private theorem partL583k18h18_85 : entry false policyL583k18h18 18 18 50965 36356 4 608608 80525 100656 = true := by
  decide +kernel

private theorem chainL583k18h18_86 : ChainAt false policyL583k18h18 18 18 36356 80525 100656 :=
  ChainAt.close (by decide +kernel : min 100656 (Maple.exteriorCost 36356) < 80525)

private theorem chainL583k18h18_81 : ChainAt false policyL583k18h18 18 18 78592 80525 100656 :=
  ChainAt.cons partL583k18h18_81 (ChainAt.cons partL583k18h18_82 (ChainAt.cons partL583k18h18_83 (ChainAt.cons partL583k18h18_84 (ChainAt.cons partL583k18h18_85 (chainL583k18h18_86)))))

private theorem partL583k18h18_87 : entry false policyL583k18h18 18 18 91209 89237 5 1038265 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_88 : entry false policyL583k18h18 18 18 89237 87875 5 1019115 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_89 : entry false policyL583k18h18 18 18 87875 86938 5 1005623 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_90 : entry false policyL583k18h18 18 18 86938 86280 5 996207 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_91 : entry false policyL583k18h18 18 18 86280 85837 5 989527 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_92 : entry false policyL583k18h18 18 18 85837 85473 5 984997 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_93 : entry false policyL583k18h18 18 18 85473 85225 5 981255 100656 120787 = true := by
  decide +kernel

private theorem partL583k18h18_95 : entry false policyL583k18h18 18 18 85225 82681 4 343137321832 100656 110721 = true := by
  decide +kernel

private theorem partL583k18h18_96 : entry false policyL583k18h18 18 18 82681 79222 4 353063304996 100656 110721 = true := by
  decide +kernel

private theorem partL583k18h18_97 : entry false policyL583k18h18 18 18 79222 74546 4 366639280566 100656 110721 = true := by
  decide +kernel

private theorem partL583k18h18_98 : entry false policyL583k18h18 18 18 74546 68123 4 385137244188 100656 110721 = true := by
  decide +kernel

private theorem partL583k18h18_99 : entry false policyL583k18h18 18 18 68123 59214 4 410825185950 100656 110721 = true := by
  decide +kernel

private theorem partL583k18h18_100 : entry false policyL583k18h18 18 18 59214 46177 5 405353037612 100656 110721 = true := by
  decide +kernel

private theorem chainL583k18h18_101 : ChainAt false policyL583k18h18 18 18 46177 100656 110721 :=
  ChainAt.close (by decide +kernel : min 110721 (Maple.exteriorCost 46177) < 100656)

private theorem partL583k18h18_102 : entry false policyL583k18h18 18 18 85225 83532 4 306587257396 110721 120787 = true := by
  decide +kernel

private theorem partL583k18h18_103 : entry false policyL583k18h18 18 18 83532 81211 4 313157245060 110721 120787 = true := by
  decide +kernel

private theorem partL583k18h18_104 : entry false policyL583k18h18 18 18 81211 78060 4 322197227328 110721 120787 = true := by
  decide +kernel

private theorem partL583k18h18_105 : entry false policyL583k18h18 18 18 78060 73748 4 334537201540 110721 120787 = true := by
  decide +kernel

private theorem partL583k18h18_106 : entry false policyL583k18h18 18 18 73748 67774 4 351543162358 110721 120787 = true := by
  decide +kernel

private theorem partL583k18h18_107 : entry false policyL583k18h18 18 18 67774 59229 5 334599057198 110721 120787 = true := by
  decide +kernel

private theorem partL583k18h18_108 : entry false policyL583k18h18 18 18 59229 45674 5 368442926460 110721 120787 = true := by
  decide +kernel

private theorem chainL583k18h18_109 : ChainAt false policyL583k18h18 18 18 45674 110721 120787 :=
  ChainAt.close (by decide +kernel : min 120787 (Maple.exteriorCost 45674) < 110721)

private theorem chainL583k18h18_94 : ChainAt false policyL583k18h18 18 18 85225 100656 120787 :=
  ChainAt.split (mid:=110721) (ChainAt.cons partL583k18h18_95 (ChainAt.cons partL583k18h18_96 (ChainAt.cons partL583k18h18_97 (ChainAt.cons partL583k18h18_98 (ChainAt.cons partL583k18h18_99 (ChainAt.cons partL583k18h18_100 (chainL583k18h18_101))))))) (ChainAt.cons partL583k18h18_102 (ChainAt.cons partL583k18h18_103 (ChainAt.cons partL583k18h18_104 (ChainAt.cons partL583k18h18_105 (ChainAt.cons partL583k18h18_106 (ChainAt.cons partL583k18h18_107 (ChainAt.cons partL583k18h18_108 (chainL583k18h18_109))))))))

private theorem chainL583k18h18_73 : ChainAt false policyL583k18h18 18 18 91209 80525 120787 :=
  ChainAt.split (mid:=100656) (ChainAt.cons partL583k18h18_74 (ChainAt.cons partL583k18h18_75 (ChainAt.cons partL583k18h18_76 (ChainAt.cons partL583k18h18_77 (ChainAt.cons partL583k18h18_78 (ChainAt.cons partL583k18h18_79 (ChainAt.cons partL583k18h18_80 (chainL583k18h18_81)))))))) (ChainAt.cons partL583k18h18_87 (ChainAt.cons partL583k18h18_88 (ChainAt.cons partL583k18h18_89 (ChainAt.cons partL583k18h18_90 (ChainAt.cons partL583k18h18_91 (ChainAt.cons partL583k18h18_92 (ChainAt.cons partL583k18h18_93 (chainL583k18h18_94))))))))

private theorem chainL583k18h18_67 : ChainAt false policyL583k18h18 18 18 98229 80525 120787 :=
  ChainAt.cons partL583k18h18_67 (ChainAt.cons partL583k18h18_68 (ChainAt.cons partL583k18h18_69 (ChainAt.cons partL583k18h18_70 (ChainAt.cons partL583k18h18_71 (ChainAt.cons partL583k18h18_72 (chainL583k18h18_73))))))

private theorem partL583k18h18_110 : entry false policyL583k18h18 18 18 98229 95381 5 1059779 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_111 : entry false policyL583k18h18 18 18 95381 93249 5 1031317 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_112 : entry false policyL583k18h18 18 18 93249 91819 5 1009315 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_113 : entry false policyL583k18h18 18 18 91819 90582 5 994197 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_114 : entry false policyL583k18h18 18 18 90582 89710 5 980867 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_115 : entry false policyL583k18h18 18 18 89710 89055 5 971325 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_116 : entry false policyL583k18h18 18 18 89055 88559 5 964073 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_117 : entry false policyL583k18h18 18 18 88559 88221 5 958533 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_118 : entry false policyL583k18h18 18 18 88221 87977 5 954733 120787 161050 = true := by
  decide +kernel

private theorem partL583k18h18_120 : entry false policyL583k18h18 18 18 87977 86322 5 951977 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_121 : entry false policyL583k18h18 18 18 86322 85098 5 932991 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_122 : entry false policyL583k18h18 18 18 85098 84136 5 918607 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_123 : entry false policyL583k18h18 18 18 84136 83301 5 907081 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_124 : entry false policyL583k18h18 18 18 83301 82635 5 896913 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_125 : entry false policyL583k18h18 18 18 82635 82123 5 888687 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_126 : entry false policyL583k18h18 18 18 82123 81747 5 882291 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_127 : entry false policyL583k18h18 18 18 81747 81443 5 877553 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_128 : entry false policyL583k18h18 18 18 81443 81211 5 873695 120787 140918 = true := by
  decide +kernel

private theorem partL583k18h18_130 : entry false policyL583k18h18 18 18 81211 78777 4 285725156460 120787 130852 = true := by
  decide +kernel

private theorem partL583k18h18_131 : entry false policyL583k18h18 18 18 78777 75406 4 295205134002 120787 130852 = true := by
  decide +kernel

private theorem partL583k18h18_132 : entry false policyL583k18h18 18 18 75406 70593 5 268449059938 120787 130852 = true := by
  decide +kernel

private theorem partL583k18h18_133 : entry false policyL583k18h18 18 18 70593 63414 5 287077002852 120787 130852 = true := by
  decide +kernel

private theorem partL583k18h18_134 : entry false policyL583k18h18 18 18 63414 51862 5 315182886896 120787 130852 = true := by
  decide +kernel

private theorem chainL583k18h18_135 : ChainAt false policyL583k18h18 18 18 51862 120787 130852 :=
  ChainAt.close (by decide +kernel : min 130852 (Maple.exteriorCost 51862) < 120787)

private theorem partL583k18h18_136 : entry false policyL583k18h18 18 18 81211 79230 5 210063041888 130852 140918 = true := by
  decide +kernel

private theorem partL583k18h18_137 : entry false policyL583k18h18 18 18 79230 76342 5 217595020724 130852 140918 = true := by
  decide +kernel

private theorem partL583k18h18_138 : entry false policyL583k18h18 18 18 76342 71952 5 228624986936 130852 140918 = true := by
  decide +kernel

private theorem partL583k18h18_139 : entry false policyL583k18h18 18 18 71952 65241 5 245504926538 130852 140918 = true := by
  decide +kernel

private theorem partL583k18h18_140 : entry false policyL583k18h18 18 18 65241 53513 5 271576792778 130852 140918 = true := by
  decide +kernel

private theorem chainL583k18h18_141 : ChainAt false policyL583k18h18 18 18 53513 130852 140918 :=
  ChainAt.close (by decide +kernel : min 140918 (Maple.exteriorCost 53513) < 130852)

private theorem chainL583k18h18_129 : ChainAt false policyL583k18h18 18 18 81211 120787 140918 :=
  ChainAt.split (mid:=130852) (ChainAt.cons partL583k18h18_130 (ChainAt.cons partL583k18h18_131 (ChainAt.cons partL583k18h18_132 (ChainAt.cons partL583k18h18_133 (ChainAt.cons partL583k18h18_134 (chainL583k18h18_135)))))) (ChainAt.cons partL583k18h18_136 (ChainAt.cons partL583k18h18_137 (ChainAt.cons partL583k18h18_138 (ChainAt.cons partL583k18h18_139 (ChainAt.cons partL583k18h18_140 (chainL583k18h18_141))))))

private theorem chainL583k18h18_124 : ChainAt false policyL583k18h18 18 18 83301 120787 140918 :=
  ChainAt.cons partL583k18h18_124 (ChainAt.cons partL583k18h18_125 (ChainAt.cons partL583k18h18_126 (ChainAt.cons partL583k18h18_127 (ChainAt.cons partL583k18h18_128 (chainL583k18h18_129)))))

private theorem partL583k18h18_142 : entry false policyL583k18h18 18 18 87977 85081 5 885115 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_143 : entry false policyL583k18h18 18 18 85081 82655 5 845155 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_144 : entry false policyL583k18h18 18 18 82655 80268 5 809339 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_145 : entry false policyL583k18h18 18 18 80268 78031 5 771533 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_146 : entry false policyL583k18h18 18 18 78031 75897 5 733213 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_147 : entry false policyL583k18h18 18 18 75897 73365 5 194246887564 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_148 : entry false policyL583k18h18 18 18 73365 68892 5 203930844140 140918 161050 = true := by
  decide +kernel

private theorem partL583k18h18_149 : entry false policyL583k18h18 18 18 68892 58052 5 221146739644 140918 161050 = true := by
  decide +kernel

private theorem chainL583k18h18_150 : ChainAt false policyL583k18h18 18 18 58052 140918 161050 :=
  ChainAt.close (by decide +kernel : min 161050 (Maple.exteriorCost 58052) < 140918)

private theorem chainL583k18h18_146 : ChainAt false policyL583k18h18 18 18 78031 140918 161050 :=
  ChainAt.cons partL583k18h18_146 (ChainAt.cons partL583k18h18_147 (ChainAt.cons partL583k18h18_148 (ChainAt.cons partL583k18h18_149 (chainL583k18h18_150))))

private theorem chainL583k18h18_119 : ChainAt false policyL583k18h18 18 18 87977 120787 161050 :=
  ChainAt.split (mid:=140918) (ChainAt.cons partL583k18h18_120 (ChainAt.cons partL583k18h18_121 (ChainAt.cons partL583k18h18_122 (ChainAt.cons partL583k18h18_123 (chainL583k18h18_124))))) (ChainAt.cons partL583k18h18_142 (ChainAt.cons partL583k18h18_143 (ChainAt.cons partL583k18h18_144 (ChainAt.cons partL583k18h18_145 (chainL583k18h18_146)))))

private theorem chainL583k18h18_110 : ChainAt false policyL583k18h18 18 18 98229 120787 161050 :=
  ChainAt.cons partL583k18h18_110 (ChainAt.cons partL583k18h18_111 (ChainAt.cons partL583k18h18_112 (ChainAt.cons partL583k18h18_113 (ChainAt.cons partL583k18h18_114 (ChainAt.cons partL583k18h18_115 (ChainAt.cons partL583k18h18_116 (ChainAt.cons partL583k18h18_117 (ChainAt.cons partL583k18h18_118 (chainL583k18h18_119)))))))))

private theorem chainL583k18h18_66 : ChainAt false policyL583k18h18 18 18 98229 80525 161050 :=
  ChainAt.split (mid:=120787) (chainL583k18h18_67) (chainL583k18h18_110)

private theorem chainL583k18h18_18 : ChainAt false policyL583k18h18 18 18 107317 0 161050 :=
  ChainAt.split (mid:=80525) (ChainAt.cons partL583k18h18_19 (ChainAt.cons partL583k18h18_20 (ChainAt.cons partL583k18h18_21 (ChainAt.cons partL583k18h18_22 (ChainAt.cons partL583k18h18_23 (ChainAt.cons partL583k18h18_24 (chainL583k18h18_25))))))) (ChainAt.cons partL583k18h18_59 (ChainAt.cons partL583k18h18_60 (ChainAt.cons partL583k18h18_61 (ChainAt.cons partL583k18h18_62 (ChainAt.cons partL583k18h18_63 (ChainAt.cons partL583k18h18_64 (ChainAt.cons partL583k18h18_65 (chainL583k18h18_66))))))))

private theorem chainL583k18h18_13 : ChainAt false policyL583k18h18 18 18 113038 0 161050 :=
  ChainAt.cons partL583k18h18_13 (ChainAt.cons partL583k18h18_14 (ChainAt.cons partL583k18h18_15 (ChainAt.cons partL583k18h18_16 (ChainAt.cons partL583k18h18_17 (chainL583k18h18_18)))))

private theorem partL583k18h18_151 : entry false policyL583k18h18 18 18 135113 125233 4 1314125 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_152 : entry false policyL583k18h18 18 18 125233 118609 4 1230641 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_153 : entry false policyL583k18h18 18 18 118609 113428 5 1170059 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_154 : entry false policyL583k18h18 18 18 113428 108794 5 1119461 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_155 : entry false policyL583k18h18 18 18 108794 104694 5 1071301 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_156 : entry false policyL583k18h18 18 18 104694 100801 5 1025935 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_157 : entry false policyL583k18h18 18 18 100801 97286 5 979955 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_158 : entry false policyL583k18h18 18 18 97286 93716 5 935469 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_159 : entry false policyL583k18h18 18 18 93716 90047 5 886687 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_160 : entry false policyL583k18h18 18 18 90047 85948 5 831675 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_161 : entry false policyL583k18h18 18 18 85948 81210 5 762093 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_162 : entry false policyL583k18h18 18 18 81210 74865 5 664299 161050 1000000 = true := by
  decide +kernel

private theorem partL583k18h18_163 : entry false policyL583k18h18 18 18 74865 62941 5 126430566882 161050 1000000 = true := by
  decide +kernel

private theorem chainL583k18h18_164 : ChainAt false policyL583k18h18 18 18 62941 161050 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62941) < 161050)

private theorem chainL583k18h18_155 : ChainAt false policyL583k18h18 18 18 108794 161050 1000000 :=
  ChainAt.cons partL583k18h18_155 (ChainAt.cons partL583k18h18_156 (ChainAt.cons partL583k18h18_157 (ChainAt.cons partL583k18h18_158 (ChainAt.cons partL583k18h18_159 (ChainAt.cons partL583k18h18_160 (ChainAt.cons partL583k18h18_161 (ChainAt.cons partL583k18h18_162 (ChainAt.cons partL583k18h18_163 (chainL583k18h18_164)))))))))

private theorem chainL583k18h18_8 : ChainAt false policyL583k18h18 18 18 135113 0 1000000 :=
  ChainAt.split (mid:=161050) (ChainAt.cons partL583k18h18_9 (ChainAt.cons partL583k18h18_10 (ChainAt.cons partL583k18h18_11 (ChainAt.cons partL583k18h18_12 (chainL583k18h18_13))))) (ChainAt.cons partL583k18h18_151 (ChainAt.cons partL583k18h18_152 (ChainAt.cons partL583k18h18_153 (ChainAt.cons partL583k18h18_154 (chainL583k18h18_155)))))

private theorem coverL583k18h18 : Covers false policyL583k18h18 18 18 :=
  ChainAt.cons partL583k18h18_0 (ChainAt.cons partL583k18h18_1 (ChainAt.cons partL583k18h18_2 (ChainAt.cons partL583k18h18_3 (ChainAt.cons partL583k18h18_4 (ChainAt.cons partL583k18h18_5 (ChainAt.cons partL583k18h18_6 (ChainAt.cons partL583k18h18_7 (chainL583k18h18_8))))))))

theorem rangeL583k18h18 : Section 583 589 18 18 :=
  section_of (p:=10270) (u:=103481) (P:=42636) coverL583k18h18 tollL583k18h18 gainL583k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
