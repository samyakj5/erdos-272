module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 575 to 589, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP575k16h16 : Mid.Policy := ⟨575, 589, 29, 16, 9841, 97573, false⟩

private theorem gainextraP575k16h16 : WorstPoint.Gram.checkGain false 16 32468 575 15 = true := by
  decide +kernel

private theorem tollextraP575k16h16 : WorstPoint.crestToll policyextraP575k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP575k16h16_0 : entry false policyextraP575k16h16 16 16 254000 166405 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_1 : entry false policyextraP575k16h16 16 16 166405 140928 3 1635713 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_2 : entry false policyextraP575k16h16 16 16 140928 128222 4 1505617 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_3 : entry false policyextraP575k16h16 16 16 128222 120854 4 1436325 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_4 : entry false policyextraP575k16h16 16 16 120854 109154 4 1394565 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_5 : entry false policyextraP575k16h16 16 16 109154 98518 4 1325541 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_6 : entry false policyextraP575k16h16 16 16 98518 90678 4 1259505 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_7 : entry false policyextraP575k16h16 16 16 90678 85031 4 1208513 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_8 : entry false policyextraP575k16h16 16 16 85031 81119 4 1170405 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_9 : entry false policyextraP575k16h16 16 16 81119 78347 4 1143257 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_10 : entry false policyextraP575k16h16 16 16 78347 76480 4 1123623 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_11 : entry false policyextraP575k16h16 16 16 76480 75259 4 1110203 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_12 : entry false policyextraP575k16h16 16 16 75259 74426 4 1101337 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_13 : entry false policyextraP575k16h16 16 16 74426 73833 4 1095247 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_14 : entry false policyextraP575k16h16 16 16 73833 73441 4 1090891 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_15 : entry false policyextraP575k16h16 16 16 73441 73209 4 1088003 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_17 : entry false policyextraP575k16h16 16 16 73209 68364 4 1086289 0 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_18 : entry false policyextraP575k16h16 16 16 68364 65674 4 1049863 0 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_19 : entry false policyextraP575k16h16 16 16 65674 64132 4 1029079 0 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_20 : entry false policyextraP575k16h16 16 16 64132 63403 4 1016973 0 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_21 : entry false policyextraP575k16h16 16 16 63403 62942 4 1011201 0 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_22 : entry false policyextraP575k16h16 16 16 62942 62638 4 1007531 0 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_24 : entry false policyextraP575k16h16 16 16 62638 60062 4 1005105 0 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_25 : entry false policyextraP575k16h16 16 16 60062 58692 4 984303 0 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_26 : entry false policyextraP575k16h16 16 16 58692 57941 4 973059 0 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_27 : entry false policyextraP575k16h16 16 16 57941 57570 4 966839 0 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_28 : entry false policyextraP575k16h16 16 16 57570 57326 4 963751 0 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_29 : entry false policyextraP575k16h16 16 16 57326 57089 4 961715 0 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_31 : entry false policyextraP575k16h16 16 16 57089 55623 4 959735 0 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_32 : entry false policyextraP575k16h16 16 16 55623 54777 5 947383 0 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_33 : entry false policyextraP575k16h16 16 16 54777 54121 5 940181 0 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_34 : entry false policyextraP575k16h16 16 16 54121 53647 5 934559 0 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_35 : entry false policyextraP575k16h16 16 16 53647 53352 5 930475 0 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_37 : entry false policyextraP575k16h16 16 16 53352 52311 5 927925 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_38 : entry false policyextraP575k16h16 16 16 52311 51195 4 865397784260 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_39 : entry false policyextraP575k16h16 16 16 51195 49336 4 870361779414 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_40 : entry false policyextraP575k16h16 16 16 49336 46138 4 878659771128 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_41 : entry false policyextraP575k16h16 16 16 46138 40648 4 893025756216 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_42 : entry false policyextraP575k16h16 16 16 40648 31098 4 917963728416 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_43 : entry false policyextraP575k16h16 16 16 31098 14246 4 962213671598 0 9941 = true := by
  decide +kernel

private theorem partextraP575k16h16_44 : entry false policyextraP575k16h16 16 16 14246 0 2 481428 0 9941 = true := by
  decide +kernel

private theorem chainextraP575k16h16_41 : ChainAt false policyextraP575k16h16 16 16 46138 0 9941 :=
  ChainAt.cons partextraP575k16h16_41 (ChainAt.cons partextraP575k16h16_42 (ChainAt.cons partextraP575k16h16_43 (ChainAt.endAt partextraP575k16h16_44)))

private theorem partextraP575k16h16_45 : entry false policyextraP575k16h16 16 16 53352 52349 5 903941 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_46 : entry false policyextraP575k16h16 16 16 52349 51483 5 894775 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_47 : entry false policyextraP575k16h16 16 16 51483 50348 4 830383717164 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_48 : entry false policyextraP575k16h16 16 16 50348 48376 4 835407711600 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_49 : entry false policyextraP575k16h16 16 16 48376 45031 4 844171701650 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_50 : entry false policyextraP575k16h16 16 16 45031 39335 4 859133683866 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_51 : entry false policyextraP575k16h16 16 16 39335 29376 4 884905650560 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_52 : entry false policyextraP575k16h16 16 16 29376 11649 4 930897579986 9941 19883 = true := by
  decide +kernel

private theorem partextraP575k16h16_53 : entry false policyextraP575k16h16 16 16 11649 0 2 351376 9941 19883 = true := by
  decide +kernel

private theorem chainextraP575k16h16_49 : ChainAt false policyextraP575k16h16 16 16 48376 9941 19883 :=
  ChainAt.cons partextraP575k16h16_49 (ChainAt.cons partextraP575k16h16_50 (ChainAt.cons partextraP575k16h16_51 (ChainAt.cons partextraP575k16h16_52 (ChainAt.endAt partextraP575k16h16_53))))

private theorem chainextraP575k16h16_36 : ChainAt false policyextraP575k16h16 16 16 53352 0 19883 :=
  ChainAt.split (mid:=9941) (ChainAt.cons partextraP575k16h16_37 (ChainAt.cons partextraP575k16h16_38 (ChainAt.cons partextraP575k16h16_39 (ChainAt.cons partextraP575k16h16_40 (chainextraP575k16h16_41))))) (ChainAt.cons partextraP575k16h16_45 (ChainAt.cons partextraP575k16h16_46 (ChainAt.cons partextraP575k16h16_47 (ChainAt.cons partextraP575k16h16_48 (chainextraP575k16h16_49)))))

private theorem partextraP575k16h16_54 : entry false policyextraP575k16h16 16 16 57089 55941 5 913217 19883 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_55 : entry false policyextraP575k16h16 16 16 55941 55096 5 902589 19883 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_56 : entry false policyextraP575k16h16 16 16 55096 54409 5 894681 19883 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_57 : entry false policyextraP575k16h16 16 16 54409 53933 5 888197 19883 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_58 : entry false policyextraP575k16h16 16 16 53933 53554 5 883675 19883 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_59 : entry false policyextraP575k16h16 16 16 53554 53303 5 880059 19883 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_61 : entry false policyextraP575k16h16 16 16 53303 52228 5 877653 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_62 : entry false policyextraP575k16h16 16 16 52228 51316 5 867275 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_63 : entry false policyextraP575k16h16 16 16 51316 50617 4 792619650986 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_64 : entry false policyextraP575k16h16 16 16 50617 49391 4 795693647166 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_65 : entry false policyextraP575k16h16 16 16 49391 47325 4 801095640332 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_66 : entry false policyextraP575k16h16 16 16 47325 43777 4 810237628418 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_67 : entry false policyextraP575k16h16 16 16 43777 37649 4 826045606662 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_68 : entry false policyextraP575k16h16 16 16 37649 26959 4 853683564458 19883 29825 = true := by
  decide +kernel

private theorem partextraP575k16h16_69 : entry false policyextraP575k16h16 16 16 26959 7605 4 902965470048 19883 29825 = true := by
  decide +kernel

private theorem chainextraP575k16h16_70 : ChainAt false policyextraP575k16h16 16 16 7605 19883 29825 :=
  ChainAt.close (by decide +kernel : min 29825 (Maple.exteriorCost 7605) < 19883)

private theorem chainextraP575k16h16_64 : ChainAt false policyextraP575k16h16 16 16 50617 19883 29825 :=
  ChainAt.cons partextraP575k16h16_64 (ChainAt.cons partextraP575k16h16_65 (ChainAt.cons partextraP575k16h16_66 (ChainAt.cons partextraP575k16h16_67 (ChainAt.cons partextraP575k16h16_68 (ChainAt.cons partextraP575k16h16_69 (chainextraP575k16h16_70))))))

private theorem partextraP575k16h16_71 : entry false policyextraP575k16h16 16 16 53303 52053 5 849659 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_72 : entry false policyextraP575k16h16 16 16 52053 50989 5 836831 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_73 : entry false policyextraP575k16h16 16 16 50989 50160 5 825743 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_74 : entry false policyextraP575k16h16 16 16 50160 49113 4 759367576354 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_75 : entry false policyextraP575k16h16 16 16 49113 47363 4 763955569742 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_76 : entry false policyextraP575k16h16 16 16 47363 44383 4 771651558326 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_77 : entry false policyextraP575k16h16 16 16 44383 39171 4 784829537744 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_78 : entry false policyextraP575k16h16 16 16 39171 30042 4 808115497620 29825 39767 = true := by
  decide +kernel

private theorem partextraP575k16h16_79 : entry false policyextraP575k16h16 16 16 30042 13613 4 849651408912 29825 39767 = true := by
  decide +kernel

private theorem chainextraP575k16h16_80 : ChainAt false policyextraP575k16h16 16 16 13613 29825 39767 :=
  ChainAt.close (by decide +kernel : min 39767 (Maple.exteriorCost 13613) < 29825)

private theorem chainextraP575k16h16_74 : ChainAt false policyextraP575k16h16 16 16 50160 29825 39767 :=
  ChainAt.cons partextraP575k16h16_74 (ChainAt.cons partextraP575k16h16_75 (ChainAt.cons partextraP575k16h16_76 (ChainAt.cons partextraP575k16h16_77 (ChainAt.cons partextraP575k16h16_78 (ChainAt.cons partextraP575k16h16_79 (chainextraP575k16h16_80))))))

private theorem chainextraP575k16h16_60 : ChainAt false policyextraP575k16h16 16 16 53303 19883 39767 :=
  ChainAt.split (mid:=29825) (ChainAt.cons partextraP575k16h16_61 (ChainAt.cons partextraP575k16h16_62 (ChainAt.cons partextraP575k16h16_63 (chainextraP575k16h16_64)))) (ChainAt.cons partextraP575k16h16_71 (ChainAt.cons partextraP575k16h16_72 (ChainAt.cons partextraP575k16h16_73 (chainextraP575k16h16_74))))

private theorem chainextraP575k16h16_30 : ChainAt false policyextraP575k16h16 16 16 57089 0 39767 :=
  ChainAt.split (mid:=19883) (ChainAt.cons partextraP575k16h16_31 (ChainAt.cons partextraP575k16h16_32 (ChainAt.cons partextraP575k16h16_33 (ChainAt.cons partextraP575k16h16_34 (ChainAt.cons partextraP575k16h16_35 (chainextraP575k16h16_36)))))) (ChainAt.cons partextraP575k16h16_54 (ChainAt.cons partextraP575k16h16_55 (ChainAt.cons partextraP575k16h16_56 (ChainAt.cons partextraP575k16h16_57 (ChainAt.cons partextraP575k16h16_58 (ChainAt.cons partextraP575k16h16_59 (chainextraP575k16h16_60)))))))

private theorem chainextraP575k16h16_27 : ChainAt false policyextraP575k16h16 16 16 57941 0 39767 :=
  ChainAt.cons partextraP575k16h16_27 (ChainAt.cons partextraP575k16h16_28 (ChainAt.cons partextraP575k16h16_29 (chainextraP575k16h16_30)))

private theorem partextraP575k16h16_81 : entry false policyextraP575k16h16 16 16 62638 60635 4 914437 39767 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_82 : entry false policyextraP575k16h16 16 16 60635 59447 4 894923 39767 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_83 : entry false policyextraP575k16h16 16 16 59447 58736 4 883125 39767 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_84 : entry false policyextraP575k16h16 16 16 58736 58357 4 875979 39767 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_86 : entry false policyextraP575k16h16 16 16 58357 56755 5 872143 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_87 : entry false policyextraP575k16h16 16 16 56755 55450 5 855721 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_88 : entry false policyextraP575k16h16 16 16 55450 54339 5 842081 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_89 : entry false policyextraP575k16h16 16 16 54339 53499 5 830271 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_90 : entry false policyextraP575k16h16 16 16 53499 52874 5 821217 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_91 : entry false policyextraP575k16h16 16 16 52874 52384 5 814407 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_92 : entry false policyextraP575k16h16 16 16 52384 51888 5 809025 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_93 : entry false policyextraP575k16h16 16 16 51888 51489 5 803535 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_94 : entry false policyextraP575k16h16 16 16 51489 51204 5 799087 39767 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_96 : entry false policyextraP575k16h16 16 16 51204 50078 5 795893 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_97 : entry false policyextraP575k16h16 16 16 50078 49124 5 783135 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_98 : entry false policyextraP575k16h16 16 16 49124 47829 4 725737497874 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_99 : entry false policyextraP575k16h16 16 16 47829 45593 4 731391488314 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_100 : entry false policyextraP575k16h16 16 16 45593 41739 4 741197471010 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_101 : entry false policyextraP575k16h16 16 16 41739 34988 4 758221438424 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_102 : entry false policyextraP575k16h16 16 16 34988 22887 4 788439369966 39767 49709 = true := by
  decide +kernel

private theorem partextraP575k16h16_103 : entry false policyextraP575k16h16 16 16 22887 0 4 316734 39767 49709 = true := by
  decide +kernel

private theorem chainextraP575k16h16_98 : ChainAt false policyextraP575k16h16 16 16 49124 39767 49709 :=
  ChainAt.cons partextraP575k16h16_98 (ChainAt.cons partextraP575k16h16_99 (ChainAt.cons partextraP575k16h16_100 (ChainAt.cons partextraP575k16h16_101 (ChainAt.cons partextraP575k16h16_102 (ChainAt.endAt partextraP575k16h16_103)))))

private theorem partextraP575k16h16_104 : entry false policyextraP575k16h16 16 16 51204 49635 5 760289 49709 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_105 : entry false policyextraP575k16h16 16 16 49635 48263 5 740893 49709 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_106 : entry false policyextraP575k16h16 16 16 48263 46696 4 691493414928 49709 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_107 : entry false policyextraP575k16h16 16 16 46696 44029 4 698309401184 49709 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_108 : entry false policyextraP575k16h16 16 16 44029 39287 4 709967376124 49709 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_109 : entry false policyextraP575k16h16 16 16 39287 30855 4 730885325020 49709 59651 = true := by
  decide +kernel

private theorem partextraP575k16h16_110 : entry false policyextraP575k16h16 16 16 30855 14875 4 428830 49709 59651 = true := by
  decide +kernel

private theorem chainextraP575k16h16_111 : ChainAt false policyextraP575k16h16 16 16 14875 49709 59651 :=
  ChainAt.close (by decide +kernel : min 59651 (Maple.exteriorCost 14875) < 49709)

private theorem chainextraP575k16h16_106 : ChainAt false policyextraP575k16h16 16 16 48263 49709 59651 :=
  ChainAt.cons partextraP575k16h16_106 (ChainAt.cons partextraP575k16h16_107 (ChainAt.cons partextraP575k16h16_108 (ChainAt.cons partextraP575k16h16_109 (ChainAt.cons partextraP575k16h16_110 (chainextraP575k16h16_111)))))

private theorem chainextraP575k16h16_95 : ChainAt false policyextraP575k16h16 16 16 51204 39767 59651 :=
  ChainAt.split (mid:=49709) (ChainAt.cons partextraP575k16h16_96 (ChainAt.cons partextraP575k16h16_97 (chainextraP575k16h16_98))) (ChainAt.cons partextraP575k16h16_104 (ChainAt.cons partextraP575k16h16_105 (chainextraP575k16h16_106)))

private theorem partextraP575k16h16_112 : entry false policyextraP575k16h16 16 16 58357 56113 5 809407 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_113 : entry false policyextraP575k16h16 16 16 56113 54190 5 782723 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_114 : entry false policyextraP575k16h16 16 16 54190 52528 5 758965 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_115 : entry false policyextraP575k16h16 16 16 52528 51138 5 737693 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_116 : entry false policyextraP575k16h16 16 16 51138 49806 5 719319 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_117 : entry false policyextraP575k16h16 16 16 49806 48573 5 701163 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_118 : entry false policyextraP575k16h16 16 16 48573 47503 5 683833 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_119 : entry false policyextraP575k16h16 16 16 47503 46514 5 668349 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_120 : entry false policyextraP575k16h16 16 16 46514 45535 5 653633 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_121 : entry false policyextraP575k16h16 16 16 45535 44687 5 638653 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_122 : entry false policyextraP575k16h16 16 16 44687 43651 4 669177294492 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_123 : entry false policyextraP575k16h16 16 16 43651 41813 4 673691282216 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_124 : entry false policyextraP575k16h16 16 16 41813 38429 4 577212 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_125 : entry false policyextraP575k16h16 16 16 38429 31092 4 513032 59651 79535 = true := by
  decide +kernel

private theorem partextraP575k16h16_126 : entry false policyextraP575k16h16 16 16 31092 12832 4 729321038356 59651 79535 = true := by
  decide +kernel

private theorem chainextraP575k16h16_127 : ChainAt false policyextraP575k16h16 16 16 12832 59651 79535 :=
  ChainAt.close (by decide +kernel : min 79535 (Maple.exteriorCost 12832) < 59651)

private theorem chainextraP575k16h16_124 : ChainAt false policyextraP575k16h16 16 16 41813 59651 79535 :=
  ChainAt.cons partextraP575k16h16_124 (ChainAt.cons partextraP575k16h16_125 (ChainAt.cons partextraP575k16h16_126 (chainextraP575k16h16_127)))

private theorem chainextraP575k16h16_85 : ChainAt false policyextraP575k16h16 16 16 58357 39767 79535 :=
  ChainAt.split (mid:=59651) (ChainAt.cons partextraP575k16h16_86 (ChainAt.cons partextraP575k16h16_87 (ChainAt.cons partextraP575k16h16_88 (ChainAt.cons partextraP575k16h16_89 (ChainAt.cons partextraP575k16h16_90 (ChainAt.cons partextraP575k16h16_91 (ChainAt.cons partextraP575k16h16_92 (ChainAt.cons partextraP575k16h16_93 (ChainAt.cons partextraP575k16h16_94 (chainextraP575k16h16_95)))))))))) (ChainAt.cons partextraP575k16h16_112 (ChainAt.cons partextraP575k16h16_113 (ChainAt.cons partextraP575k16h16_114 (ChainAt.cons partextraP575k16h16_115 (ChainAt.cons partextraP575k16h16_116 (ChainAt.cons partextraP575k16h16_117 (ChainAt.cons partextraP575k16h16_118 (ChainAt.cons partextraP575k16h16_119 (ChainAt.cons partextraP575k16h16_120 (ChainAt.cons partextraP575k16h16_121 (ChainAt.cons partextraP575k16h16_122 (ChainAt.cons partextraP575k16h16_123 (chainextraP575k16h16_124)))))))))))))

private theorem chainextraP575k16h16_84 : ChainAt false policyextraP575k16h16 16 16 58736 39767 79535 :=
  ChainAt.cons partextraP575k16h16_84 (chainextraP575k16h16_85)

private theorem chainextraP575k16h16_23 : ChainAt false policyextraP575k16h16 16 16 62638 0 79535 :=
  ChainAt.split (mid:=39767) (ChainAt.cons partextraP575k16h16_24 (ChainAt.cons partextraP575k16h16_25 (ChainAt.cons partextraP575k16h16_26 (chainextraP575k16h16_27)))) (ChainAt.cons partextraP575k16h16_81 (ChainAt.cons partextraP575k16h16_82 (ChainAt.cons partextraP575k16h16_83 (chainextraP575k16h16_84))))

private theorem partextraP575k16h16_128 : entry false policyextraP575k16h16 16 16 73209 69229 4 911649 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_129 : entry false policyextraP575k16h16 16 16 69229 66165 4 867833 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_130 : entry false policyextraP575k16h16 16 16 66165 63759 4 832149 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_131 : entry false policyextraP575k16h16 16 16 63759 61897 4 802733 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_132 : entry false policyextraP575k16h16 16 16 61897 60381 5 779007 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_133 : entry false policyextraP575k16h16 16 16 60381 58789 5 758991 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_134 : entry false policyextraP575k16h16 16 16 58789 57085 5 737221 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_135 : entry false policyextraP575k16h16 16 16 57085 55190 5 712965 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_136 : entry false policyextraP575k16h16 16 16 55190 53003 5 684669 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_137 : entry false policyextraP575k16h16 16 16 53003 50601 5 649971 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_138 : entry false policyextraP575k16h16 16 16 50601 47586 5 608761 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_139 : entry false policyextraP575k16h16 16 16 47586 43872 5 550885 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_140 : entry false policyextraP575k16h16 16 16 43872 38735 5 464693 79535 1000000 = true := by
  decide +kernel

private theorem partextraP575k16h16_141 : entry false policyextraP575k16h16 16 16 38735 24373 4 619692876482 79535 1000000 = true := by
  decide +kernel

private theorem chainextraP575k16h16_142 : ChainAt false policyextraP575k16h16 16 16 24373 79535 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24373) < 79535)

private theorem chainextraP575k16h16_138 : ChainAt false policyextraP575k16h16 16 16 50601 79535 1000000 :=
  ChainAt.cons partextraP575k16h16_138 (ChainAt.cons partextraP575k16h16_139 (ChainAt.cons partextraP575k16h16_140 (ChainAt.cons partextraP575k16h16_141 (chainextraP575k16h16_142))))

private theorem chainextraP575k16h16_16 : ChainAt false policyextraP575k16h16 16 16 73209 0 1000000 :=
  ChainAt.split (mid:=79535) (ChainAt.cons partextraP575k16h16_17 (ChainAt.cons partextraP575k16h16_18 (ChainAt.cons partextraP575k16h16_19 (ChainAt.cons partextraP575k16h16_20 (ChainAt.cons partextraP575k16h16_21 (ChainAt.cons partextraP575k16h16_22 (chainextraP575k16h16_23))))))) (ChainAt.cons partextraP575k16h16_128 (ChainAt.cons partextraP575k16h16_129 (ChainAt.cons partextraP575k16h16_130 (ChainAt.cons partextraP575k16h16_131 (ChainAt.cons partextraP575k16h16_132 (ChainAt.cons partextraP575k16h16_133 (ChainAt.cons partextraP575k16h16_134 (ChainAt.cons partextraP575k16h16_135 (ChainAt.cons partextraP575k16h16_136 (ChainAt.cons partextraP575k16h16_137 (chainextraP575k16h16_138)))))))))))

private theorem chainextraP575k16h16_13 : ChainAt false policyextraP575k16h16 16 16 74426 0 1000000 :=
  ChainAt.cons partextraP575k16h16_13 (ChainAt.cons partextraP575k16h16_14 (ChainAt.cons partextraP575k16h16_15 (chainextraP575k16h16_16)))

private theorem coverextraP575k16h16 : Covers false policyextraP575k16h16 16 16 :=
  ChainAt.cons partextraP575k16h16_0 (ChainAt.cons partextraP575k16h16_1 (ChainAt.cons partextraP575k16h16_2 (ChainAt.cons partextraP575k16h16_3 (ChainAt.cons partextraP575k16h16_4 (ChainAt.cons partextraP575k16h16_5 (ChainAt.cons partextraP575k16h16_6 (ChainAt.cons partextraP575k16h16_7 (ChainAt.cons partextraP575k16h16_8 (ChainAt.cons partextraP575k16h16_9 (ChainAt.cons partextraP575k16h16_10 (ChainAt.cons partextraP575k16h16_11 (ChainAt.cons partextraP575k16h16_12 (chainextraP575k16h16_13)))))))))))))

theorem rangeextraP575k16h16 : Section false 575 589 16 16 :=
  section_of (k:=16) (H:=16) (N:=575) (M:=589) (p:=9841) (u:=97573) (P:=32468) coverextraP575k16h16 tollextraP575k16h16 gainextraP575k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
