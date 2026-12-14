module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 632 to 646, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL632k19h19 : Mid.Policy := ⟨632, 646, 8, 5, 10507, 103197, false⟩

private theorem gainL632k19h19 : WorstPoint.Gram.checkGain true 18 45889 632 15 = true := by
  decide +kernel

private theorem tollL632k19h19 : WorstPoint.hitToll policyL632k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL632k19h19_0 : entry false policyL632k19h19 19 19 254000 160138 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_1 : entry false policyL632k19h19 19 19 160138 146166 4 1603891 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_2 : entry false policyL632k19h19 19 19 146166 139056 5 1532469 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_3 : entry false policyL632k19h19 19 19 139056 135178 5 1494811 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_4 : entry false policyL632k19h19 19 19 135178 133214 5 1473865 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_5 : entry false policyL632k19h19 19 19 133214 131955 5 1463141 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_6 : entry false policyL632k19h19 19 19 131955 131267 5 1456227 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_7 : entry false policyL632k19h19 19 19 131267 130918 5 1452433 0 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_9 : entry false policyL632k19h19 19 19 130918 121798 5 1450505 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_10 : entry false policyL632k19h19 19 19 121798 113395 5 1399185 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_11 : entry false policyL632k19h19 19 19 113395 107565 5 1350169 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_12 : entry false policyL632k19h19 19 19 107565 104094 5 1315087 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_13 : entry false policyL632k19h19 19 19 104094 102134 5 1293747 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_14 : entry false policyL632k19h19 19 19 102134 101049 5 1281539 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_15 : entry false policyL632k19h19 19 19 101049 100519 5 1274731 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_16 : entry false policyL632k19h19 19 19 100519 100247 5 1271391 0 154918 = true := by
  decide +kernel

private theorem partL632k19h19_18 : entry false policyL632k19h19 19 19 100247 95906 5 1269675 0 77459 = true := by
  decide +kernel

private theorem partL632k19h19_19 : entry false policyL632k19h19 19 19 95906 93304 5 1241949 0 77459 = true := by
  decide +kernel

private theorem partL632k19h19_20 : entry false policyL632k19h19 19 19 93304 91901 5 1225031 0 77459 = true := by
  decide +kernel

private theorem partL632k19h19_21 : entry false policyL632k19h19 19 19 91901 91216 5 1215809 0 77459 = true := by
  decide +kernel

private theorem partL632k19h19_22 : entry false policyL632k19h19 19 19 91216 90829 5 1211281 0 77459 = true := by
  decide +kernel

private theorem partL632k19h19_24 : entry false policyL632k19h19 19 19 90829 88080 5 1208715 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_25 : entry false policyL632k19h19 19 19 88080 85798 5 1190332 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_26 : entry false policyL632k19h19 19 19 85798 82507 5 1174852 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_27 : entry false policyL632k19h19 19 19 82507 77754 5 1152162 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_28 : entry false policyL632k19h19 19 19 77754 70930 5 1118578 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_29 : entry false policyL632k19h19 19 19 70930 60913 5 1068508 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_30 : entry false policyL632k19h19 19 19 60913 46140 5 990424 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_31 : entry false policyL632k19h19 19 19 46140 23090 4 862410 0 38729 = true := by
  decide +kernel

private theorem partL632k19h19_32 : entry false policyL632k19h19 19 19 23090 0 3 611016 0 38729 = true := by
  decide +kernel

private theorem chainL632k19h19_27 : ChainAt false policyL632k19h19 19 19 82507 0 38729 :=
  ChainAt.cons partL632k19h19_27 (ChainAt.cons partL632k19h19_28 (ChainAt.cons partL632k19h19_29 (ChainAt.cons partL632k19h19_30 (ChainAt.cons partL632k19h19_31 (ChainAt.endAt partL632k19h19_32)))))

private theorem partL632k19h19_33 : entry false policyL632k19h19 19 19 90829 88828 5 1152775 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_34 : entry false policyL632k19h19 19 19 88828 87607 5 1137739 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_35 : entry false policyL632k19h19 19 19 87607 86567 5 1128456 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_36 : entry false policyL632k19h19 19 19 86567 85072 5 1120486 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_37 : entry false policyL632k19h19 19 19 85072 83005 5 1108920 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_38 : entry false policyL632k19h19 19 19 83005 80033 5 1092710 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_39 : entry false policyL632k19h19 19 19 80033 75759 5 1068938 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_40 : entry false policyL632k19h19 19 19 75759 69618 5 1033712 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_41 : entry false policyL632k19h19 19 19 69618 60667 5 980690 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_42 : entry false policyL632k19h19 19 19 60667 47533 5 897262 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_43 : entry false policyL632k19h19 19 19 47533 27779 5 756452 38729 77459 = true := by
  decide +kernel

private theorem partL632k19h19_44 : entry false policyL632k19h19 19 19 27779 0 4 455668 38729 77459 = true := by
  decide +kernel

private theorem chainL632k19h19_36 : ChainAt false policyL632k19h19 19 19 86567 38729 77459 :=
  ChainAt.cons partL632k19h19_36 (ChainAt.cons partL632k19h19_37 (ChainAt.cons partL632k19h19_38 (ChainAt.cons partL632k19h19_39 (ChainAt.cons partL632k19h19_40 (ChainAt.cons partL632k19h19_41 (ChainAt.cons partL632k19h19_42 (ChainAt.cons partL632k19h19_43 (ChainAt.endAt partL632k19h19_44))))))))

private theorem chainL632k19h19_23 : ChainAt false policyL632k19h19 19 19 90829 0 77459 :=
  ChainAt.split (mid:=38729) (ChainAt.cons partL632k19h19_24 (ChainAt.cons partL632k19h19_25 (ChainAt.cons partL632k19h19_26 (chainL632k19h19_27)))) (ChainAt.cons partL632k19h19_33 (ChainAt.cons partL632k19h19_34 (ChainAt.cons partL632k19h19_35 (chainL632k19h19_36))))

private theorem partL632k19h19_45 : entry false policyL632k19h19 19 19 100247 97211 5 1162251 77459 154918 = true := by
  decide +kernel

private theorem partL632k19h19_46 : entry false policyL632k19h19 19 19 97211 95170 5 1137765 77459 154918 = true := by
  decide +kernel

private theorem partL632k19h19_47 : entry false policyL632k19h19 19 19 95170 93883 5 1120953 77459 154918 = true := by
  decide +kernel

private theorem partL632k19h19_48 : entry false policyL632k19h19 19 19 93883 93129 5 1110199 77459 154918 = true := by
  decide +kernel

private theorem partL632k19h19_49 : entry false policyL632k19h19 19 19 93129 92717 5 1103843 77459 154918 = true := by
  decide +kernel

private theorem partL632k19h19_50 : entry false policyL632k19h19 19 19 92717 92482 5 1100351 77459 154918 = true := by
  decide +kernel

private theorem partL632k19h19_52 : entry false policyL632k19h19 19 19 92482 90141 5 1098353 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_53 : entry false policyL632k19h19 19 19 90141 88627 5 1078219 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_54 : entry false policyL632k19h19 19 19 88627 87704 5 1064961 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_55 : entry false policyL632k19h19 19 19 87704 87068 5 1056781 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_56 : entry false policyL632k19h19 19 19 87068 86702 5 1051101 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_57 : entry false policyL632k19h19 19 19 86702 86248 5 1047816 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_58 : entry false policyL632k19h19 19 19 86248 85634 5 1043724 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_59 : entry false policyL632k19h19 19 19 85634 84781 5 1038160 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_60 : entry false policyL632k19h19 19 19 84781 83591 5 1030372 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_61 : entry false policyL632k19h19 19 19 83591 81815 5 1019388 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_62 : entry false policyL632k19h19 19 19 81815 79225 5 1002730 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_63 : entry false policyL632k19h19 19 19 79225 75557 5 977830 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_64 : entry false policyL632k19h19 19 19 75557 70249 5 941216 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_65 : entry false policyL632k19h19 19 19 70249 62505 5 884970 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_66 : entry false policyL632k19h19 19 19 62505 50909 5 794050 77459 116188 = true := by
  decide +kernel

private theorem partL632k19h19_67 : entry false policyL632k19h19 19 19 50909 31800 5 625956 77459 116188 = true := by
  decide +kernel

private theorem chainL632k19h19_68 : ChainAt false policyL632k19h19 19 19 31800 77459 116188 :=
  ChainAt.close (by decide +kernel : min 116188 (Maple.exteriorCost 31800) < 77459)

private theorem chainL632k19h19_54 : ChainAt false policyL632k19h19 19 19 88627 77459 116188 :=
  ChainAt.cons partL632k19h19_54 (ChainAt.cons partL632k19h19_55 (ChainAt.cons partL632k19h19_56 (ChainAt.cons partL632k19h19_57 (ChainAt.cons partL632k19h19_58 (ChainAt.cons partL632k19h19_59 (ChainAt.cons partL632k19h19_60 (ChainAt.cons partL632k19h19_61 (ChainAt.cons partL632k19h19_62 (ChainAt.cons partL632k19h19_63 (ChainAt.cons partL632k19h19_64 (ChainAt.cons partL632k19h19_65 (ChainAt.cons partL632k19h19_66 (ChainAt.cons partL632k19h19_67 (chainL632k19h19_68))))))))))))))

private theorem partL632k19h19_69 : entry false policyL632k19h19 19 19 92482 89697 5 1012885 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_70 : entry false policyL632k19h19 19 19 89697 87657 5 983673 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_71 : entry false policyL632k19h19 19 19 87657 86257 5 961531 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_72 : entry false policyL632k19h19 19 19 86257 85312 5 945935 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_73 : entry false policyL632k19h19 19 19 85312 84458 5 935210 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_74 : entry false policyL632k19h19 19 19 84458 83261 5 925376 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_75 : entry false policyL632k19h19 19 19 83261 81399 5 911352 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_76 : entry false policyL632k19h19 19 19 81399 78579 5 888936 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_77 : entry false policyL632k19h19 19 19 78579 74417 5 853444 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_78 : entry false policyL632k19h19 19 19 74417 68110 5 796974 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_79 : entry false policyL632k19h19 19 19 68110 57420 5 698454 116188 154918 = true := by
  decide +kernel

private theorem partL632k19h19_80 : entry false policyL632k19h19 19 19 57420 35760 5 443458 116188 154918 = true := by
  decide +kernel

private theorem chainL632k19h19_81 : ChainAt false policyL632k19h19 19 19 35760 116188 154918 :=
  ChainAt.close (by decide +kernel : min 154918 (Maple.exteriorCost 35760) < 116188)

private theorem chainL632k19h19_71 : ChainAt false policyL632k19h19 19 19 87657 116188 154918 :=
  ChainAt.cons partL632k19h19_71 (ChainAt.cons partL632k19h19_72 (ChainAt.cons partL632k19h19_73 (ChainAt.cons partL632k19h19_74 (ChainAt.cons partL632k19h19_75 (ChainAt.cons partL632k19h19_76 (ChainAt.cons partL632k19h19_77 (ChainAt.cons partL632k19h19_78 (ChainAt.cons partL632k19h19_79 (ChainAt.cons partL632k19h19_80 (chainL632k19h19_81))))))))))

private theorem chainL632k19h19_51 : ChainAt false policyL632k19h19 19 19 92482 77459 154918 :=
  ChainAt.split (mid:=116188) (ChainAt.cons partL632k19h19_52 (ChainAt.cons partL632k19h19_53 (chainL632k19h19_54))) (ChainAt.cons partL632k19h19_69 (ChainAt.cons partL632k19h19_70 (chainL632k19h19_71)))

private theorem chainL632k19h19_17 : ChainAt false policyL632k19h19 19 19 100247 0 154918 :=
  ChainAt.split (mid:=77459) (ChainAt.cons partL632k19h19_18 (ChainAt.cons partL632k19h19_19 (ChainAt.cons partL632k19h19_20 (ChainAt.cons partL632k19h19_21 (ChainAt.cons partL632k19h19_22 (chainL632k19h19_23)))))) (ChainAt.cons partL632k19h19_45 (ChainAt.cons partL632k19h19_46 (ChainAt.cons partL632k19h19_47 (ChainAt.cons partL632k19h19_48 (ChainAt.cons partL632k19h19_49 (ChainAt.cons partL632k19h19_50 (chainL632k19h19_51)))))))

private theorem chainL632k19h19_13 : ChainAt false policyL632k19h19 19 19 104094 0 154918 :=
  ChainAt.cons partL632k19h19_13 (ChainAt.cons partL632k19h19_14 (ChainAt.cons partL632k19h19_15 (ChainAt.cons partL632k19h19_16 (chainL632k19h19_17))))

private theorem partL632k19h19_82 : entry false policyL632k19h19 19 19 130918 120458 5 1288405 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_83 : entry false policyL632k19h19 19 19 120458 112443 5 1198465 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_84 : entry false policyL632k19h19 19 19 112443 105885 5 1122817 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_85 : entry false policyL632k19h19 19 19 105885 100202 5 1055207 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_86 : entry false policyL632k19h19 19 19 100202 95553 5 991187 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_87 : entry false policyL632k19h19 19 19 95553 91164 5 933927 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_88 : entry false policyL632k19h19 19 19 91164 87124 5 874535 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_89 : entry false policyL632k19h19 19 19 87124 82958 5 813675 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_90 : entry false policyL632k19h19 19 19 82958 78005 5 741968 154918 1000000 = true := by
  decide +kernel

private theorem partL632k19h19_91 : entry false policyL632k19h19 19 19 78005 68327 5 636664 154918 1000000 = true := by
  decide +kernel

private theorem chainL632k19h19_92 : ChainAt false policyL632k19h19 19 19 68327 154918 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 68327) < 154918)

private theorem chainL632k19h19_86 : ChainAt false policyL632k19h19 19 19 100202 154918 1000000 :=
  ChainAt.cons partL632k19h19_86 (ChainAt.cons partL632k19h19_87 (ChainAt.cons partL632k19h19_88 (ChainAt.cons partL632k19h19_89 (ChainAt.cons partL632k19h19_90 (ChainAt.cons partL632k19h19_91 (chainL632k19h19_92))))))

private theorem chainL632k19h19_8 : ChainAt false policyL632k19h19 19 19 130918 0 1000000 :=
  ChainAt.split (mid:=154918) (ChainAt.cons partL632k19h19_9 (ChainAt.cons partL632k19h19_10 (ChainAt.cons partL632k19h19_11 (ChainAt.cons partL632k19h19_12 (chainL632k19h19_13))))) (ChainAt.cons partL632k19h19_82 (ChainAt.cons partL632k19h19_83 (ChainAt.cons partL632k19h19_84 (ChainAt.cons partL632k19h19_85 (chainL632k19h19_86)))))

private theorem coverL632k19h19 : Covers false policyL632k19h19 19 19 :=
  ChainAt.cons partL632k19h19_0 (ChainAt.cons partL632k19h19_1 (ChainAt.cons partL632k19h19_2 (ChainAt.cons partL632k19h19_3 (ChainAt.cons partL632k19h19_4 (ChainAt.cons partL632k19h19_5 (ChainAt.cons partL632k19h19_6 (ChainAt.cons partL632k19h19_7 (chainL632k19h19_8))))))))

theorem rangeL632k19h19 : Section 632 646 19 19 :=
  section_of (p:=10507) (u:=103197) (P:=45889) coverL632k19h19 tollL632k19h19 gainL632k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
