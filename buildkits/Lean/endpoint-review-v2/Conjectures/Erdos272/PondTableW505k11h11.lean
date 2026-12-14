module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 505 to 509, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW505k11h11 : Mid.Policy := ⟨505, 509, 37, 11, 8541, 93499, false⟩

private theorem gainW505k11h11 : WorstPoint.Gram.checkGain false 11 20468 505 5 = true := by
  decide +kernel

private theorem tollW505k11h11 : WorstPoint.crestToll policyW505k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW505k11h11_0 : entry false policyW505k11h11 11 11 254000 237945 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_1 : entry false policyW505k11h11 11 11 237945 221621 2 1956187 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_2 : entry false policyW505k11h11 11 11 221621 207088 2 1888067 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_3 : entry false policyW505k11h11 11 11 207088 196423 2 1825279 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_4 : entry false policyW505k11h11 11 11 196423 189012 2 1777787 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_5 : entry false policyW505k11h11 11 11 189012 184108 2 1744023 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_6 : entry false policyW505k11h11 11 11 184108 177178 2 1721315 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_7 : entry false policyW505k11h11 11 11 177178 171664 2 1688703 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_8 : entry false policyW505k11h11 11 11 171664 166995 2 1662297 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_9 : entry false policyW505k11h11 11 11 166995 163411 2 1639603 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_10 : entry false policyW505k11h11 11 11 163411 160447 2 1621967 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_11 : entry false policyW505k11h11 11 11 160447 158169 2 1607235 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_12 : entry false policyW505k11h11 11 11 158169 156048 2 1595821 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_13 : entry false policyW505k11h11 11 11 156048 153934 2 1585119 0 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_15 : entry false policyW505k11h11 11 11 153934 140386 2 1574379 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_16 : entry false policyW505k11h11 11 11 140386 130595 2 1503727 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_17 : entry false policyW505k11h11 11 11 130595 125074 2 1450519 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_18 : entry false policyW505k11h11 11 11 125074 121525 2 1419635 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_19 : entry false policyW505k11h11 11 11 121525 110854 2 1399419 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_20 : entry false policyW505k11h11 11 11 110854 101401 2 1336791 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_21 : entry false policyW505k11h11 11 11 101401 95584 2 1278743 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_22 : entry false policyW505k11h11 11 11 95584 92152 3 1241669 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_23 : entry false policyW505k11h11 11 11 92152 89068 3 1219263 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_24 : entry false policyW505k11h11 11 11 89068 86515 3 1198773 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_25 : entry false policyW505k11h11 11 11 86515 83784 3 1181539 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_26 : entry false policyW505k11h11 11 11 83784 80821 3 1162821 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_27 : entry false policyW505k11h11 11 11 80821 77540 3 1142163 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_28 : entry false policyW505k11h11 11 11 77540 73773 3 1118843 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_29 : entry false policyW505k11h11 11 11 73773 69726 3 1091449 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_30 : entry false policyW505k11h11 11 11 69726 65409 3 1061229 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_31 : entry false policyW505k11h11 11 11 65409 61482 3 1028009 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_32 : entry false policyW505k11h11 11 11 61482 57033 3 996825 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_33 : entry false policyW505k11h11 11 11 57033 52881 3 960265 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_34 : entry false policyW505k11h11 11 11 52881 48954 3 924837 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_35 : entry false policyW505k11h11 11 11 48954 45551 3 890025 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_36 : entry false policyW505k11h11 11 11 45551 42414 3 858709 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_37 : entry false policyW505k11h11 11 11 42414 39959 3 828789 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_38 : entry false policyW505k11h11 11 11 39959 37750 3 804591 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_39 : entry false policyW505k11h11 11 11 37750 35987 3 782177 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_40 : entry false policyW505k11h11 11 11 35987 34249 3 763811 0 190055 = true := by
  decide +kernel

private theorem partW505k11h11_42 : entry false policyW505k11h11 11 11 34249 29237 3 745261 0 35510 = true := by
  decide +kernel

private theorem partW505k11h11_43 : entry false policyW505k11h11 11 11 29237 25889 3 688955 0 35510 = true := by
  decide +kernel

private theorem partW505k11h11_44 : entry false policyW505k11h11 11 11 25889 23841 3 648605 0 35510 = true := by
  decide +kernel

private theorem partW505k11h11_46 : entry false policyW505k11h11 11 11 23841 21158 3 622623 0 17755 = true := by
  decide +kernel

private theorem partW505k11h11_47 : entry false policyW505k11h11 11 11 21158 19435 3 586833 0 17755 = true := by
  decide +kernel

private theorem partW505k11h11_49 : entry false policyW505k11h11 11 11 19435 17730 3 562639 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_50 : entry false policyW505k11h11 11 11 17730 16625 3 537619 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_51 : entry false policyW505k11h11 11 11 16625 15930 3 520753 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_52 : entry false policyW505k11h11 11 11 15930 15560 3 509859 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_53 : entry false policyW505k11h11 11 11 15560 15354 3 503961 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_54 : entry false policyW505k11h11 11 11 15354 15242 3 500647 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_55 : entry false policyW505k11h11 11 11 15242 15184 3 498835 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_56 : entry false policyW505k11h11 11 11 15184 15140 3 497895 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_57 : entry false policyW505k11h11 11 11 15140 15122 3 497181 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_58 : entry false policyW505k11h11 11 11 15122 15105 3 496889 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_59 : entry false policyW505k11h11 11 11 15105 15098 3 496611 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_60 : entry false policyW505k11h11 11 11 15098 15095 3 496497 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_61 : entry false policyW505k11h11 11 11 15095 15094 3 496449 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_62 : entry false policyW505k11h11 11 11 15094 15093 3 496433 0 8877 = true := by
  decide +kernel

private theorem partW505k11h11_64 : entry false policyW505k11h11 11 11 15093 14745 3 496417 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_65 : entry false policyW505k11h11 11 11 14745 14504 3 490717 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_66 : entry false policyW505k11h11 11 11 14504 14396 3 486733 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_67 : entry false policyW505k11h11 11 11 14396 14329 3 484935 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_68 : entry false policyW505k11h11 11 11 14329 14304 3 483817 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_69 : entry false policyW505k11h11 11 11 14304 14284 3 483399 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_70 : entry false policyW505k11h11 11 11 14284 14277 3 483065 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_71 : entry false policyW505k11h11 11 11 14277 14275 3 482947 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_72 : entry false policyW505k11h11 11 11 14275 14274 3 482915 0 4438 = true := by
  decide +kernel

private theorem partW505k11h11_74 : entry false policyW505k11h11 11 11 14274 14100 3 482897 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_75 : entry false policyW505k11h11 11 11 14100 13950 4 479975 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_76 : entry false policyW505k11h11 11 11 13950 13749 4 477443 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_77 : entry false policyW505k11h11 11 11 13749 13484 4 474027 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_78 : entry false policyW505k11h11 11 11 13484 13113 4 469485 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_79 : entry false policyW505k11h11 11 11 13113 12614 4 463051 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_80 : entry false policyW505k11h11 11 11 12614 11983 4 454251 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_81 : entry false policyW505k11h11 11 11 11983 11173 4 442869 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_82 : entry false policyW505k11h11 11 11 11173 10057 4 427811 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_83 : entry false policyW505k11h11 11 11 10057 6572 3 1134135540274 0 2219 = true := by
  decide +kernel

private theorem partW505k11h11_84 : entry false policyW505k11h11 11 11 6572 0 2 1198253527524 0 2219 = true := by
  decide +kernel

private theorem chainW505k11h11_83 : ChainAt false policyW505k11h11 11 11 10057 0 2219 :=
  ChainAt.cons partW505k11h11_83 (ChainAt.endAt partW505k11h11_84)

private theorem partW505k11h11_85 : entry false policyW505k11h11 11 11 14274 13815 4 468409 2219 4438 = true := by
  decide +kernel

private theorem partW505k11h11_86 : entry false policyW505k11h11 11 11 13815 13173 4 460337 2219 4438 = true := by
  decide +kernel

private theorem partW505k11h11_87 : entry false policyW505k11h11 11 11 13173 12320 4 448799 2219 4438 = true := by
  decide +kernel

private theorem partW505k11h11_88 : entry false policyW505k11h11 11 11 12320 11221 4 432981 2219 4438 = true := by
  decide +kernel

private theorem partW505k11h11_89 : entry false policyW505k11h11 11 11 11221 9206 3 1118957530644 2219 4438 = true := by
  decide +kernel

private theorem partW505k11h11_90 : entry false policyW505k11h11 11 11 9206 1446 3 1129449498836 2219 4438 = true := by
  decide +kernel

private theorem partW505k11h11_91 : entry false policyW505k11h11 11 11 1446 0 2 82948 2219 4438 = true := by
  decide +kernel

private theorem chainW505k11h11_73 : ChainAt false policyW505k11h11 11 11 14274 0 4438 :=
  ChainAt.split (mid:=2219) (ChainAt.cons partW505k11h11_74 (ChainAt.cons partW505k11h11_75 (ChainAt.cons partW505k11h11_76 (ChainAt.cons partW505k11h11_77 (ChainAt.cons partW505k11h11_78 (ChainAt.cons partW505k11h11_79 (ChainAt.cons partW505k11h11_80 (ChainAt.cons partW505k11h11_81 (ChainAt.cons partW505k11h11_82 (chainW505k11h11_83)))))))))) (ChainAt.cons partW505k11h11_85 (ChainAt.cons partW505k11h11_86 (ChainAt.cons partW505k11h11_87 (ChainAt.cons partW505k11h11_88 (ChainAt.cons partW505k11h11_89 (ChainAt.cons partW505k11h11_90 (ChainAt.endAt partW505k11h11_91)))))))

private theorem chainW505k11h11_69 : ChainAt false policyW505k11h11 11 11 14304 0 4438 :=
  ChainAt.cons partW505k11h11_69 (ChainAt.cons partW505k11h11_70 (ChainAt.cons partW505k11h11_71 (ChainAt.cons partW505k11h11_72 (chainW505k11h11_73))))

private theorem partW505k11h11_92 : entry false policyW505k11h11 11 11 15093 14610 3 467819 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_93 : entry false policyW505k11h11 11 11 14610 14256 4 459225 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_94 : entry false policyW505k11h11 11 11 14256 13816 4 452821 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_95 : entry false policyW505k11h11 11 11 13816 13158 4 444727 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_96 : entry false policyW505k11h11 11 11 13158 12253 4 432331 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_97 : entry false policyW505k11h11 11 11 12253 11069 4 414655 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_98 : entry false policyW505k11h11 11 11 11069 7659 3 1110641500920 4438 8877 = true := by
  decide +kernel

private theorem partW505k11h11_99 : entry false policyW505k11h11 11 11 7659 0 3 1128411437446 4438 8877 = true := by
  decide +kernel

private theorem chainW505k11h11_97 : ChainAt false policyW505k11h11 11 11 12253 4438 8877 :=
  ChainAt.cons partW505k11h11_97 (ChainAt.cons partW505k11h11_98 (ChainAt.endAt partW505k11h11_99))

private theorem chainW505k11h11_63 : ChainAt false policyW505k11h11 11 11 15093 0 8877 :=
  ChainAt.split (mid:=4438) (ChainAt.cons partW505k11h11_64 (ChainAt.cons partW505k11h11_65 (ChainAt.cons partW505k11h11_66 (ChainAt.cons partW505k11h11_67 (ChainAt.cons partW505k11h11_68 (chainW505k11h11_69)))))) (ChainAt.cons partW505k11h11_92 (ChainAt.cons partW505k11h11_93 (ChainAt.cons partW505k11h11_94 (ChainAt.cons partW505k11h11_95 (ChainAt.cons partW505k11h11_96 (chainW505k11h11_97))))))

private theorem chainW505k11h11_55 : ChainAt false policyW505k11h11 11 11 15242 0 8877 :=
  ChainAt.cons partW505k11h11_55 (ChainAt.cons partW505k11h11_56 (ChainAt.cons partW505k11h11_57 (ChainAt.cons partW505k11h11_58 (ChainAt.cons partW505k11h11_59 (ChainAt.cons partW505k11h11_60 (ChainAt.cons partW505k11h11_61 (ChainAt.cons partW505k11h11_62 (chainW505k11h11_63))))))))

private theorem partW505k11h11_100 : entry false policyW505k11h11 11 11 19435 17472 3 512919 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_101 : entry false policyW505k11h11 11 11 17472 16200 3 479759 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_102 : entry false policyW505k11h11 11 11 16200 15415 3 456921 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_103 : entry false policyW505k11h11 11 11 15415 14994 3 442207 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_104 : entry false policyW505k11h11 11 11 14994 14615 4 434099 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_105 : entry false policyW505k11h11 11 11 14615 14113 4 426661 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_106 : entry false policyW505k11h11 11 11 14113 13436 4 416593 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_107 : entry false policyW505k11h11 11 11 13436 12210 4 402591 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_108 : entry false policyW505k11h11 11 11 12210 10138 3 1086597462422 8877 17755 = true := by
  decide +kernel

private theorem partW505k11h11_109 : entry false policyW505k11h11 11 11 10138 2039 3 1097285422540 8877 17755 = true := by
  decide +kernel

private theorem chainW505k11h11_110 : ChainAt false policyW505k11h11 11 11 2039 8877 17755 :=
  ChainAt.close (by decide +kernel : min 17755 (Maple.exteriorCost 2039) < 8877)

private theorem chainW505k11h11_106 : ChainAt false policyW505k11h11 11 11 14113 8877 17755 :=
  ChainAt.cons partW505k11h11_106 (ChainAt.cons partW505k11h11_107 (ChainAt.cons partW505k11h11_108 (ChainAt.cons partW505k11h11_109 (chainW505k11h11_110))))

private theorem chainW505k11h11_48 : ChainAt false policyW505k11h11 11 11 19435 0 17755 :=
  ChainAt.split (mid:=8877) (ChainAt.cons partW505k11h11_49 (ChainAt.cons partW505k11h11_50 (ChainAt.cons partW505k11h11_51 (ChainAt.cons partW505k11h11_52 (ChainAt.cons partW505k11h11_53 (ChainAt.cons partW505k11h11_54 (chainW505k11h11_55))))))) (ChainAt.cons partW505k11h11_100 (ChainAt.cons partW505k11h11_101 (ChainAt.cons partW505k11h11_102 (ChainAt.cons partW505k11h11_103 (ChainAt.cons partW505k11h11_104 (ChainAt.cons partW505k11h11_105 (chainW505k11h11_106)))))))

private theorem partW505k11h11_111 : entry false policyW505k11h11 11 11 23841 19427 3 531101 17755 35510 = true := by
  decide +kernel

private theorem partW505k11h11_112 : entry false policyW505k11h11 11 11 19427 16513 3 452887 17755 35510 = true := by
  decide +kernel

private theorem partW505k11h11_113 : entry false policyW505k11h11 11 11 16513 13594 4 391837 17755 35510 = true := by
  decide +kernel

private theorem partW505k11h11_114 : entry false policyW505k11h11 11 11 13594 7932 4 317505 17755 35510 = true := by
  decide +kernel

private theorem chainW505k11h11_115 : ChainAt false policyW505k11h11 11 11 7932 17755 35510 :=
  ChainAt.close (by decide +kernel : min 35510 (Maple.exteriorCost 7932) < 17755)

private theorem chainW505k11h11_45 : ChainAt false policyW505k11h11 11 11 23841 0 35510 :=
  ChainAt.split (mid:=17755) (ChainAt.cons partW505k11h11_46 (ChainAt.cons partW505k11h11_47 (chainW505k11h11_48))) (ChainAt.cons partW505k11h11_111 (ChainAt.cons partW505k11h11_112 (ChainAt.cons partW505k11h11_113 (ChainAt.cons partW505k11h11_114 (chainW505k11h11_115)))))

private theorem partW505k11h11_116 : entry false policyW505k11h11 11 11 34249 26800 3 594623 35510 190055 = true := by
  decide +kernel

private theorem partW505k11h11_117 : entry false policyW505k11h11 11 11 26800 19590 3 463015 35510 190055 = true := by
  decide +kernel

private theorem partW505k11h11_118 : entry false policyW505k11h11 11 11 19590 8440 4 261505 35510 190055 = true := by
  decide +kernel

private theorem chainW505k11h11_119 : ChainAt false policyW505k11h11 11 11 8440 35510 190055 :=
  ChainAt.close (by decide +kernel : min 190055 (Maple.exteriorCost 8440) < 35510)

private theorem chainW505k11h11_41 : ChainAt false policyW505k11h11 11 11 34249 0 190055 :=
  ChainAt.split (mid:=35510) (ChainAt.cons partW505k11h11_42 (ChainAt.cons partW505k11h11_43 (ChainAt.cons partW505k11h11_44 (chainW505k11h11_45)))) (ChainAt.cons partW505k11h11_116 (ChainAt.cons partW505k11h11_117 (ChainAt.cons partW505k11h11_118 (chainW505k11h11_119))))

private theorem chainW505k11h11_27 : ChainAt false policyW505k11h11 11 11 80821 0 190055 :=
  ChainAt.cons partW505k11h11_27 (ChainAt.cons partW505k11h11_28 (ChainAt.cons partW505k11h11_29 (ChainAt.cons partW505k11h11_30 (ChainAt.cons partW505k11h11_31 (ChainAt.cons partW505k11h11_32 (ChainAt.cons partW505k11h11_33 (ChainAt.cons partW505k11h11_34 (ChainAt.cons partW505k11h11_35 (ChainAt.cons partW505k11h11_36 (ChainAt.cons partW505k11h11_37 (ChainAt.cons partW505k11h11_38 (ChainAt.cons partW505k11h11_39 (ChainAt.cons partW505k11h11_40 (chainW505k11h11_41))))))))))))))

private theorem partW505k11h11_120 : entry false policyW505k11h11 11 11 153934 127109 2 1427699 190055 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_121 : entry false policyW505k11h11 11 11 127109 103618 2 1196153 190055 1000000 = true := by
  decide +kernel

private theorem partW505k11h11_122 : entry false policyW505k11h11 11 11 103618 73453 3 916085 190055 1000000 = true := by
  decide +kernel

private theorem chainW505k11h11_123 : ChainAt false policyW505k11h11 11 11 73453 190055 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73453) < 190055)

private theorem chainW505k11h11_14 : ChainAt false policyW505k11h11 11 11 153934 0 1000000 :=
  ChainAt.split (mid:=190055) (ChainAt.cons partW505k11h11_15 (ChainAt.cons partW505k11h11_16 (ChainAt.cons partW505k11h11_17 (ChainAt.cons partW505k11h11_18 (ChainAt.cons partW505k11h11_19 (ChainAt.cons partW505k11h11_20 (ChainAt.cons partW505k11h11_21 (ChainAt.cons partW505k11h11_22 (ChainAt.cons partW505k11h11_23 (ChainAt.cons partW505k11h11_24 (ChainAt.cons partW505k11h11_25 (ChainAt.cons partW505k11h11_26 (chainW505k11h11_27))))))))))))) (ChainAt.cons partW505k11h11_120 (ChainAt.cons partW505k11h11_121 (ChainAt.cons partW505k11h11_122 (chainW505k11h11_123))))

private theorem chainW505k11h11_13 : ChainAt false policyW505k11h11 11 11 156048 0 1000000 :=
  ChainAt.cons partW505k11h11_13 (chainW505k11h11_14)

private theorem coverW505k11h11 : Covers false policyW505k11h11 11 11 :=
  ChainAt.cons partW505k11h11_0 (ChainAt.cons partW505k11h11_1 (ChainAt.cons partW505k11h11_2 (ChainAt.cons partW505k11h11_3 (ChainAt.cons partW505k11h11_4 (ChainAt.cons partW505k11h11_5 (ChainAt.cons partW505k11h11_6 (ChainAt.cons partW505k11h11_7 (ChainAt.cons partW505k11h11_8 (ChainAt.cons partW505k11h11_9 (ChainAt.cons partW505k11h11_10 (ChainAt.cons partW505k11h11_11 (ChainAt.cons partW505k11h11_12 (chainW505k11h11_13)))))))))))))

theorem rangeW505k11h11 : Section false 505 509 11 11 :=
  section_of (N:=505) (M:=509) (k:=11) (H:=11) (p:=8541) (u:=93499) (P:=20468) coverW505k11h11 tollW505k11h11 gainW505k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
