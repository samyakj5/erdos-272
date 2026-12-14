module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 748 to 751, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW748k19h19 : Mid.Policy := ⟨748, 751, 8, 5, 8850, 98155, false⟩

private theorem gainW748k19h19 : WorstPoint.Gram.checkGain false 19 41715 748 4 = true := by
  decide +kernel

private theorem tollW748k19h19 : WorstPoint.hitToll policyW748k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW748k19h19_0 : entry false policyW748k19h19 19 19 254000 137620 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_1 : entry false policyW748k19h19 19 19 137620 117914 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_2 : entry false policyW748k19h19 19 19 117914 102445 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_3 : entry false policyW748k19h19 19 19 102445 92764 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_4 : entry false policyW748k19h19 19 19 92764 86776 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_5 : entry false policyW748k19h19 19 19 86776 83533 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_6 : entry false policyW748k19h19 19 19 83533 81317 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_7 : entry false policyW748k19h19 19 19 81317 77997 5 1246701 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_8 : entry false policyW748k19h19 19 19 77997 75598 5 1173261 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_9 : entry false policyW748k19h19 19 19 75598 73936 5 1136809 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_10 : entry false policyW748k19h19 19 19 73936 72915 5 1115143 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_11 : entry false policyW748k19h19 19 19 72915 72153 5 1102853 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_12 : entry false policyW748k19h19 19 19 72153 71645 5 1094097 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_13 : entry false policyW748k19h19 19 19 71645 71111 5 1088435 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_14 : entry false policyW748k19h19 19 19 71111 70766 5 1082623 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_15 : entry false policyW748k19h19 19 19 70766 70519 5 1078939 0 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_17 : entry false policyW748k19h19 19 19 70519 66409 5 1076335 0 76348 = true := by
  decide +kernel

private theorem partW748k19h19_18 : entry false policyW748k19h19 19 19 66409 64086 5 1036363 0 76348 = true := by
  decide +kernel

private theorem partW748k19h19_19 : entry false policyW748k19h19 19 19 64086 62540 5 1016009 0 76348 = true := by
  decide +kernel

private theorem partW748k19h19_20 : entry false policyW748k19h19 19 19 62540 61744 5 1003163 0 76348 = true := by
  decide +kernel

private theorem partW748k19h19_21 : entry false policyW748k19h19 19 19 61744 61254 5 996735 0 76348 = true := by
  decide +kernel

private theorem partW748k19h19_22 : entry false policyW748k19h19 19 19 61254 60998 5 992783 0 76348 = true := by
  decide +kernel

private theorem partW748k19h19_24 : entry false policyW748k19h19 19 19 60998 58761 5 990713 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_25 : entry false policyW748k19h19 19 19 58761 57529 5 972429 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_26 : entry false policyW748k19h19 19 19 57529 56862 5 962211 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_27 : entry false policyW748k19h19 19 19 56862 56493 5 956633 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_28 : entry false policyW748k19h19 19 19 56493 56059 5 953532 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_29 : entry false policyW748k19h19 19 19 56059 55286 5 949872 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_30 : entry false policyW748k19h19 19 19 55286 53989 5 943320 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_31 : entry false policyW748k19h19 19 19 53989 51792 5 932222 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_32 : entry false policyW748k19h19 19 19 51792 48158 5 913116 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_33 : entry false policyW748k19h19 19 19 48158 41950 5 880598 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_34 : entry false policyW748k19h19 19 19 41950 30915 4 822068 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_35 : entry false policyW748k19h19 19 19 30915 10137 4 706108 0 38174 = true := by
  decide +kernel

private theorem partW748k19h19_36 : entry false policyW748k19h19 19 19 10137 0 2 405532 0 38174 = true := by
  decide +kernel

private theorem chainW748k19h19_27 : ChainAt false policyW748k19h19 19 19 56862 0 38174 :=
  ChainAt.cons partW748k19h19_27 (ChainAt.cons partW748k19h19_28 (ChainAt.cons partW748k19h19_29 (ChainAt.cons partW748k19h19_30 (ChainAt.cons partW748k19h19_31 (ChainAt.cons partW748k19h19_32 (ChainAt.cons partW748k19h19_33 (ChainAt.cons partW748k19h19_34 (ChainAt.cons partW748k19h19_35 (ChainAt.endAt partW748k19h19_36)))))))))

private theorem partW748k19h19_37 : entry false policyW748k19h19 19 19 60998 60201 5 990713 38174 76348 = true := by
  decide +kernel

private theorem partW748k19h19_38 : entry false policyW748k19h19 19 19 60201 59786 5 984237 38174 76348 = true := by
  decide +kernel

private theorem partW748k19h19_39 : entry false policyW748k19h19 19 19 59786 59427 5 980849 38174 76348 = true := by
  decide +kernel

private theorem partW748k19h19_41 : entry false policyW748k19h19 19 19 59427 58079 5 977909 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_42 : entry false policyW748k19h19 19 19 58079 57289 5 966785 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_43 : entry false policyW748k19h19 19 19 57289 56842 5 960207 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_44 : entry false policyW748k19h19 19 19 56842 56596 5 956465 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_45 : entry false policyW748k19h19 19 19 56596 56347 5 954398 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_46 : entry false policyW748k19h19 19 19 56347 55928 5 952302 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_47 : entry false policyW748k19h19 19 19 55928 55245 5 948766 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_48 : entry false policyW748k19h19 19 19 55245 54101 5 942972 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_49 : entry false policyW748k19h19 19 19 54101 52151 5 933186 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_50 : entry false policyW748k19h19 19 19 52151 48854 5 916264 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_51 : entry false policyW748k19h19 19 19 48854 43152 5 886918 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_52 : entry false policyW748k19h19 19 19 43152 33135 5 833724 38174 57261 = true := by
  decide +kernel

private theorem partW748k19h19_53 : entry false policyW748k19h19 19 19 33135 14314 4 730922 38174 57261 = true := by
  decide +kernel

private theorem chainW748k19h19_54 : ChainAt false policyW748k19h19 19 19 14314 38174 57261 :=
  ChainAt.close (by decide +kernel : min 57261 (Maple.exteriorCost 14314) < 38174)

private theorem partW748k19h19_55 : entry false policyW748k19h19 19 19 59427 58489 5 977909 57261 76348 = true := by
  decide +kernel

private theorem partW748k19h19_56 : entry false policyW748k19h19 19 19 58489 57946 5 970181 57261 76348 = true := by
  decide +kernel

private theorem partW748k19h19_57 : entry false policyW748k19h19 19 19 57946 57624 5 965681 57261 76348 = true := by
  decide +kernel

private theorem partW748k19h19_59 : entry false policyW748k19h19 19 19 57624 56633 5 963001 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_60 : entry false policyW748k19h19 19 19 56633 55977 5 954709 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_61 : entry false policyW748k19h19 19 19 55977 54934 5 949180 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_62 : entry false policyW748k19h19 19 19 54934 53160 5 940322 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_63 : entry false policyW748k19h19 19 19 53160 50128 5 925060 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_64 : entry false policyW748k19h19 19 19 50128 44840 5 898372 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_65 : entry false policyW748k19h19 19 19 44840 35469 5 849820 57261 66804 = true := by
  decide +kernel

private theorem partW748k19h19_66 : entry false policyW748k19h19 19 19 35469 17511 5 756130 57261 66804 = true := by
  decide +kernel

private theorem chainW748k19h19_67 : ChainAt false policyW748k19h19 19 19 17511 57261 66804 :=
  ChainAt.close (by decide +kernel : min 66804 (Maple.exteriorCost 17511) < 57261)

private theorem partW748k19h19_68 : entry false policyW748k19h19 19 19 57624 56707 5 963001 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_69 : entry false policyW748k19h19 19 19 56707 56078 5 955331 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_70 : entry false policyW748k19h19 19 19 56078 55155 5 950032 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_71 : entry false policyW748k19h19 19 19 55155 53567 5 942206 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_72 : entry false policyW748k19h19 19 19 53567 50830 5 928582 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_73 : entry false policyW748k19h19 19 19 50830 46063 5 904622 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_74 : entry false policyW748k19h19 19 19 46063 37528 5 861292 66804 76348 = true := by
  decide +kernel

private theorem partW748k19h19_75 : entry false policyW748k19h19 19 19 37528 20855 5 777686 66804 76348 = true := by
  decide +kernel

private theorem chainW748k19h19_76 : ChainAt false policyW748k19h19 19 19 20855 66804 76348 :=
  ChainAt.close (by decide +kernel : min 76348 (Maple.exteriorCost 20855) < 66804)

private theorem chainW748k19h19_58 : ChainAt false policyW748k19h19 19 19 57624 57261 76348 :=
  ChainAt.split (mid:=66804) (ChainAt.cons partW748k19h19_59 (ChainAt.cons partW748k19h19_60 (ChainAt.cons partW748k19h19_61 (ChainAt.cons partW748k19h19_62 (ChainAt.cons partW748k19h19_63 (ChainAt.cons partW748k19h19_64 (ChainAt.cons partW748k19h19_65 (ChainAt.cons partW748k19h19_66 (chainW748k19h19_67))))))))) (ChainAt.cons partW748k19h19_68 (ChainAt.cons partW748k19h19_69 (ChainAt.cons partW748k19h19_70 (ChainAt.cons partW748k19h19_71 (ChainAt.cons partW748k19h19_72 (ChainAt.cons partW748k19h19_73 (ChainAt.cons partW748k19h19_74 (ChainAt.cons partW748k19h19_75 (chainW748k19h19_76)))))))))

private theorem chainW748k19h19_40 : ChainAt false policyW748k19h19 19 19 59427 38174 76348 :=
  ChainAt.split (mid:=57261) (ChainAt.cons partW748k19h19_41 (ChainAt.cons partW748k19h19_42 (ChainAt.cons partW748k19h19_43 (ChainAt.cons partW748k19h19_44 (ChainAt.cons partW748k19h19_45 (ChainAt.cons partW748k19h19_46 (ChainAt.cons partW748k19h19_47 (ChainAt.cons partW748k19h19_48 (ChainAt.cons partW748k19h19_49 (ChainAt.cons partW748k19h19_50 (ChainAt.cons partW748k19h19_51 (ChainAt.cons partW748k19h19_52 (ChainAt.cons partW748k19h19_53 (chainW748k19h19_54)))))))))))))) (ChainAt.cons partW748k19h19_55 (ChainAt.cons partW748k19h19_56 (ChainAt.cons partW748k19h19_57 (chainW748k19h19_58))))

private theorem chainW748k19h19_23 : ChainAt false policyW748k19h19 19 19 60998 0 76348 :=
  ChainAt.split (mid:=38174) (ChainAt.cons partW748k19h19_24 (ChainAt.cons partW748k19h19_25 (ChainAt.cons partW748k19h19_26 (chainW748k19h19_27)))) (ChainAt.cons partW748k19h19_37 (ChainAt.cons partW748k19h19_38 (ChainAt.cons partW748k19h19_39 (chainW748k19h19_40))))

private theorem partW748k19h19_77 : entry false policyW748k19h19 19 19 70519 69048 5 1076335 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_78 : entry false policyW748k19h19 19 19 69048 68035 5 1061345 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_79 : entry false policyW748k19h19 19 19 68035 67214 5 1051491 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_80 : entry false policyW748k19h19 19 19 67214 66569 5 1043753 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_81 : entry false policyW748k19h19 19 19 66569 66026 5 1037817 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_82 : entry false policyW748k19h19 19 19 66026 65651 5 1032911 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_83 : entry false policyW748k19h19 19 19 65651 65377 5 1029569 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_84 : entry false policyW748k19h19 19 19 65377 65122 5 1027151 76348 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_86 : entry false policyW748k19h19 19 19 65122 63281 5 1024919 76348 108200 = true := by
  decide +kernel

private theorem partW748k19h19_87 : entry false policyW748k19h19 19 19 63281 61972 5 1009257 76348 108200 = true := by
  decide +kernel

private theorem partW748k19h19_88 : entry false policyW748k19h19 19 19 61972 61129 5 998569 76348 108200 = true := by
  decide +kernel

private theorem partW748k19h19_89 : entry false policyW748k19h19 19 19 61129 60639 5 991773 76348 108200 = true := by
  decide +kernel

private theorem partW748k19h19_90 : entry false policyW748k19h19 19 19 60639 60305 5 987801 76348 108200 = true := by
  decide +kernel

private theorem partW748k19h19_92 : entry false policyW748k19h19 19 19 60305 58994 5 985085 76348 92274 = true := by
  decide +kernel

private theorem partW748k19h19_93 : entry false policyW748k19h19 19 19 58994 58168 5 974349 76348 92274 = true := by
  decide +kernel

private theorem partW748k19h19_94 : entry false policyW748k19h19 19 19 58168 57618 5 967523 76348 92274 = true := by
  decide +kernel

private theorem partW748k19h19_95 : entry false policyW748k19h19 19 19 57618 57279 5 962951 76348 92274 = true := by
  decide +kernel

private theorem partW748k19h19_97 : entry false policyW748k19h19 19 19 57279 56288 5 960123 76348 84311 = true := by
  decide +kernel

private theorem partW748k19h19_98 : entry false policyW748k19h19 19 19 56288 55362 5 951804 76348 84311 = true := by
  decide +kernel

private theorem partW748k19h19_99 : entry false policyW748k19h19 19 19 55362 53749 5 943966 76348 84311 = true := by
  decide +kernel

private theorem partW748k19h19_100 : entry false policyW748k19h19 19 19 53749 50936 5 930154 76348 84311 = true := by
  decide +kernel

private theorem partW748k19h19_101 : entry false policyW748k19h19 19 19 50936 45944 5 905562 76348 84311 = true := by
  decide +kernel

private theorem partW748k19h19_102 : entry false policyW748k19h19 19 19 45944 36762 5 860184 76348 84311 = true := by
  decide +kernel

private theorem partW748k19h19_103 : entry false policyW748k19h19 19 19 36762 17457 5 769738 76348 84311 = true := by
  decide +kernel

private theorem chainW748k19h19_104 : ChainAt false policyW748k19h19 19 19 17457 76348 84311 :=
  ChainAt.close (by decide +kernel : min 84311 (Maple.exteriorCost 17457) < 76348)

private theorem chainW748k19h19_101 : ChainAt false policyW748k19h19 19 19 50936 76348 84311 :=
  ChainAt.cons partW748k19h19_101 (ChainAt.cons partW748k19h19_102 (ChainAt.cons partW748k19h19_103 (chainW748k19h19_104)))

private theorem partW748k19h19_105 : entry false policyW748k19h19 19 19 57279 56147 5 960123 84311 92274 = true := by
  decide +kernel

private theorem partW748k19h19_106 : entry false policyW748k19h19 19 19 56147 55008 5 950616 84311 92274 = true := by
  decide +kernel

private theorem partW748k19h19_107 : entry false policyW748k19h19 19 19 55008 52992 5 940952 84311 92274 = true := by
  decide +kernel

private theorem partW748k19h19_108 : entry false policyW748k19h19 19 19 52992 49447 5 923600 84311 92274 = true := by
  decide +kernel

private theorem partW748k19h19_109 : entry false policyW748k19h19 19 19 49447 42873 5 892268 84311 92274 = true := by
  decide +kernel

private theorem partW748k19h19_110 : entry false policyW748k19h19 19 19 42873 29485 5 831032 84311 92274 = true := by
  decide +kernel

private theorem chainW748k19h19_111 : ChainAt false policyW748k19h19 19 19 29485 84311 92274 :=
  ChainAt.close (by decide +kernel : min 92274 (Maple.exteriorCost 29485) < 84311)

private theorem chainW748k19h19_109 : ChainAt false policyW748k19h19 19 19 49447 84311 92274 :=
  ChainAt.cons partW748k19h19_109 (ChainAt.cons partW748k19h19_110 (chainW748k19h19_111))

private theorem chainW748k19h19_96 : ChainAt false policyW748k19h19 19 19 57279 76348 92274 :=
  ChainAt.split (mid:=84311) (ChainAt.cons partW748k19h19_97 (ChainAt.cons partW748k19h19_98 (ChainAt.cons partW748k19h19_99 (ChainAt.cons partW748k19h19_100 (chainW748k19h19_101))))) (ChainAt.cons partW748k19h19_105 (ChainAt.cons partW748k19h19_106 (ChainAt.cons partW748k19h19_107 (ChainAt.cons partW748k19h19_108 (chainW748k19h19_109)))))

private theorem partW748k19h19_112 : entry false policyW748k19h19 19 19 60305 58828 5 985085 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_113 : entry false policyW748k19h19 19 19 58828 57794 5 972981 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_114 : entry false policyW748k19h19 19 19 57794 57058 5 964417 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_115 : entry false policyW748k19h19 19 19 57058 56542 5 958275 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_116 : entry false policyW748k19h19 19 19 56542 56030 5 953945 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_117 : entry false policyW748k19h19 19 19 56030 55163 5 949628 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_118 : entry false policyW748k19h19 19 19 55163 53605 5 942274 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_119 : entry false policyW748k19h19 19 19 53605 50730 5 928912 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_120 : entry false policyW748k19h19 19 19 50730 45287 5 903734 92274 108200 = true := by
  decide +kernel

private theorem partW748k19h19_121 : entry false policyW748k19h19 19 19 45287 33119 5 854030 92274 108200 = true := by
  decide +kernel

private theorem chainW748k19h19_122 : ChainAt false policyW748k19h19 19 19 33119 92274 108200 :=
  ChainAt.close (by decide +kernel : min 108200 (Maple.exteriorCost 33119) < 92274)

private theorem chainW748k19h19_121 : ChainAt false policyW748k19h19 19 19 45287 92274 108200 :=
  ChainAt.cons partW748k19h19_121 (chainW748k19h19_122)

private theorem chainW748k19h19_91 : ChainAt false policyW748k19h19 19 19 60305 76348 108200 :=
  ChainAt.split (mid:=92274) (ChainAt.cons partW748k19h19_92 (ChainAt.cons partW748k19h19_93 (ChainAt.cons partW748k19h19_94 (ChainAt.cons partW748k19h19_95 (chainW748k19h19_96))))) (ChainAt.cons partW748k19h19_112 (ChainAt.cons partW748k19h19_113 (ChainAt.cons partW748k19h19_114 (ChainAt.cons partW748k19h19_115 (ChainAt.cons partW748k19h19_116 (ChainAt.cons partW748k19h19_117 (ChainAt.cons partW748k19h19_118 (ChainAt.cons partW748k19h19_119 (ChainAt.cons partW748k19h19_120 (chainW748k19h19_121))))))))))

private theorem chainW748k19h19_87 : ChainAt false policyW748k19h19 19 19 63281 76348 108200 :=
  ChainAt.cons partW748k19h19_87 (ChainAt.cons partW748k19h19_88 (ChainAt.cons partW748k19h19_89 (ChainAt.cons partW748k19h19_90 (chainW748k19h19_91))))

private theorem partW748k19h19_123 : entry false policyW748k19h19 19 19 65122 62914 5 1024919 108200 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_124 : entry false policyW748k19h19 19 19 62914 60838 5 1006225 108200 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_125 : entry false policyW748k19h19 19 19 60838 58978 5 989417 108200 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_126 : entry false policyW748k19h19 19 19 58978 57153 5 974217 108200 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_127 : entry false policyW748k19h19 19 19 57153 55250 5 959069 108200 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_128 : entry false policyW748k19h19 19 19 55250 52033 5 943014 108200 1000000 = true := by
  decide +kernel

private theorem partW748k19h19_129 : entry false policyW748k19h19 19 19 52033 44640 5 915230 108200 1000000 = true := by
  decide +kernel

private theorem chainW748k19h19_130 : ChainAt false policyW748k19h19 19 19 44640 108200 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44640) < 108200)

private theorem chainW748k19h19_124 : ChainAt false policyW748k19h19 19 19 62914 108200 1000000 :=
  ChainAt.cons partW748k19h19_124 (ChainAt.cons partW748k19h19_125 (ChainAt.cons partW748k19h19_126 (ChainAt.cons partW748k19h19_127 (ChainAt.cons partW748k19h19_128 (ChainAt.cons partW748k19h19_129 (chainW748k19h19_130))))))

private theorem chainW748k19h19_85 : ChainAt false policyW748k19h19 19 19 65122 76348 1000000 :=
  ChainAt.split (mid:=108200) (ChainAt.cons partW748k19h19_86 (chainW748k19h19_87)) (ChainAt.cons partW748k19h19_123 (chainW748k19h19_124))

private theorem chainW748k19h19_16 : ChainAt false policyW748k19h19 19 19 70519 0 1000000 :=
  ChainAt.split (mid:=76348) (ChainAt.cons partW748k19h19_17 (ChainAt.cons partW748k19h19_18 (ChainAt.cons partW748k19h19_19 (ChainAt.cons partW748k19h19_20 (ChainAt.cons partW748k19h19_21 (ChainAt.cons partW748k19h19_22 (chainW748k19h19_23))))))) (ChainAt.cons partW748k19h19_77 (ChainAt.cons partW748k19h19_78 (ChainAt.cons partW748k19h19_79 (ChainAt.cons partW748k19h19_80 (ChainAt.cons partW748k19h19_81 (ChainAt.cons partW748k19h19_82 (ChainAt.cons partW748k19h19_83 (ChainAt.cons partW748k19h19_84 (chainW748k19h19_85)))))))))

private theorem chainW748k19h19_13 : ChainAt false policyW748k19h19 19 19 71645 0 1000000 :=
  ChainAt.cons partW748k19h19_13 (ChainAt.cons partW748k19h19_14 (ChainAt.cons partW748k19h19_15 (chainW748k19h19_16)))

private theorem coverW748k19h19 : Covers false policyW748k19h19 19 19 :=
  ChainAt.cons partW748k19h19_0 (ChainAt.cons partW748k19h19_1 (ChainAt.cons partW748k19h19_2 (ChainAt.cons partW748k19h19_3 (ChainAt.cons partW748k19h19_4 (ChainAt.cons partW748k19h19_5 (ChainAt.cons partW748k19h19_6 (ChainAt.cons partW748k19h19_7 (ChainAt.cons partW748k19h19_8 (ChainAt.cons partW748k19h19_9 (ChainAt.cons partW748k19h19_10 (ChainAt.cons partW748k19h19_11 (ChainAt.cons partW748k19h19_12 (chainW748k19h19_13)))))))))))))

theorem rangeW748k19h19 : Section false 748 751 19 19 :=
  section_of (p:=8850) (u:=98155) (P:=41715) coverW748k19h19 tollW748k19h19 gainW748k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
