module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k12h12 : Mid.Policy := ⟨500, 574, 37, 12, 10808, 95737, false⟩

private theorem gainS500k12h12 : WorstPoint.Gram.checkGain true 12 27557 500 75 = true := by
  decide +kernel

private theorem tollS500k12h12 : WorstPoint.crestToll policyS500k12h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k12h12_0 : entry true policyS500k12h12 12 12 254000 251112 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS500k12h12_2 : entry true policyS500k12h12 12 12 251112 224823 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k12h12_3 : entry true policyS500k12h12 12 12 224823 215155 2 1901623 0 500000 = true := by
  decide +kernel

private theorem partS500k12h12_4 : entry true policyS500k12h12 12 12 215155 211754 2 1860395 0 500000 = true := by
  decide +kernel

private theorem partS500k12h12_5 : entry true policyS500k12h12 12 12 211754 210273 2 1845671 0 500000 = true := by
  decide +kernel

private theorem partS500k12h12_7 : entry true policyS500k12h12 12 12 210273 196044 2 1839223 0 250000 = true := by
  decide +kernel

private theorem partS500k12h12_8 : entry true policyS500k12h12 12 12 196044 190875 2 1776077 0 250000 = true := by
  decide +kernel

private theorem partS500k12h12_9 : entry true policyS500k12h12 12 12 190875 188114 2 1752571 0 250000 = true := by
  decide +kernel

private theorem partS500k12h12_10 : entry true policyS500k12h12 12 12 188114 186640 2 1739887 0 250000 = true := by
  decide +kernel

private theorem partS500k12h12_12 : entry true policyS500k12h12 12 12 186640 174755 2 1733077 0 125000 = true := by
  decide +kernel

private theorem partS500k12h12_13 : entry true policyS500k12h12 12 12 174755 165228 2 1677151 0 125000 = true := by
  decide +kernel

private theorem partS500k12h12_14 : entry true policyS500k12h12 12 12 165228 158583 2 1630931 0 125000 = true := by
  decide +kernel

private theorem partS500k12h12_15 : entry true policyS500k12h12 12 12 158583 154264 2 1597901 0 125000 = true := by
  decide +kernel

private theorem partS500k12h12_16 : entry true policyS500k12h12 12 12 154264 151514 2 1576061 0 125000 = true := by
  decide +kernel

private theorem partS500k12h12_17 : entry true policyS500k12h12 12 12 151514 149677 2 1561993 0 125000 = true := by
  decide +kernel

private theorem partS500k12h12_19 : entry true policyS500k12h12 12 12 149677 138359 3 1552527 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_20 : entry true policyS500k12h12 12 12 138359 127665 3 1492867 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_21 : entry true policyS500k12h12 12 12 127665 118175 3 1434211 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_22 : entry true policyS500k12h12 12 12 118175 105545 3 1380065 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_23 : entry true policyS500k12h12 12 12 105545 93144 3 1304509 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_24 : entry true policyS500k12h12 12 12 93144 82465 3 1225783 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_25 : entry true policyS500k12h12 12 12 82465 74443 3 1153671 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_26 : entry true policyS500k12h12 12 12 74443 68603 4 1096371 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_27 : entry true policyS500k12h12 12 12 68603 63639 4 1052689 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_28 : entry true policyS500k12h12 12 12 63639 59366 4 1014073 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_29 : entry true policyS500k12h12 12 12 59366 55933 4 979607 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_30 : entry true policyS500k12h12 12 12 55933 52382 4 951009 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_31 : entry true policyS500k12h12 12 12 52382 49265 4 920487 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_32 : entry true policyS500k12h12 12 12 49265 46732 4 892831 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_33 : entry true policyS500k12h12 12 12 46732 44545 4 869705 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_34 : entry true policyS500k12h12 12 12 44545 42979 4 849229 0 62500 = true := by
  decide +kernel

private theorem partS500k12h12_36 : entry true policyS500k12h12 12 12 42979 38161 4 834257 0 31250 = true := by
  decide +kernel

private theorem partS500k12h12_37 : entry true policyS500k12h12 12 12 38161 34428 4 786395 0 31250 = true := by
  decide +kernel

private theorem partS500k12h12_38 : entry true policyS500k12h12 12 12 34428 31427 4 747193 0 31250 = true := by
  decide +kernel

private theorem partS500k12h12_39 : entry true policyS500k12h12 12 12 31427 28922 4 714109 0 31250 = true := by
  decide +kernel

private theorem partS500k12h12_40 : entry true policyS500k12h12 12 12 28922 27130 4 685261 0 31250 = true := by
  decide +kernel

private theorem partS500k12h12_42 : entry true policyS500k12h12 12 12 27130 24331 4 663849 0 15625 = true := by
  decide +kernel

private theorem partS500k12h12_43 : entry true policyS500k12h12 12 12 24331 22354 4 628937 0 15625 = true := by
  decide +kernel

private theorem partS500k12h12_45 : entry true policyS500k12h12 12 12 22354 20237 4 603053 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_46 : entry true policyS500k12h12 12 12 20237 18916 4 574029 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_47 : entry true policyS500k12h12 12 12 18916 18017 4 555143 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_48 : entry true policyS500k12h12 12 12 18017 17484 4 541911 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_49 : entry true policyS500k12h12 12 12 17484 17206 4 533911 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_50 : entry true policyS500k12h12 12 12 17206 16664 3 1062967592654 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_51 : entry true policyS500k12h12 12 12 16664 15181 3 1065673587030 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_52 : entry true policyS500k12h12 12 12 15181 10886 3 1073101570946 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_53 : entry true policyS500k12h12 12 12 10886 0 3 1094811517154 0 7812 = true := by
  decide +kernel

private theorem partS500k12h12_54 : entry true policyS500k12h12 12 12 22354 19962 4 564145 7812 15625 = true := by
  decide +kernel

private theorem partS500k12h12_55 : entry true policyS500k12h12 12 12 19962 18372 4 527715 7812 15625 = true := by
  decide +kernel

private theorem partS500k12h12_56 : entry true policyS500k12h12 12 12 18372 17394 4 501979 7812 15625 = true := by
  decide +kernel

private theorem partS500k12h12_57 : entry true policyS500k12h12 12 12 17394 15500 3 1030459515898 7812 15625 = true := by
  decide +kernel

private theorem partS500k12h12_58 : entry true policyS500k12h12 12 12 15500 9945 3 1039865491474 7812 15625 = true := by
  decide +kernel

private theorem partS500k12h12_59 : entry true policyS500k12h12 12 12 9945 0 3 331862 7812 15625 = true := by
  decide +kernel

private theorem chainS500k12h12_44 : ChainAt true policyS500k12h12 12 12 22354 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partS500k12h12_45 (ChainAt.cons partS500k12h12_46 (ChainAt.cons partS500k12h12_47 (ChainAt.cons partS500k12h12_48 (ChainAt.cons partS500k12h12_49 (ChainAt.cons partS500k12h12_50 (ChainAt.cons partS500k12h12_51 (ChainAt.cons partS500k12h12_52 (ChainAt.endAt partS500k12h12_53))))))))) (ChainAt.cons partS500k12h12_54 (ChainAt.cons partS500k12h12_55 (ChainAt.cons partS500k12h12_56 (ChainAt.cons partS500k12h12_57 (ChainAt.cons partS500k12h12_58 (ChainAt.endAt partS500k12h12_59))))))

private theorem partS500k12h12_60 : entry true policyS500k12h12 12 12 27130 23820 4 593079 15625 31250 = true := by
  decide +kernel

private theorem partS500k12h12_61 : entry true policyS500k12h12 12 12 23820 21299 4 543299 15625 31250 = true := by
  decide +kernel

private theorem partS500k12h12_62 : entry true policyS500k12h12 12 12 21299 19517 4 501827 15625 31250 = true := by
  decide +kernel

private theorem partS500k12h12_64 : entry true policyS500k12h12 12 12 19517 17502 4 470129 15625 23437 = true := by
  decide +kernel

private theorem partS500k12h12_65 : entry true policyS500k12h12 12 12 17502 14038 3 998507429736 15625 23437 = true := by
  decide +kernel

private theorem partS500k12h12_66 : entry true policyS500k12h12 12 12 14038 3598 3 353402 15625 23437 = true := by
  decide +kernel

private theorem chainS500k12h12_67 : ChainAt true policyS500k12h12 12 12 3598 15625 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 3598) < 15625)

private theorem partS500k12h12_68 : entry true policyS500k12h12 12 12 19517 15311 4 408209 23437 31250 = true := by
  decide +kernel

private theorem partS500k12h12_69 : entry true policyS500k12h12 12 12 15311 3247 3 296164 23437 31250 = true := by
  decide +kernel

private theorem chainS500k12h12_70 : ChainAt true policyS500k12h12 12 12 3247 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 3247) < 23437)

private theorem chainS500k12h12_63 : ChainAt true policyS500k12h12 12 12 19517 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partS500k12h12_64 (ChainAt.cons partS500k12h12_65 (ChainAt.cons partS500k12h12_66 (chainS500k12h12_67)))) (ChainAt.cons partS500k12h12_68 (ChainAt.cons partS500k12h12_69 (chainS500k12h12_70)))

private theorem chainS500k12h12_41 : ChainAt true policyS500k12h12 12 12 27130 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS500k12h12_42 (ChainAt.cons partS500k12h12_43 (chainS500k12h12_44))) (ChainAt.cons partS500k12h12_60 (ChainAt.cons partS500k12h12_61 (ChainAt.cons partS500k12h12_62 (chainS500k12h12_63))))

private theorem partS500k12h12_71 : entry true policyS500k12h12 12 12 42979 36141 4 732009 31250 62500 = true := by
  decide +kernel

private theorem partS500k12h12_72 : entry true policyS500k12h12 12 12 36141 30690 4 643837 31250 62500 = true := by
  decide +kernel

private theorem partS500k12h12_73 : entry true policyS500k12h12 12 12 30690 26409 4 562423 31250 62500 = true := by
  decide +kernel

private theorem partS500k12h12_74 : entry true policyS500k12h12 12 12 26409 21541 4 487561 31250 62500 = true := by
  decide +kernel

private theorem partS500k12h12_75 : entry true policyS500k12h12 12 12 21541 16556 4 381449 31250 62500 = true := by
  decide +kernel

private theorem partS500k12h12_76 : entry true policyS500k12h12 12 12 16556 2774 3 940725145346 31250 62500 = true := by
  decide +kernel

private theorem chainS500k12h12_77 : ChainAt true policyS500k12h12 12 12 2774 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 2774) < 31250)

private theorem chainS500k12h12_76 : ChainAt true policyS500k12h12 12 12 16556 31250 62500 :=
  ChainAt.cons partS500k12h12_76 (chainS500k12h12_77)

private theorem chainS500k12h12_35 : ChainAt true policyS500k12h12 12 12 42979 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS500k12h12_36 (ChainAt.cons partS500k12h12_37 (ChainAt.cons partS500k12h12_38 (ChainAt.cons partS500k12h12_39 (ChainAt.cons partS500k12h12_40 (chainS500k12h12_41)))))) (ChainAt.cons partS500k12h12_71 (ChainAt.cons partS500k12h12_72 (ChainAt.cons partS500k12h12_73 (ChainAt.cons partS500k12h12_74 (ChainAt.cons partS500k12h12_75 (chainS500k12h12_76))))))

private theorem chainS500k12h12_27 : ChainAt true policyS500k12h12 12 12 68603 0 62500 :=
  ChainAt.cons partS500k12h12_27 (ChainAt.cons partS500k12h12_28 (ChainAt.cons partS500k12h12_29 (ChainAt.cons partS500k12h12_30 (ChainAt.cons partS500k12h12_31 (ChainAt.cons partS500k12h12_32 (ChainAt.cons partS500k12h12_33 (ChainAt.cons partS500k12h12_34 (chainS500k12h12_35))))))))

private theorem partS500k12h12_78 : entry true policyS500k12h12 12 12 149677 133997 3 1512195 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_79 : entry true policyS500k12h12 12 12 133997 115074 3 1418247 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_80 : entry true policyS500k12h12 12 12 115074 97383 3 1294823 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_81 : entry true policyS500k12h12 12 12 97383 82401 3 1166223 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_82 : entry true policyS500k12h12 12 12 82401 72156 3 1043261 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_83 : entry true policyS500k12h12 12 12 72156 63402 4 948611 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_84 : entry true policyS500k12h12 12 12 63402 55097 4 858053 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_85 : entry true policyS500k12h12 12 12 55097 46479 4 760221 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_86 : entry true policyS500k12h12 12 12 46479 36320 4 639207 62500 125000 = true := by
  decide +kernel

private theorem partS500k12h12_87 : entry true policyS500k12h12 12 12 36320 23434 4 441041 62500 125000 = true := by
  decide +kernel

private theorem chainS500k12h12_88 : ChainAt true policyS500k12h12 12 12 23434 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 23434) < 62500)

private theorem chainS500k12h12_86 : ChainAt true policyS500k12h12 12 12 46479 62500 125000 :=
  ChainAt.cons partS500k12h12_86 (ChainAt.cons partS500k12h12_87 (chainS500k12h12_88))

private theorem chainS500k12h12_18 : ChainAt true policyS500k12h12 12 12 149677 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k12h12_19 (ChainAt.cons partS500k12h12_20 (ChainAt.cons partS500k12h12_21 (ChainAt.cons partS500k12h12_22 (ChainAt.cons partS500k12h12_23 (ChainAt.cons partS500k12h12_24 (ChainAt.cons partS500k12h12_25 (ChainAt.cons partS500k12h12_26 (chainS500k12h12_27))))))))) (ChainAt.cons partS500k12h12_78 (ChainAt.cons partS500k12h12_79 (ChainAt.cons partS500k12h12_80 (ChainAt.cons partS500k12h12_81 (ChainAt.cons partS500k12h12_82 (ChainAt.cons partS500k12h12_83 (ChainAt.cons partS500k12h12_84 (ChainAt.cons partS500k12h12_85 (chainS500k12h12_86)))))))))

private theorem chainS500k12h12_13 : ChainAt true policyS500k12h12 12 12 174755 0 125000 :=
  ChainAt.cons partS500k12h12_13 (ChainAt.cons partS500k12h12_14 (ChainAt.cons partS500k12h12_15 (ChainAt.cons partS500k12h12_16 (ChainAt.cons partS500k12h12_17 (chainS500k12h12_18)))))

private theorem partS500k12h12_89 : entry true policyS500k12h12 12 12 186640 174395 2 1686345 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_90 : entry true policyS500k12h12 12 12 174395 164924 2 1616185 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_91 : entry true policyS500k12h12 12 12 164924 156301 3 1559335 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_92 : entry true policyS500k12h12 12 12 156301 149348 3 1505329 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_93 : entry true policyS500k12h12 12 12 149348 135570 3 1460019 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_94 : entry true policyS500k12h12 12 12 135570 120087 3 1364785 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_95 : entry true policyS500k12h12 12 12 120087 105728 3 1246915 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_96 : entry true policyS500k12h12 12 12 105728 92372 3 1123419 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_97 : entry true policyS500k12h12 12 12 92372 79404 3 990157 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_98 : entry true policyS500k12h12 12 12 79404 64325 4 832033 125000 250000 = true := by
  decide +kernel

private theorem partS500k12h12_99 : entry true policyS500k12h12 12 12 64325 41877 4 557823 125000 250000 = true := by
  decide +kernel

private theorem chainS500k12h12_100 : ChainAt true policyS500k12h12 12 12 41877 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 41877) < 125000)

private theorem chainS500k12h12_90 : ChainAt true policyS500k12h12 12 12 174395 125000 250000 :=
  ChainAt.cons partS500k12h12_90 (ChainAt.cons partS500k12h12_91 (ChainAt.cons partS500k12h12_92 (ChainAt.cons partS500k12h12_93 (ChainAt.cons partS500k12h12_94 (ChainAt.cons partS500k12h12_95 (ChainAt.cons partS500k12h12_96 (ChainAt.cons partS500k12h12_97 (ChainAt.cons partS500k12h12_98 (ChainAt.cons partS500k12h12_99 (chainS500k12h12_100))))))))))

private theorem chainS500k12h12_11 : ChainAt true policyS500k12h12 12 12 186640 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k12h12_12 (chainS500k12h12_13)) (ChainAt.cons partS500k12h12_89 (chainS500k12h12_90))

private theorem partS500k12h12_101 : entry true policyS500k12h12 12 12 210273 193046 2 1775579 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_102 : entry true policyS500k12h12 12 12 193046 185087 2 1662039 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_103 : entry true policyS500k12h12 12 12 185087 180958 2 1605635 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_104 : entry true policyS500k12h12 12 12 180958 173442 2 1575201 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_105 : entry true policyS500k12h12 12 12 173442 158426 3 1517461 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_106 : entry true policyS500k12h12 12 12 158426 137862 3 1390901 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_107 : entry true policyS500k12h12 12 12 137862 111089 3 1180125 250000 500000 = true := by
  decide +kernel

private theorem partS500k12h12_108 : entry true policyS500k12h12 12 12 111089 73660 4 670603 250000 500000 = true := by
  decide +kernel

private theorem chainS500k12h12_109 : ChainAt true policyS500k12h12 12 12 73660 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 73660) < 250000)

private theorem chainS500k12h12_107 : ChainAt true policyS500k12h12 12 12 137862 250000 500000 :=
  ChainAt.cons partS500k12h12_107 (ChainAt.cons partS500k12h12_108 (chainS500k12h12_109))

private theorem chainS500k12h12_6 : ChainAt true policyS500k12h12 12 12 210273 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k12h12_7 (ChainAt.cons partS500k12h12_8 (ChainAt.cons partS500k12h12_9 (ChainAt.cons partS500k12h12_10 (chainS500k12h12_11))))) (ChainAt.cons partS500k12h12_101 (ChainAt.cons partS500k12h12_102 (ChainAt.cons partS500k12h12_103 (ChainAt.cons partS500k12h12_104 (ChainAt.cons partS500k12h12_105 (ChainAt.cons partS500k12h12_106 (chainS500k12h12_107)))))))

private theorem partS500k12h12_110 : entry true policyS500k12h12 12 12 251112 206073 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k12h12_111 : entry true policyS500k12h12 12 12 206073 163394 3 1550133 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k12h12_112 : ChainAt true policyS500k12h12 12 12 163394 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163394) < 500000)

private theorem chainS500k12h12_1 : ChainAt true policyS500k12h12 12 12 251112 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k12h12_2 (ChainAt.cons partS500k12h12_3 (ChainAt.cons partS500k12h12_4 (ChainAt.cons partS500k12h12_5 (chainS500k12h12_6))))) (ChainAt.cons partS500k12h12_110 (ChainAt.cons partS500k12h12_111 (chainS500k12h12_112)))

private theorem coverS500k12h12 : Covers true policyS500k12h12 12 12 :=
  ChainAt.cons partS500k12h12_0 (chainS500k12h12_1)

theorem rangeS500k12h12 : Section true 500 574 12 12 :=
  section_of (N:=500) (M:=574) (k:=12) (H:=12) (p:=10808) (u:=95737) (P:=27557) coverS500k12h12 tollS500k12h12 gainS500k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
