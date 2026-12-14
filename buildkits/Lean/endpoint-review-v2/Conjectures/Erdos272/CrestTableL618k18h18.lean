module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 618 to 631, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL618k18h18 : Mid.Policy := ⟨618, 631, 8, 5, 9842, 102272, false⟩

private theorem gainL618k18h18 : WorstPoint.Gram.checkGain true 17 42523 618 14 = true := by
  decide +kernel

private theorem tollL618k18h18 : WorstPoint.crestToll policyL618k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL618k18h18_0 : entry false policyL618k18h18 18 18 254000 158913 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_1 : entry false policyL618k18h18 18 18 158913 139361 4 1598067 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_2 : entry false policyL618k18h18 18 18 139361 129873 4 1496755 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_3 : entry false policyL618k18h18 18 18 129873 125080 4 1445027 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_4 : entry false policyL618k18h18 18 18 125080 122497 4 1418179 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_5 : entry false policyL618k18h18 18 18 122497 115759 4 1403495 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_6 : entry false policyL618k18h18 18 18 115759 110406 4 1364447 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_7 : entry false policyL618k18h18 18 18 110406 106754 4 1332607 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_8 : entry false policyL618k18h18 18 18 106754 104472 4 1310441 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_9 : entry false policyL618k18h18 18 18 104472 102949 5 1296397 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_10 : entry false policyL618k18h18 18 18 102949 101952 5 1286939 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_11 : entry false policyL618k18h18 18 18 101952 101174 5 1280709 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_12 : entry false policyL618k18h18 18 18 101174 100624 5 1275827 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_13 : entry false policyL618k18h18 18 18 100624 100075 5 1272363 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_14 : entry false policyL618k18h18 18 18 100075 99508 5 1268897 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_15 : entry false policyL618k18h18 18 18 99508 99141 5 1265307 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_16 : entry false policyL618k18h18 18 18 99141 98903 5 1262979 0 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_18 : entry false policyL618k18h18 18 18 98903 92443 5 1261465 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_19 : entry false policyL618k18h18 18 18 92443 88685 5 1219689 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_20 : entry false policyL618k18h18 18 18 88685 86333 5 1194713 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_21 : entry false policyL618k18h18 18 18 86333 84840 5 1178811 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_22 : entry false policyL618k18h18 18 18 84840 83959 5 1168605 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_23 : entry false policyL618k18h18 18 18 83959 83413 5 1162539 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_24 : entry false policyL618k18h18 18 18 83413 83111 5 1158765 0 111288 = true := by
  decide +kernel

private theorem partL618k18h18_26 : entry false policyL618k18h18 18 18 83111 79636 5 1156671 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_27 : entry false policyL618k18h18 18 18 79636 77508 5 1132307 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_28 : entry false policyL618k18h18 18 18 77508 75790 4 756749873870 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_29 : entry false policyL618k18h18 18 18 75790 73571 4 763959868668 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_30 : entry false policyL618k18h18 18 18 73571 70579 4 773311861780 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_31 : entry false policyL618k18h18 18 18 70579 66580 4 785995852174 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_32 : entry false policyL618k18h18 18 18 66580 61297 4 803085838720 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_33 : entry false policyL618k18h18 18 18 61297 54273 4 825903819742 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_34 : entry false policyL618k18h18 18 18 54273 44827 4 935374 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_35 : entry false policyL618k18h18 18 18 44827 29050 4 850406 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_36 : entry false policyL618k18h18 18 18 29050 2071 4 685274 0 55644 = true := by
  decide +kernel

private theorem partL618k18h18_37 : entry false policyL618k18h18 18 18 2071 0 2 185544 0 55644 = true := by
  decide +kernel

private theorem chainL618k18h18_27 : ChainAt false policyL618k18h18 18 18 79636 0 55644 :=
  ChainAt.cons partL618k18h18_27 (ChainAt.cons partL618k18h18_28 (ChainAt.cons partL618k18h18_29 (ChainAt.cons partL618k18h18_30 (ChainAt.cons partL618k18h18_31 (ChainAt.cons partL618k18h18_32 (ChainAt.cons partL618k18h18_33 (ChainAt.cons partL618k18h18_34 (ChainAt.cons partL618k18h18_35 (ChainAt.cons partL618k18h18_36 (ChainAt.endAt partL618k18h18_37))))))))))

private theorem partL618k18h18_38 : entry false policyL618k18h18 18 18 83111 80217 5 1061905 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_39 : entry false policyL618k18h18 18 18 80217 78376 5 1037137 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_40 : entry false policyL618k18h18 18 18 78376 76983 5 1021027 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_41 : entry false policyL618k18h18 18 18 76983 76066 5 1008647 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_42 : entry false policyL618k18h18 18 18 76066 75464 5 1000401 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_43 : entry false policyL618k18h18 18 18 75464 75075 5 994947 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_44 : entry false policyL618k18h18 18 18 75075 74783 5 991403 55644 111288 = true := by
  decide +kernel

private theorem partL618k18h18_46 : entry false policyL618k18h18 18 18 74783 71373 4 557517546250 55644 83466 = true := by
  decide +kernel

private theorem partL618k18h18_47 : entry false policyL618k18h18 18 18 71373 66747 4 571479528418 55644 83466 = true := by
  decide +kernel

private theorem partL618k18h18_48 : entry false policyL618k18h18 18 18 66747 60432 4 590583502366 55644 83466 = true := by
  decide +kernel

private theorem partL618k18h18_49 : entry false policyL618k18h18 18 18 60432 51803 4 616971462622 55644 83466 = true := by
  decide +kernel

private theorem partL618k18h18_50 : entry false policyL618k18h18 18 18 51803 39739 4 653631397778 55644 83466 = true := by
  decide +kernel

private theorem partL618k18h18_51 : entry false policyL618k18h18 18 18 39739 19308 4 565418 55644 83466 = true := by
  decide +kernel

private theorem chainL618k18h18_52 : ChainAt false policyL618k18h18 18 18 19308 55644 83466 :=
  ChainAt.close (by decide +kernel : min 83466 (Maple.exteriorCost 19308) < 55644)

private theorem partL618k18h18_53 : entry false policyL618k18h18 18 18 74783 72205 5 916545 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_54 : entry false policyL618k18h18 18 18 72205 70224 5 888371 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_55 : entry false policyL618k18h18 18 18 70224 67694 4 472615338558 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_56 : entry false policyL618k18h18 18 18 67694 64285 4 482909319116 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_57 : entry false policyL618k18h18 18 18 64285 59465 4 496865290764 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_58 : entry false policyL618k18h18 18 18 59465 52701 4 516769245402 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_59 : entry false policyL618k18h18 18 18 52701 41267 4 621392 83466 111288 = true := by
  decide +kernel

private theorem partL618k18h18_60 : entry false policyL618k18h18 18 18 41267 15101 5 551770865078 83466 111288 = true := by
  decide +kernel

private theorem chainL618k18h18_61 : ChainAt false policyL618k18h18 18 18 15101 83466 111288 :=
  ChainAt.close (by decide +kernel : min 111288 (Maple.exteriorCost 15101) < 83466)

private theorem chainL618k18h18_60 : ChainAt false policyL618k18h18 18 18 41267 83466 111288 :=
  ChainAt.cons partL618k18h18_60 (chainL618k18h18_61)

private theorem chainL618k18h18_45 : ChainAt false policyL618k18h18 18 18 74783 55644 111288 :=
  ChainAt.split (mid:=83466) (ChainAt.cons partL618k18h18_46 (ChainAt.cons partL618k18h18_47 (ChainAt.cons partL618k18h18_48 (ChainAt.cons partL618k18h18_49 (ChainAt.cons partL618k18h18_50 (ChainAt.cons partL618k18h18_51 (chainL618k18h18_52))))))) (ChainAt.cons partL618k18h18_53 (ChainAt.cons partL618k18h18_54 (ChainAt.cons partL618k18h18_55 (ChainAt.cons partL618k18h18_56 (ChainAt.cons partL618k18h18_57 (ChainAt.cons partL618k18h18_58 (ChainAt.cons partL618k18h18_59 (chainL618k18h18_60))))))))

private theorem chainL618k18h18_39 : ChainAt false policyL618k18h18 18 18 80217 55644 111288 :=
  ChainAt.cons partL618k18h18_39 (ChainAt.cons partL618k18h18_40 (ChainAt.cons partL618k18h18_41 (ChainAt.cons partL618k18h18_42 (ChainAt.cons partL618k18h18_43 (ChainAt.cons partL618k18h18_44 (chainL618k18h18_45))))))

private theorem chainL618k18h18_25 : ChainAt false policyL618k18h18 18 18 83111 0 111288 :=
  ChainAt.split (mid:=55644) (ChainAt.cons partL618k18h18_26 (chainL618k18h18_27)) (ChainAt.cons partL618k18h18_38 (chainL618k18h18_39))

private theorem partL618k18h18_62 : entry false policyL618k18h18 18 18 98903 93478 5 1087299 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_63 : entry false policyL618k18h18 18 18 93478 88875 5 1035337 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_64 : entry false policyL618k18h18 18 18 88875 84931 5 988477 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_65 : entry false policyL618k18h18 18 18 84931 81367 5 945901 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_66 : entry false policyL618k18h18 18 18 81367 78252 5 905137 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_67 : entry false policyL618k18h18 18 18 78252 75163 5 867389 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_68 : entry false policyL618k18h18 18 18 75163 72323 5 827623 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_69 : entry false policyL618k18h18 18 18 72323 69638 5 788587 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_70 : entry false policyL618k18h18 18 18 69638 66818 5 749007 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_71 : entry false policyL618k18h18 18 18 66818 63904 5 703921 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_72 : entry false policyL618k18h18 18 18 63904 58375 5 652350 111288 1000000 = true := by
  decide +kernel

private theorem partL618k18h18_73 : entry false policyL618k18h18 18 18 58375 46262 5 378362909794 111288 1000000 = true := by
  decide +kernel

private theorem chainL618k18h18_74 : ChainAt false policyL618k18h18 18 18 46262 111288 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46262) < 111288)

private theorem chainL618k18h18_71 : ChainAt false policyL618k18h18 18 18 66818 111288 1000000 :=
  ChainAt.cons partL618k18h18_71 (ChainAt.cons partL618k18h18_72 (ChainAt.cons partL618k18h18_73 (chainL618k18h18_74)))

private theorem chainL618k18h18_17 : ChainAt false policyL618k18h18 18 18 98903 0 1000000 :=
  ChainAt.split (mid:=111288) (ChainAt.cons partL618k18h18_18 (ChainAt.cons partL618k18h18_19 (ChainAt.cons partL618k18h18_20 (ChainAt.cons partL618k18h18_21 (ChainAt.cons partL618k18h18_22 (ChainAt.cons partL618k18h18_23 (ChainAt.cons partL618k18h18_24 (chainL618k18h18_25)))))))) (ChainAt.cons partL618k18h18_62 (ChainAt.cons partL618k18h18_63 (ChainAt.cons partL618k18h18_64 (ChainAt.cons partL618k18h18_65 (ChainAt.cons partL618k18h18_66 (ChainAt.cons partL618k18h18_67 (ChainAt.cons partL618k18h18_68 (ChainAt.cons partL618k18h18_69 (ChainAt.cons partL618k18h18_70 (chainL618k18h18_71))))))))))

private theorem chainL618k18h18_13 : ChainAt false policyL618k18h18 18 18 100624 0 1000000 :=
  ChainAt.cons partL618k18h18_13 (ChainAt.cons partL618k18h18_14 (ChainAt.cons partL618k18h18_15 (ChainAt.cons partL618k18h18_16 (chainL618k18h18_17))))

private theorem coverL618k18h18 : Covers false policyL618k18h18 18 18 :=
  ChainAt.cons partL618k18h18_0 (ChainAt.cons partL618k18h18_1 (ChainAt.cons partL618k18h18_2 (ChainAt.cons partL618k18h18_3 (ChainAt.cons partL618k18h18_4 (ChainAt.cons partL618k18h18_5 (ChainAt.cons partL618k18h18_6 (ChainAt.cons partL618k18h18_7 (ChainAt.cons partL618k18h18_8 (ChainAt.cons partL618k18h18_9 (ChainAt.cons partL618k18h18_10 (ChainAt.cons partL618k18h18_11 (ChainAt.cons partL618k18h18_12 (chainL618k18h18_13)))))))))))))

theorem rangeL618k18h18 : Section 618 631 18 18 :=
  section_of (p:=9842) (u:=102272) (P:=42523) coverL618k18h18 tollL618k18h18 gainL618k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
