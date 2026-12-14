module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 647 to 660, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL647k18h18 : Mid.Policy := ⟨647, 660, 8, 5, 9760, 101765, false⟩

private theorem gainL647k18h18 : WorstPoint.Gram.checkGain true 17 43070 647 14 = true := by
  decide +kernel

private theorem tollL647k18h18 : WorstPoint.hitToll policyL647k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL647k18h18_0 : entry false policyL647k18h18 18 18 254000 152359 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_1 : entry false policyL647k18h18 18 18 152359 132796 4 1564529 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_2 : entry false policyL647k18h18 18 18 132796 123127 4 1460849 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_3 : entry false policyL647k18h18 18 18 123127 113024 4 1406781 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_4 : entry false policyL647k18h18 18 18 113024 105030 4 1347963 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_5 : entry false policyL647k18h18 18 18 105030 99822 4 1299535 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_6 : entry false policyL647k18h18 18 18 99822 96676 4 1266987 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_7 : entry false policyL647k18h18 18 18 96676 94446 5 1246913 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_8 : entry false policyL647k18h18 18 18 94446 92670 5 1232485 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_9 : entry false policyL647k18h18 18 18 92670 91453 5 1220871 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_10 : entry false policyL647k18h18 18 18 91453 90575 5 1212849 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_11 : entry false policyL647k18h18 18 18 90575 89957 5 1207029 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_12 : entry false policyL647k18h18 18 18 89957 89339 5 1202915 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_13 : entry false policyL647k18h18 18 18 89339 88897 5 1198787 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_14 : entry false policyL647k18h18 18 18 88897 88590 5 1195825 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_15 : entry false policyL647k18h18 18 18 88590 88366 5 1193765 0 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_17 : entry false policyL647k18h18 18 18 88366 82710 5 1192259 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_18 : entry false policyL647k18h18 18 18 82710 79029 5 1153575 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_19 : entry false policyL647k18h18 18 18 79029 76811 5 1127685 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_20 : entry false policyL647k18h18 18 18 76811 75476 5 1111793 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_21 : entry false policyL647k18h18 18 18 75476 74488 5 1102117 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_22 : entry false policyL647k18h18 18 18 74488 73865 5 1094901 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_23 : entry false policyL647k18h18 18 18 73865 73481 5 1090327 0 97963 = true := by
  decide +kernel

private theorem partL647k18h18_25 : entry false policyL647k18h18 18 18 73481 70374 5 1087497 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_26 : entry false policyL647k18h18 18 18 70374 68434 5 1064325 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_27 : entry false policyL647k18h18 18 18 68434 67057 5 1049597 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_28 : entry false policyL647k18h18 18 18 67057 66233 5 1039017 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_29 : entry false policyL647k18h18 18 18 66233 65730 5 1032633 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_30 : entry false policyL647k18h18 18 18 65730 65420 5 1028717 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_31 : entry false policyL647k18h18 18 18 65420 65015 4 1026294 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_32 : entry false policyL647k18h18 18 18 65015 64344 4 1023122 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_33 : entry false policyL647k18h18 18 18 64344 63215 4 1017846 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_34 : entry false policyL647k18h18 18 18 63215 61329 4 1008904 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_35 : entry false policyL647k18h18 18 18 61329 58162 4 993788 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_36 : entry false policyL647k18h18 18 18 58162 52925 4 967872 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_37 : entry false policyL647k18h18 18 18 52925 44083 4 923418 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_38 : entry false policyL647k18h18 18 18 44083 28800 4 843040 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_39 : entry false policyL647k18h18 18 18 28800 1562 4 682024 0 48981 = true := by
  decide +kernel

private theorem partL647k18h18_40 : entry false policyL647k18h18 18 18 1562 0 2 161290 0 48981 = true := by
  decide +kernel

private theorem chainL647k18h18_27 : ChainAt false policyL647k18h18 18 18 68434 0 48981 :=
  ChainAt.cons partL647k18h18_27 (ChainAt.cons partL647k18h18_28 (ChainAt.cons partL647k18h18_29 (ChainAt.cons partL647k18h18_30 (ChainAt.cons partL647k18h18_31 (ChainAt.cons partL647k18h18_32 (ChainAt.cons partL647k18h18_33 (ChainAt.cons partL647k18h18_34 (ChainAt.cons partL647k18h18_35 (ChainAt.cons partL647k18h18_36 (ChainAt.cons partL647k18h18_37 (ChainAt.cons partL647k18h18_38 (ChainAt.cons partL647k18h18_39 (ChainAt.endAt partL647k18h18_40)))))))))))))

private theorem partL647k18h18_41 : entry false policyL647k18h18 18 18 73481 70548 5 991919 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_42 : entry false policyL647k18h18 18 18 70548 68583 5 965175 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_43 : entry false policyL647k18h18 18 18 68583 66971 5 946785 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_44 : entry false policyL647k18h18 18 18 66971 65944 5 931395 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_45 : entry false policyL647k18h18 18 18 65944 65246 5 921439 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_46 : entry false policyL647k18h18 18 18 65246 64811 5 914603 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_47 : entry false policyL647k18h18 18 18 64811 64555 5 910315 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_48 : entry false policyL647k18h18 18 18 64555 64166 4 907778 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_49 : entry false policyL647k18h18 18 18 64166 63507 4 903912 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_50 : entry false policyL647k18h18 18 18 63507 62375 4 897316 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_51 : entry false policyL647k18h18 18 18 62375 60548 4 885860 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_52 : entry false policyL647k18h18 18 18 60548 57480 4 867006 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_53 : entry false policyL647k18h18 18 18 57480 52370 4 834258 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_54 : entry false policyL647k18h18 18 18 52370 43821 4 776196 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_55 : entry false policyL647k18h18 18 18 43821 28580 4 665862 48981 97963 = true := by
  decide +kernel

private theorem partL647k18h18_56 : entry false policyL647k18h18 18 18 28580 0 4 375076 48981 97963 = true := by
  decide +kernel

private theorem chainL647k18h18_43 : ChainAt false policyL647k18h18 18 18 68583 48981 97963 :=
  ChainAt.cons partL647k18h18_43 (ChainAt.cons partL647k18h18_44 (ChainAt.cons partL647k18h18_45 (ChainAt.cons partL647k18h18_46 (ChainAt.cons partL647k18h18_47 (ChainAt.cons partL647k18h18_48 (ChainAt.cons partL647k18h18_49 (ChainAt.cons partL647k18h18_50 (ChainAt.cons partL647k18h18_51 (ChainAt.cons partL647k18h18_52 (ChainAt.cons partL647k18h18_53 (ChainAt.cons partL647k18h18_54 (ChainAt.cons partL647k18h18_55 (ChainAt.endAt partL647k18h18_56)))))))))))))

private theorem chainL647k18h18_24 : ChainAt false policyL647k18h18 18 18 73481 0 97963 :=
  ChainAt.split (mid:=48981) (ChainAt.cons partL647k18h18_25 (ChainAt.cons partL647k18h18_26 (chainL647k18h18_27))) (ChainAt.cons partL647k18h18_41 (ChainAt.cons partL647k18h18_42 (chainL647k18h18_43)))

private theorem partL647k18h18_57 : entry false policyL647k18h18 18 18 88366 82844 5 1016771 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_58 : entry false policyL647k18h18 18 18 82844 77914 5 960829 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_59 : entry false policyL647k18h18 18 18 77914 73666 5 907159 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_60 : entry false policyL647k18h18 18 18 73666 69640 5 857413 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_61 : entry false policyL647k18h18 18 18 69640 65917 5 806519 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_62 : entry false policyL647k18h18 18 18 65917 62231 5 755325 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_63 : entry false policyL647k18h18 18 18 62231 58388 4 699506 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_64 : entry false policyL647k18h18 18 18 58388 50969 5 633742 97963 1000000 = true := by
  decide +kernel

private theorem partL647k18h18_65 : entry false policyL647k18h18 18 18 50969 35006 5 464056 97963 1000000 = true := by
  decide +kernel

private theorem chainL647k18h18_66 : ChainAt false policyL647k18h18 18 18 35006 97963 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35006) < 97963)

private theorem chainL647k18h18_16 : ChainAt false policyL647k18h18 18 18 88366 0 1000000 :=
  ChainAt.split (mid:=97963) (ChainAt.cons partL647k18h18_17 (ChainAt.cons partL647k18h18_18 (ChainAt.cons partL647k18h18_19 (ChainAt.cons partL647k18h18_20 (ChainAt.cons partL647k18h18_21 (ChainAt.cons partL647k18h18_22 (ChainAt.cons partL647k18h18_23 (chainL647k18h18_24)))))))) (ChainAt.cons partL647k18h18_57 (ChainAt.cons partL647k18h18_58 (ChainAt.cons partL647k18h18_59 (ChainAt.cons partL647k18h18_60 (ChainAt.cons partL647k18h18_61 (ChainAt.cons partL647k18h18_62 (ChainAt.cons partL647k18h18_63 (ChainAt.cons partL647k18h18_64 (ChainAt.cons partL647k18h18_65 (chainL647k18h18_66))))))))))

private theorem chainL647k18h18_13 : ChainAt false policyL647k18h18 18 18 89339 0 1000000 :=
  ChainAt.cons partL647k18h18_13 (ChainAt.cons partL647k18h18_14 (ChainAt.cons partL647k18h18_15 (chainL647k18h18_16)))

private theorem coverL647k18h18 : Covers false policyL647k18h18 18 18 :=
  ChainAt.cons partL647k18h18_0 (ChainAt.cons partL647k18h18_1 (ChainAt.cons partL647k18h18_2 (ChainAt.cons partL647k18h18_3 (ChainAt.cons partL647k18h18_4 (ChainAt.cons partL647k18h18_5 (ChainAt.cons partL647k18h18_6 (ChainAt.cons partL647k18h18_7 (ChainAt.cons partL647k18h18_8 (ChainAt.cons partL647k18h18_9 (ChainAt.cons partL647k18h18_10 (ChainAt.cons partL647k18h18_11 (ChainAt.cons partL647k18h18_12 (chainL647k18h18_13)))))))))))))

theorem rangeL647k18h18 : Section 647 660 18 18 :=
  section_of (p:=9760) (u:=101765) (P:=43070) coverL647k18h18 tollL647k18h18 gainL647k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
