module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 519 to 537, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL519k15h15 : Mid.Policy := ⟨519, 537, 37, 15, 10670, 100951, false⟩

private theorem gainL519k15h15 : WorstPoint.Gram.checkGain true 14 33566 519 19 = true := by
  decide +kernel

private theorem tollL519k15h15 : WorstPoint.crestToll policyL519k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL519k15h15_1 : entry false policyL519k15h15 15 15 254000 227645 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL519k15h15_2 : entry false policyL519k15h15 15 15 227645 217286 3 1913489 0 500000 = true := by
  decide +kernel

private theorem partL519k15h15_3 : entry false policyL519k15h15 15 15 217286 211811 3 1869559 0 500000 = true := by
  decide +kernel

private theorem partL519k15h15_4 : entry false policyL519k15h15 15 15 211811 209637 3 1845919 0 500000 = true := by
  decide +kernel

private theorem partL519k15h15_5 : entry false policyL519k15h15 15 15 209637 208032 3 1836447 0 500000 = true := by
  decide +kernel

private theorem partL519k15h15_7 : entry false policyL519k15h15 15 15 208032 193465 3 1829423 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_8 : entry false policyL519k15h15 15 15 193465 186379 3 1764389 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_9 : entry false policyL519k15h15 15 15 186379 183079 3 1731867 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_10 : entry false policyL519k15h15 15 15 183079 176741 3 1716511 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_11 : entry false policyL519k15h15 15 15 176741 172705 3 1686625 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_12 : entry false policyL519k15h15 15 15 172705 170066 3 1667313 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_13 : entry false policyL519k15h15 15 15 170066 168484 4 1654565 0 250000 = true := by
  decide +kernel

private theorem partL519k15h15_15 : entry false policyL519k15h15 15 15 168484 156324 4 1646875 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_16 : entry false policyL519k15h15 15 15 156324 146531 4 1586515 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_17 : entry false policyL519k15h15 15 15 146531 137230 4 1536177 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_18 : entry false policyL519k15h15 15 15 137230 130494 4 1486785 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_19 : entry false policyL519k15h15 15 15 130494 125553 4 1449961 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_20 : entry false policyL519k15h15 15 15 125553 121720 4 1422341 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_21 : entry false policyL519k15h15 15 15 121720 112074 4 1400537 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_22 : entry false policyL519k15h15 15 15 112074 100780 4 1344101 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_23 : entry false policyL519k15h15 15 15 100780 91981 4 1274837 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_24 : entry false policyL519k15h15 15 15 91981 85784 4 1218137 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_25 : entry false policyL519k15h15 15 15 85784 81869 4 1176559 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_26 : entry false policyL519k15h15 15 15 81869 78926 4 1149513 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_27 : entry false policyL519k15h15 15 15 78926 76990 4 1128753 0 125000 = true := by
  decide +kernel

private theorem partL519k15h15_29 : entry false policyL519k15h15 15 15 76990 69722 5 1114885 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_30 : entry false policyL519k15h15 15 15 69722 63533 5 1061199 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_31 : entry false policyL519k15h15 15 15 63533 58651 5 1013233 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_32 : entry false policyL519k15h15 15 15 58651 54799 5 973721 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_33 : entry false policyL519k15h15 15 15 54799 51736 5 941369 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_34 : entry false policyL519k15h15 15 15 51736 49512 5 914823 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_35 : entry false policyL519k15h15 15 15 49512 48047 5 895053 0 62500 = true := by
  decide +kernel

private theorem partL519k15h15_37 : entry false policyL519k15h15 15 15 48047 44454 5 881787 0 31250 = true := by
  decide +kernel

private theorem partL519k15h15_38 : entry false policyL519k15h15 15 15 44454 41215 4 885679734044 0 31250 = true := by
  decide +kernel

private theorem partL519k15h15_39 : entry false policyL519k15h15 15 15 41215 35718 4 900289717348 0 31250 = true := by
  decide +kernel

private theorem partL519k15h15_40 : entry false policyL519k15h15 15 15 35718 26534 4 925363686332 0 31250 = true := by
  decide +kernel

private theorem partL519k15h15_41 : entry false policyL519k15h15 15 15 26534 8393 4 656572 0 31250 = true := by
  decide +kernel

private theorem partL519k15h15_42 : entry false policyL519k15h15 15 15 8393 0 2 371454 0 31250 = true := by
  decide +kernel

private theorem chainL519k15h15_41 : ChainAt false policyL519k15h15 15 15 26534 0 31250 :=
  ChainAt.cons partL519k15h15_41 (ChainAt.endAt partL519k15h15_42)

private theorem partL519k15h15_43 : entry false policyL519k15h15 15 15 48047 41882 5 790453 31250 62500 = true := by
  decide +kernel

private theorem partL519k15h15_44 : entry false policyL519k15h15 15 15 41882 36872 4 775717494384 31250 62500 = true := by
  decide +kernel

private theorem partL519k15h15_45 : entry false policyL519k15h15 15 15 36872 26984 4 653896 31250 62500 = true := by
  decide +kernel

private theorem partL519k15h15_46 : entry false policyL519k15h15 15 15 26984 5281 4 498372 31250 62500 = true := by
  decide +kernel

private theorem chainL519k15h15_47 : ChainAt false policyL519k15h15 15 15 5281 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 5281) < 31250)

private theorem chainL519k15h15_36 : ChainAt false policyL519k15h15 15 15 48047 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL519k15h15_37 (ChainAt.cons partL519k15h15_38 (ChainAt.cons partL519k15h15_39 (ChainAt.cons partL519k15h15_40 (chainL519k15h15_41))))) (ChainAt.cons partL519k15h15_43 (ChainAt.cons partL519k15h15_44 (ChainAt.cons partL519k15h15_45 (ChainAt.cons partL519k15h15_46 (chainL519k15h15_47)))))

private theorem partL519k15h15_48 : entry false policyL519k15h15 15 15 76990 67800 4 994563 62500 125000 = true := by
  decide +kernel

private theorem partL519k15h15_49 : entry false policyL519k15h15 15 15 67800 60040 5 904873 62500 125000 = true := by
  decide +kernel

private theorem partL519k15h15_50 : entry false policyL519k15h15 15 15 60040 53491 5 820121 62500 125000 = true := by
  decide +kernel

private theorem partL519k15h15_51 : entry false policyL519k15h15 15 15 53491 46910 5 739495 62500 125000 = true := by
  decide +kernel

private theorem partL519k15h15_52 : entry false policyL519k15h15 15 15 46910 39589 5 645933 62500 125000 = true := by
  decide +kernel

private theorem partL519k15h15_53 : entry false policyL519k15h15 15 15 39589 27939 4 516070 62500 125000 = true := by
  decide +kernel

private theorem chainL519k15h15_54 : ChainAt false policyL519k15h15 15 15 27939 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 27939) < 62500)

private theorem chainL519k15h15_28 : ChainAt false policyL519k15h15 15 15 76990 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL519k15h15_29 (ChainAt.cons partL519k15h15_30 (ChainAt.cons partL519k15h15_31 (ChainAt.cons partL519k15h15_32 (ChainAt.cons partL519k15h15_33 (ChainAt.cons partL519k15h15_34 (ChainAt.cons partL519k15h15_35 (chainL519k15h15_36)))))))) (ChainAt.cons partL519k15h15_48 (ChainAt.cons partL519k15h15_49 (ChainAt.cons partL519k15h15_50 (ChainAt.cons partL519k15h15_51 (ChainAt.cons partL519k15h15_52 (ChainAt.cons partL519k15h15_53 (chainL519k15h15_54)))))))

private theorem chainL519k15h15_27 : ChainAt false policyL519k15h15 15 15 78926 0 125000 :=
  ChainAt.cons partL519k15h15_27 (chainL519k15h15_28)

private theorem partL519k15h15_55 : entry false policyL519k15h15 15 15 168484 150121 4 1580989 125000 250000 = true := by
  decide +kernel

private theorem partL519k15h15_56 : entry false policyL519k15h15 15 15 150121 130367 4 1465141 125000 250000 = true := by
  decide +kernel

private theorem partL519k15h15_57 : entry false policyL519k15h15 15 15 130367 111527 4 1326623 125000 250000 = true := by
  decide +kernel

private theorem partL519k15h15_58 : entry false policyL519k15h15 15 15 111527 96139 4 1175291 125000 250000 = true := by
  decide +kernel

private theorem partL519k15h15_59 : entry false policyL519k15h15 15 15 96139 81637 4 1030065 125000 250000 = true := by
  decide +kernel

private theorem partL519k15h15_60 : entry false policyL519k15h15 15 15 81637 67556 5 862203 125000 250000 = true := by
  decide +kernel

private theorem partL519k15h15_61 : entry false policyL519k15h15 15 15 67556 48778 5 633679 125000 250000 = true := by
  decide +kernel

private theorem chainL519k15h15_62 : ChainAt false policyL519k15h15 15 15 48778 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48778) < 125000)

private theorem chainL519k15h15_14 : ChainAt false policyL519k15h15 15 15 168484 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL519k15h15_15 (ChainAt.cons partL519k15h15_16 (ChainAt.cons partL519k15h15_17 (ChainAt.cons partL519k15h15_18 (ChainAt.cons partL519k15h15_19 (ChainAt.cons partL519k15h15_20 (ChainAt.cons partL519k15h15_21 (ChainAt.cons partL519k15h15_22 (ChainAt.cons partL519k15h15_23 (ChainAt.cons partL519k15h15_24 (ChainAt.cons partL519k15h15_25 (ChainAt.cons partL519k15h15_26 (chainL519k15h15_27))))))))))))) (ChainAt.cons partL519k15h15_55 (ChainAt.cons partL519k15h15_56 (ChainAt.cons partL519k15h15_57 (ChainAt.cons partL519k15h15_58 (ChainAt.cons partL519k15h15_59 (ChainAt.cons partL519k15h15_60 (ChainAt.cons partL519k15h15_61 (chainL519k15h15_62))))))))

private theorem chainL519k15h15_13 : ChainAt false policyL519k15h15 15 15 170066 0 250000 :=
  ChainAt.cons partL519k15h15_13 (chainL519k15h15_14)

private theorem partL519k15h15_63 : entry false policyL519k15h15 15 15 208032 183183 4 1761391 250000 500000 = true := by
  decide +kernel

private theorem partL519k15h15_64 : entry false policyL519k15h15 15 15 183183 165213 4 1591707 250000 500000 = true := by
  decide +kernel

private theorem partL519k15h15_65 : entry false policyL519k15h15 15 15 165213 139339 4 1450205 250000 500000 = true := by
  decide +kernel

private theorem partL519k15h15_66 : entry false policyL519k15h15 15 15 139339 109581 4 1197407 250000 500000 = true := by
  decide +kernel

private theorem partL519k15h15_67 : entry false policyL519k15h15 15 15 109581 66725 5 562413 250000 500000 = true := by
  decide +kernel

private theorem chainL519k15h15_68 : ChainAt false policyL519k15h15 15 15 66725 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 66725) < 250000)

private theorem chainL519k15h15_6 : ChainAt false policyL519k15h15 15 15 208032 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL519k15h15_7 (ChainAt.cons partL519k15h15_8 (ChainAt.cons partL519k15h15_9 (ChainAt.cons partL519k15h15_10 (ChainAt.cons partL519k15h15_11 (ChainAt.cons partL519k15h15_12 (chainL519k15h15_13))))))) (ChainAt.cons partL519k15h15_63 (ChainAt.cons partL519k15h15_64 (ChainAt.cons partL519k15h15_65 (ChainAt.cons partL519k15h15_66 (ChainAt.cons partL519k15h15_67 (chainL519k15h15_68))))))

private theorem partL519k15h15_69 : entry false policyL519k15h15 15 15 254000 206255 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL519k15h15_70 : entry false policyL519k15h15 15 15 206255 152418 4 1552797 500000 1000000 = true := by
  decide +kernel

private theorem chainL519k15h15_71 : ChainAt false policyL519k15h15 15 15 152418 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 152418) < 500000)

private theorem chainL519k15h15_0 : ChainAt false policyL519k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL519k15h15_1 (ChainAt.cons partL519k15h15_2 (ChainAt.cons partL519k15h15_3 (ChainAt.cons partL519k15h15_4 (ChainAt.cons partL519k15h15_5 (chainL519k15h15_6)))))) (ChainAt.cons partL519k15h15_69 (ChainAt.cons partL519k15h15_70 (chainL519k15h15_71)))

private theorem coverL519k15h15 : Covers false policyL519k15h15 15 15 :=
  chainL519k15h15_0

theorem rangeL519k15h15 : Section 519 537 15 15 :=
  section_of (N:=519) (M:=537) (k:=15) (H:=15) (p:=10670) (u:=100951) (P:=33566) coverL519k15h15 tollL519k15h15 gainL519k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
