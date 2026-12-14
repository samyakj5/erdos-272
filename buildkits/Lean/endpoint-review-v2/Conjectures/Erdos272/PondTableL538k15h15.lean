module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k15h15 : Mid.Policy := ⟨538, 574, 37, 15, 10577, 99868, false⟩

private theorem gainL538k15h15 : WorstPoint.Gram.checkGain true 14 33291 538 37 = true := by
  decide +kernel

private theorem tollL538k15h15 : WorstPoint.crestToll policyL538k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k15h15_1 : entry false policyL538k15h15 15 15 254000 228050 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL538k15h15_2 : entry false policyL538k15h15 15 15 228050 218024 3 1915185 0 500000 = true := by
  decide +kernel

private theorem partL538k15h15_3 : entry false policyL538k15h15 15 15 218024 212760 3 1872723 0 500000 = true := by
  decide +kernel

private theorem partL538k15h15_4 : entry false policyL538k15h15 15 15 212760 209896 3 1850039 0 500000 = true := by
  decide +kernel

private theorem partL538k15h15_6 : entry false policyL538k15h15 15 15 209896 194646 3 1837579 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_7 : entry false policyL538k15h15 15 15 194646 186979 3 1769751 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_8 : entry false policyL538k15h15 15 15 186979 183642 3 1734645 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_9 : entry false policyL538k15h15 15 15 183642 177205 3 1719141 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_10 : entry false policyL538k15h15 15 15 177205 173318 3 1688831 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_11 : entry false policyL538k15h15 15 15 173318 170099 3 1670261 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_12 : entry false policyL538k15h15 15 15 170099 167646 3 1654725 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_13 : entry false policyL538k15h15 15 15 167646 165572 3 1642785 0 250000 = true := by
  decide +kernel

private theorem partL538k15h15_15 : entry false policyL538k15h15 15 15 165572 153545 3 1632623 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_16 : entry false policyL538k15h15 15 15 153545 144710 3 1572395 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_17 : entry false policyL538k15h15 15 15 144710 138264 3 1526633 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_18 : entry false policyL538k15h15 15 15 138264 132341 4 1492357 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_19 : entry false policyL538k15h15 15 15 132341 127645 4 1460151 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_20 : entry false policyL538k15h15 15 15 127645 123541 4 1434099 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_21 : entry false policyL538k15h15 15 15 123541 114614 4 1410937 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_22 : entry false policyL538k15h15 15 15 114614 103319 4 1359189 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_23 : entry false policyL538k15h15 15 15 103319 93351 4 1290733 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_24 : entry false policyL538k15h15 15 15 93351 85862 4 1227137 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_25 : entry false policyL538k15h15 15 15 85862 80405 4 1177091 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_26 : entry false policyL538k15h15 15 15 80405 76946 4 1139233 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_27 : entry false policyL538k15h15 15 15 76946 74470 4 1114567 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_28 : entry false policyL538k15h15 15 15 74470 72781 4 1096569 0 125000 = true := by
  decide +kernel

private theorem partL538k15h15_30 : entry false policyL538k15h15 15 15 72781 66383 4 1084121 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_31 : entry false policyL538k15h15 15 15 66383 61172 5 1035597 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_32 : entry false policyL538k15h15 15 15 61172 56745 5 994321 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_33 : entry false policyL538k15h15 15 15 56745 52622 5 957851 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_34 : entry false policyL538k15h15 15 15 52622 49713 5 922581 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_35 : entry false policyL538k15h15 15 15 49713 47533 5 896859 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_36 : entry false policyL538k15h15 15 15 47533 45790 5 877085 0 62500 = true := by
  decide +kernel

private theorem partL538k15h15_38 : entry false policyL538k15h15 15 15 45790 41375 5 860945 0 31250 = true := by
  decide +kernel

private theorem partL538k15h15_39 : entry false policyL538k15h15 15 15 41375 38060 5 818635 0 31250 = true := by
  decide +kernel

private theorem partL538k15h15_40 : entry false policyL538k15h15 15 15 38060 35708 5 785361 0 31250 = true := by
  decide +kernel

private theorem partL538k15h15_41 : entry false policyL538k15h15 15 15 35708 31706 4 927119687982 0 31250 = true := by
  decide +kernel

private theorem partL538k15h15_42 : entry false policyL538k15h15 15 15 31706 24625 4 717248 0 31250 = true := by
  decide +kernel

private theorem partL538k15h15_43 : entry false policyL538k15h15 15 15 24625 8948 4 632696 0 31250 = true := by
  decide +kernel

private theorem partL538k15h15_44 : entry false policyL538k15h15 15 15 8948 0 2 383376 0 31250 = true := by
  decide +kernel

private theorem chainL538k15h15_41 : ChainAt false policyL538k15h15 15 15 35708 0 31250 :=
  ChainAt.cons partL538k15h15_41 (ChainAt.cons partL538k15h15_42 (ChainAt.cons partL538k15h15_43 (ChainAt.endAt partL538k15h15_44)))

private theorem partL538k15h15_45 : entry false policyL538k15h15 15 15 45790 39372 5 765031 31250 62500 = true := by
  decide +kernel

private theorem partL538k15h15_46 : entry false policyL538k15h15 15 15 39372 34612 5 687065 31250 62500 = true := by
  decide +kernel

private theorem partL538k15h15_47 : entry false policyL538k15h15 15 15 34612 27689 4 622206 31250 62500 = true := by
  decide +kernel

private theorem partL538k15h15_48 : entry false policyL538k15h15 15 15 27689 11484 4 511270 31250 62500 = true := by
  decide +kernel

private theorem chainL538k15h15_49 : ChainAt false policyL538k15h15 15 15 11484 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 11484) < 31250)

private theorem chainL538k15h15_48 : ChainAt false policyL538k15h15 15 15 27689 31250 62500 :=
  ChainAt.cons partL538k15h15_48 (chainL538k15h15_49)

private theorem chainL538k15h15_37 : ChainAt false policyL538k15h15 15 15 45790 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL538k15h15_38 (ChainAt.cons partL538k15h15_39 (ChainAt.cons partL538k15h15_40 (chainL538k15h15_41)))) (ChainAt.cons partL538k15h15_45 (ChainAt.cons partL538k15h15_46 (ChainAt.cons partL538k15h15_47 (chainL538k15h15_48))))

private theorem partL538k15h15_50 : entry false policyL538k15h15 15 15 72781 63186 4 954697 62500 125000 = true := by
  decide +kernel

private theorem partL538k15h15_51 : entry false policyL538k15h15 15 15 63186 55305 5 855675 62500 125000 = true := by
  decide +kernel

private theorem partL538k15h15_52 : entry false policyL538k15h15 15 15 55305 47428 5 762857 62500 125000 = true := by
  decide +kernel

private theorem partL538k15h15_53 : entry false policyL538k15h15 15 15 47428 38634 5 653903 62500 125000 = true := by
  decide +kernel

private theorem partL538k15h15_54 : entry false policyL538k15h15 15 15 38634 28423 5 495747 62500 125000 = true := by
  decide +kernel

private theorem chainL538k15h15_55 : ChainAt false policyL538k15h15 15 15 28423 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28423) < 62500)

private theorem chainL538k15h15_29 : ChainAt false policyL538k15h15 15 15 72781 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL538k15h15_30 (ChainAt.cons partL538k15h15_31 (ChainAt.cons partL538k15h15_32 (ChainAt.cons partL538k15h15_33 (ChainAt.cons partL538k15h15_34 (ChainAt.cons partL538k15h15_35 (ChainAt.cons partL538k15h15_36 (chainL538k15h15_37)))))))) (ChainAt.cons partL538k15h15_50 (ChainAt.cons partL538k15h15_51 (ChainAt.cons partL538k15h15_52 (ChainAt.cons partL538k15h15_53 (ChainAt.cons partL538k15h15_54 (chainL538k15h15_55))))))

private theorem chainL538k15h15_27 : ChainAt false policyL538k15h15 15 15 76946 0 125000 :=
  ChainAt.cons partL538k15h15_27 (ChainAt.cons partL538k15h15_28 (chainL538k15h15_29))

private theorem partL538k15h15_56 : entry false policyL538k15h15 15 15 165572 148639 3 1563303 125000 250000 = true := by
  decide +kernel

private theorem partL538k15h15_57 : entry false policyL538k15h15 15 15 148639 129144 4 1455303 125000 250000 = true := by
  decide +kernel

private theorem partL538k15h15_58 : entry false policyL538k15h15 15 15 129144 110546 4 1317453 125000 250000 = true := by
  decide +kernel

private theorem partL538k15h15_59 : entry false policyL538k15h15 15 15 110546 94637 4 1166723 125000 250000 = true := by
  decide +kernel

private theorem partL538k15h15_60 : entry false policyL538k15h15 15 15 94637 78726 4 1014405 125000 250000 = true := by
  decide +kernel

private theorem partL538k15h15_61 : entry false policyL538k15h15 15 15 78726 63200 5 822555 125000 250000 = true := by
  decide +kernel

private theorem partL538k15h15_62 : entry false policyL538k15h15 15 15 63200 40998 5 526479 125000 250000 = true := by
  decide +kernel

private theorem chainL538k15h15_63 : ChainAt false policyL538k15h15 15 15 40998 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40998) < 125000)

private theorem chainL538k15h15_14 : ChainAt false policyL538k15h15 15 15 165572 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL538k15h15_15 (ChainAt.cons partL538k15h15_16 (ChainAt.cons partL538k15h15_17 (ChainAt.cons partL538k15h15_18 (ChainAt.cons partL538k15h15_19 (ChainAt.cons partL538k15h15_20 (ChainAt.cons partL538k15h15_21 (ChainAt.cons partL538k15h15_22 (ChainAt.cons partL538k15h15_23 (ChainAt.cons partL538k15h15_24 (ChainAt.cons partL538k15h15_25 (ChainAt.cons partL538k15h15_26 (chainL538k15h15_27))))))))))))) (ChainAt.cons partL538k15h15_56 (ChainAt.cons partL538k15h15_57 (ChainAt.cons partL538k15h15_58 (ChainAt.cons partL538k15h15_59 (ChainAt.cons partL538k15h15_60 (ChainAt.cons partL538k15h15_61 (ChainAt.cons partL538k15h15_62 (chainL538k15h15_63))))))))

private theorem chainL538k15h15_13 : ChainAt false policyL538k15h15 15 15 167646 0 250000 :=
  ChainAt.cons partL538k15h15_13 (chainL538k15h15_14)

private theorem partL538k15h15_64 : entry false policyL538k15h15 15 15 209896 184887 3 1773203 250000 500000 = true := by
  decide +kernel

private theorem partL538k15h15_65 : entry false policyL538k15h15 15 15 184887 167617 3 1604179 250000 500000 = true := by
  decide +kernel

private theorem partL538k15h15_66 : entry false policyL538k15h15 15 15 167617 143296 3 1470337 250000 500000 = true := by
  decide +kernel

private theorem partL538k15h15_67 : entry false policyL538k15h15 15 15 143296 114949 4 1241709 250000 500000 = true := by
  decide +kernel

private theorem partL538k15h15_68 : entry false policyL538k15h15 15 15 114949 78594 4 803639 250000 500000 = true := by
  decide +kernel

private theorem chainL538k15h15_69 : ChainAt false policyL538k15h15 15 15 78594 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 78594) < 250000)

private theorem chainL538k15h15_5 : ChainAt false policyL538k15h15 15 15 209896 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL538k15h15_6 (ChainAt.cons partL538k15h15_7 (ChainAt.cons partL538k15h15_8 (ChainAt.cons partL538k15h15_9 (ChainAt.cons partL538k15h15_10 (ChainAt.cons partL538k15h15_11 (ChainAt.cons partL538k15h15_12 (chainL538k15h15_13)))))))) (ChainAt.cons partL538k15h15_64 (ChainAt.cons partL538k15h15_65 (ChainAt.cons partL538k15h15_66 (ChainAt.cons partL538k15h15_67 (ChainAt.cons partL538k15h15_68 (chainL538k15h15_69))))))

private theorem partL538k15h15_70 : entry false policyL538k15h15 15 15 254000 206540 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL538k15h15_71 : entry false policyL538k15h15 15 15 206540 154901 4 1556945 500000 1000000 = true := by
  decide +kernel

private theorem chainL538k15h15_72 : ChainAt false policyL538k15h15 15 15 154901 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 154901) < 500000)

private theorem chainL538k15h15_0 : ChainAt false policyL538k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL538k15h15_1 (ChainAt.cons partL538k15h15_2 (ChainAt.cons partL538k15h15_3 (ChainAt.cons partL538k15h15_4 (chainL538k15h15_5))))) (ChainAt.cons partL538k15h15_70 (ChainAt.cons partL538k15h15_71 (chainL538k15h15_72)))

private theorem coverL538k15h15 : Covers false policyL538k15h15 15 15 :=
  chainL538k15h15_0

theorem rangeL538k15h15 : Section 538 574 15 15 :=
  section_of (N:=538) (M:=574) (k:=15) (H:=15) (p:=10577) (u:=99868) (P:=33291) coverL538k15h15 tollL538k15h15 gainL538k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
