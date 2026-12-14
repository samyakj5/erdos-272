module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k10h10 : Mid.Policy := ⟨450, 499, 36, 10, 10341, 94098, false⟩

private theorem gainS450k10h10 : WorstPoint.Gram.checkGain true 10 21365 450 50 = true := by
  decide +kernel

private theorem tollS450k10h10 : WorstPoint.crestToll policyS450k10h10 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k10h10_1 : entry true policyS450k10h10 10 10 254000 228745 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS450k10h10_2 : entry true policyS450k10h10 10 10 228745 220466 2 1918093 0 500000 = true := by
  decide +kernel

private theorem partS450k10h10_3 : entry true policyS450k10h10 10 10 220466 216433 2 1883155 0 500000 = true := by
  decide +kernel

private theorem partS450k10h10_4 : entry true policyS450k10h10 10 10 216433 214622 2 1865897 0 500000 = true := by
  decide +kernel

private theorem partS450k10h10_6 : entry true policyS450k10h10 10 10 214622 198984 2 1858095 0 250000 = true := by
  decide +kernel

private theorem partS450k10h10_7 : entry true policyS450k10h10 10 10 198984 191793 2 1789307 0 250000 = true := by
  decide +kernel

private theorem partS450k10h10_8 : entry true policyS450k10h10 10 10 191793 188302 2 1756769 0 250000 = true := by
  decide +kernel

private theorem partS450k10h10_9 : entry true policyS450k10h10 10 10 188302 186557 2 1740753 0 250000 = true := by
  decide +kernel

private theorem partS450k10h10_10 : entry true policyS450k10h10 10 10 186557 185170 2 1732691 0 250000 = true := by
  decide +kernel

private theorem partS450k10h10_12 : entry true policyS450k10h10 10 10 185170 172473 2 1726257 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_13 : entry true policyS450k10h10 10 10 172473 162262 2 1666197 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_14 : entry true policyS450k10h10 10 10 162262 154522 2 1616273 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_15 : entry true policyS450k10h10 10 10 154522 146973 2 4047581419 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_16 : entry true policyS450k10h10 10 10 146973 138194 2 4047542531 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_17 : entry true policyS450k10h10 10 10 138194 128146 2 4047496027 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_18 : entry true policyS450k10h10 10 10 128146 119297 2 4047440947 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_19 : entry true policyS450k10h10 10 10 119297 103650 2 4047390623 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_20 : entry true policyS450k10h10 10 10 103650 86132 2 4049296839 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_21 : entry true policyS450k10h10 10 10 86132 72840 2 4049182981 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_22 : entry true policyS450k10h10 10 10 72840 62510 3 4049088605 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_23 : entry true policyS450k10h10 10 10 62510 55884 3 4051009131 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_24 : entry true policyS450k10h10 10 10 55884 50715 3 4050954643 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_25 : entry true policyS450k10h10 10 10 50715 44937 3 4050909851 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_26 : entry true policyS450k10h10 10 10 44937 37845 3 4070857005 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_27 : entry true policyS450k10h10 10 10 37845 29082 3 4070787223 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_28 : entry true policyS450k10h10 10 10 29082 19674 3 3870691009 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_29 : entry true policyS450k10h10 10 10 19674 10436 3 3670569729 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_30 : entry true policyS450k10h10 10 10 10436 1818 3 3270416899 0 125000 = true := by
  decide +kernel

private theorem partS450k10h10_31 : entry true policyS450k10h10 10 10 1818 0 2 175554 0 125000 = true := by
  decide +kernel

private theorem chainS450k10h10_27 : ChainAt true policyS450k10h10 10 10 37845 0 125000 :=
  ChainAt.cons partS450k10h10_27 (ChainAt.cons partS450k10h10_28 (ChainAt.cons partS450k10h10_29 (ChainAt.cons partS450k10h10_30 (ChainAt.endAt partS450k10h10_31))))

private theorem chainS450k10h10_13 : ChainAt true policyS450k10h10 10 10 172473 0 125000 :=
  ChainAt.cons partS450k10h10_13 (ChainAt.cons partS450k10h10_14 (ChainAt.cons partS450k10h10_15 (ChainAt.cons partS450k10h10_16 (ChainAt.cons partS450k10h10_17 (ChainAt.cons partS450k10h10_18 (ChainAt.cons partS450k10h10_19 (ChainAt.cons partS450k10h10_20 (ChainAt.cons partS450k10h10_21 (ChainAt.cons partS450k10h10_22 (ChainAt.cons partS450k10h10_23 (ChainAt.cons partS450k10h10_24 (ChainAt.cons partS450k10h10_25 (ChainAt.cons partS450k10h10_26 (chainS450k10h10_27))))))))))))))

private theorem partS450k10h10_32 : entry true policyS450k10h10 10 10 185170 172015 2 1678105 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_33 : entry true policyS450k10h10 10 10 172015 160556 2 1602125 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_34 : entry true policyS450k10h10 10 10 160556 151253 2 1532263 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_35 : entry true policyS450k10h10 10 10 151253 138994 2 1472601 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_36 : entry true policyS450k10h10 10 10 138994 123416 2 4049393247 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_37 : entry true policyS450k10h10 10 10 123416 107960 2 4049277459 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_38 : entry true policyS450k10h10 10 10 107960 93571 2 4049147791 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_39 : entry true policyS450k10h10 10 10 93571 76800 3 4049007139 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_40 : entry true policyS450k10h10 10 10 76800 60908 3 794725 125000 250000 = true := by
  decide +kernel

private theorem partS450k10h10_41 : entry true policyS450k10h10 10 10 60908 39239 3 447429 125000 250000 = true := by
  decide +kernel

private theorem chainS450k10h10_42 : ChainAt true policyS450k10h10 10 10 39239 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 39239) < 125000)

private theorem chainS450k10h10_33 : ChainAt true policyS450k10h10 10 10 172015 125000 250000 :=
  ChainAt.cons partS450k10h10_33 (ChainAt.cons partS450k10h10_34 (ChainAt.cons partS450k10h10_35 (ChainAt.cons partS450k10h10_36 (ChainAt.cons partS450k10h10_37 (ChainAt.cons partS450k10h10_38 (ChainAt.cons partS450k10h10_39 (ChainAt.cons partS450k10h10_40 (ChainAt.cons partS450k10h10_41 (chainS450k10h10_42)))))))))

private theorem chainS450k10h10_11 : ChainAt true policyS450k10h10 10 10 185170 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k10h10_12 (chainS450k10h10_13)) (ChainAt.cons partS450k10h10_32 (chainS450k10h10_33))

private theorem partS450k10h10_43 : entry true policyS450k10h10 10 10 214622 192223 2 1802673 250000 500000 = true := by
  decide +kernel

private theorem partS450k10h10_44 : entry true policyS450k10h10 10 10 192223 183533 2 1656335 250000 500000 = true := by
  decide +kernel

private theorem partS450k10h10_45 : entry true policyS450k10h10 10 10 183533 173837 2 1594281 250000 500000 = true := by
  decide +kernel

private theorem partS450k10h10_46 : entry true policyS450k10h10 10 10 173837 158441 2 1520577 250000 500000 = true := by
  decide +kernel

private theorem partS450k10h10_47 : entry true policyS450k10h10 10 10 158441 137936 2 1391035 250000 500000 = true := by
  decide +kernel

private theorem partS450k10h10_48 : entry true policyS450k10h10 10 10 137936 116180 2 1181003 250000 500000 = true := by
  decide +kernel

private theorem partS450k10h10_49 : entry true policyS450k10h10 10 10 116180 84989 3 834971 250000 500000 = true := by
  decide +kernel

private theorem chainS450k10h10_50 : ChainAt true policyS450k10h10 10 10 84989 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 84989) < 250000)

private theorem chainS450k10h10_5 : ChainAt true policyS450k10h10 10 10 214622 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k10h10_6 (ChainAt.cons partS450k10h10_7 (ChainAt.cons partS450k10h10_8 (ChainAt.cons partS450k10h10_9 (ChainAt.cons partS450k10h10_10 (chainS450k10h10_11)))))) (ChainAt.cons partS450k10h10_43 (ChainAt.cons partS450k10h10_44 (ChainAt.cons partS450k10h10_45 (ChainAt.cons partS450k10h10_46 (ChainAt.cons partS450k10h10_47 (ChainAt.cons partS450k10h10_48 (ChainAt.cons partS450k10h10_49 (chainS450k10h10_50))))))))

private theorem partS450k10h10_51 : entry true policyS450k10h10 10 10 254000 205377 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k10h10_52 : entry true policyS450k10h10 10 10 205377 161316 2 1539821 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k10h10_53 : ChainAt true policyS450k10h10 10 10 161316 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 161316) < 500000)

private theorem chainS450k10h10_0 : ChainAt true policyS450k10h10 10 10 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k10h10_1 (ChainAt.cons partS450k10h10_2 (ChainAt.cons partS450k10h10_3 (ChainAt.cons partS450k10h10_4 (chainS450k10h10_5))))) (ChainAt.cons partS450k10h10_51 (ChainAt.cons partS450k10h10_52 (chainS450k10h10_53)))

private theorem coverS450k10h10 : Covers true policyS450k10h10 10 10 :=
  chainS450k10h10_0

theorem rangeS450k10h10 : Section true 450 499 10 10 :=
  section_of (N:=450) (M:=499) (k:=10) (H:=10) (p:=10341) (u:=94098) (P:=21365) coverS450k10h10 tollS450k10h10 gainS450k10h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
