module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k16h16 : Mid.Policy := ⟨538, 574, 37, 16, 11356, 100686, false⟩

private theorem gainS538k16h16 : WorstPoint.Gram.checkGain true 16 38920 538 37 = true := by
  decide +kernel

private theorem tollS538k16h16 : WorstPoint.crestToll policyS538k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k16h16_1 : entry true policyS538k16h16 16 16 254000 226063 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS538k16h16_2 : entry true policyS538k16h16 16 16 226063 213228 4 1906845 0 500000 = true := by
  decide +kernel

private theorem partS538k16h16_3 : entry true policyS538k16h16 16 16 213228 208260 4 1852067 0 500000 = true := by
  decide +kernel

private theorem partS538k16h16_4 : entry true policyS538k16h16 16 16 208260 205580 4 1830423 0 500000 = true := by
  decide +kernel

private theorem partS538k16h16_5 : entry true policyS538k16h16 16 16 205580 202336 4 1818639 0 500000 = true := by
  decide +kernel

private theorem partS538k16h16_7 : entry true policyS538k16h16 16 16 202336 186839 4 1804273 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_8 : entry true policyS538k16h16 16 16 186839 179627 4 1733997 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_9 : entry true policyS538k16h16 16 16 179627 169798 4 1700299 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_10 : entry true policyS538k16h16 16 16 169798 163629 4 1653265 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_11 : entry true policyS538k16h16 16 16 163629 159776 4 1623045 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_12 : entry true policyS538k16h16 16 16 159776 156960 4 1603881 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_13 : entry true policyS538k16h16 16 16 156960 155075 4 1589729 0 250000 = true := by
  decide +kernel

private theorem partS538k16h16_15 : entry true policyS538k16h16 16 16 155075 141313 4 1580185 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_16 : entry true policyS538k16h16 16 16 141313 130911 4 1508667 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_17 : entry true policyS538k16h16 16 16 130911 123622 4 1452267 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_18 : entry true policyS538k16h16 16 16 123622 113888 4 1411399 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_19 : entry true policyS538k16h16 16 16 113888 104929 4 1354893 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_20 : entry true policyS538k16h16 16 16 104929 97581 5 1300711 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_21 : entry true policyS538k16h16 16 16 97581 90624 5 1254521 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_22 : entry true policyS538k16h16 16 16 90624 85816 5 1209155 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_23 : entry true policyS538k16h16 16 16 85816 82138 5 1176777 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_24 : entry true policyS538k16h16 16 16 82138 79733 5 1151391 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_25 : entry true policyS538k16h16 16 16 79733 77997 5 1134483 0 125000 = true := by
  decide +kernel

private theorem partS538k16h16_27 : entry true policyS538k16h16 16 16 77997 70774 5 1122119 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_28 : entry true policyS538k16h16 16 16 70774 65824 5 1069137 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_29 : entry true policyS538k16h16 16 16 65824 62866 5 1031249 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_30 : entry true policyS538k16h16 16 16 62866 59735 5 745181753104 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_31 : entry true policyS538k16h16 16 16 59735 55540 5 758261740890 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_32 : entry true policyS538k16h16 16 16 55540 49471 5 947678 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_33 : entry true policyS538k16h16 16 16 49471 39795 5 894684 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_34 : entry true policyS538k16h16 16 16 39795 24324 4 802948 0 62500 = true := by
  decide +kernel

private theorem partS538k16h16_35 : entry true policyS538k16h16 16 16 24324 0 4 628848 0 62500 = true := by
  decide +kernel

private theorem chainS538k16h16_27 : ChainAt true policyS538k16h16 16 16 77997 0 62500 :=
  ChainAt.cons partS538k16h16_27 (ChainAt.cons partS538k16h16_28 (ChainAt.cons partS538k16h16_29 (ChainAt.cons partS538k16h16_30 (ChainAt.cons partS538k16h16_31 (ChainAt.cons partS538k16h16_32 (ChainAt.cons partS538k16h16_33 (ChainAt.cons partS538k16h16_34 (ChainAt.endAt partS538k16h16_35))))))))

private theorem partS538k16h16_36 : entry true policyS538k16h16 16 16 77997 68148 5 1003831 62500 125000 = true := by
  decide +kernel

private theorem partS538k16h16_37 : entry true policyS538k16h16 16 16 68148 61831 5 908457 62500 125000 = true := by
  decide +kernel

private theorem partS538k16h16_38 : entry true policyS538k16h16 16 16 61831 57803 5 840579 62500 125000 = true := by
  decide +kernel

private theorem partS538k16h16_39 : entry true policyS538k16h16 16 16 57803 52748 5 793682 62500 125000 = true := by
  decide +kernel

private theorem partS538k16h16_40 : entry true policyS538k16h16 16 16 52748 43531 5 729662 62500 125000 = true := by
  decide +kernel

private theorem partS538k16h16_41 : entry true policyS538k16h16 16 16 43531 25924 5 590566 62500 125000 = true := by
  decide +kernel

private theorem chainS538k16h16_42 : ChainAt true policyS538k16h16 16 16 25924 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 25924) < 62500)

private theorem chainS538k16h16_36 : ChainAt true policyS538k16h16 16 16 77997 62500 125000 :=
  ChainAt.cons partS538k16h16_36 (ChainAt.cons partS538k16h16_37 (ChainAt.cons partS538k16h16_38 (ChainAt.cons partS538k16h16_39 (ChainAt.cons partS538k16h16_40 (ChainAt.cons partS538k16h16_41 (chainS538k16h16_42))))))

private theorem chainS538k16h16_26 : ChainAt true policyS538k16h16 16 16 77997 0 125000 :=
  ChainAt.split (mid:=62500) (chainS538k16h16_27) (chainS538k16h16_36)

private theorem partS538k16h16_43 : entry true policyS538k16h16 16 16 155075 136914 4 1497459 125000 250000 = true := by
  decide +kernel

private theorem partS538k16h16_44 : entry true policyS538k16h16 16 16 136914 116421 4 1374433 125000 250000 = true := by
  decide +kernel

private theorem partS538k16h16_45 : entry true policyS538k16h16 16 16 116421 102586 4 1216893 125000 250000 = true := by
  decide +kernel

private theorem partS538k16h16_46 : entry true policyS538k16h16 16 16 102586 88988 5 1093975 125000 250000 = true := by
  decide +kernel

private theorem partS538k16h16_47 : entry true policyS538k16h16 16 16 88988 75040 5 952359 125000 250000 = true := by
  decide +kernel

private theorem partS538k16h16_48 : entry true policyS538k16h16 16 16 75040 60901 5 767973 125000 250000 = true := by
  decide +kernel

private theorem partS538k16h16_49 : entry true policyS538k16h16 16 16 60901 44922 5 447137 125000 250000 = true := by
  decide +kernel

private theorem chainS538k16h16_50 : ChainAt true policyS538k16h16 16 16 44922 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44922) < 125000)

private theorem chainS538k16h16_14 : ChainAt true policyS538k16h16 16 16 155075 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS538k16h16_15 (ChainAt.cons partS538k16h16_16 (ChainAt.cons partS538k16h16_17 (ChainAt.cons partS538k16h16_18 (ChainAt.cons partS538k16h16_19 (ChainAt.cons partS538k16h16_20 (ChainAt.cons partS538k16h16_21 (ChainAt.cons partS538k16h16_22 (ChainAt.cons partS538k16h16_23 (ChainAt.cons partS538k16h16_24 (ChainAt.cons partS538k16h16_25 (chainS538k16h16_26)))))))))))) (ChainAt.cons partS538k16h16_43 (ChainAt.cons partS538k16h16_44 (ChainAt.cons partS538k16h16_45 (ChainAt.cons partS538k16h16_46 (ChainAt.cons partS538k16h16_47 (ChainAt.cons partS538k16h16_48 (ChainAt.cons partS538k16h16_49 (chainS538k16h16_50))))))))

private theorem chainS538k16h16_13 : ChainAt true policyS538k16h16 16 16 156960 0 250000 :=
  ChainAt.cons partS538k16h16_13 (chainS538k16h16_14)

private theorem partS538k16h16_51 : entry true policyS538k16h16 16 16 202336 176563 4 1724583 250000 500000 = true := by
  decide +kernel

private theorem partS538k16h16_52 : entry true policyS538k16h16 16 16 176563 150539 4 1541827 250000 500000 = true := by
  decide +kernel

private theorem partS538k16h16_53 : entry true policyS538k16h16 16 16 150539 121681 4 1316559 250000 500000 = true := by
  decide +kernel

private theorem partS538k16h16_54 : entry true policyS538k16h16 16 16 121681 88969 5 948731 250000 500000 = true := by
  decide +kernel

private theorem chainS538k16h16_55 : ChainAt true policyS538k16h16 16 16 88969 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 88969) < 250000)

private theorem chainS538k16h16_6 : ChainAt true policyS538k16h16 16 16 202336 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS538k16h16_7 (ChainAt.cons partS538k16h16_8 (ChainAt.cons partS538k16h16_9 (ChainAt.cons partS538k16h16_10 (ChainAt.cons partS538k16h16_11 (ChainAt.cons partS538k16h16_12 (chainS538k16h16_13))))))) (ChainAt.cons partS538k16h16_51 (ChainAt.cons partS538k16h16_52 (ChainAt.cons partS538k16h16_53 (ChainAt.cons partS538k16h16_54 (chainS538k16h16_55)))))

private theorem partS538k16h16_56 : entry true policyS538k16h16 16 16 254000 204650 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS538k16h16_57 : entry true policyS538k16h16 16 16 204650 148686 4 1528835 500000 1000000 = true := by
  decide +kernel

private theorem chainS538k16h16_58 : ChainAt true policyS538k16h16 16 16 148686 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 148686) < 500000)

private theorem chainS538k16h16_0 : ChainAt true policyS538k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS538k16h16_1 (ChainAt.cons partS538k16h16_2 (ChainAt.cons partS538k16h16_3 (ChainAt.cons partS538k16h16_4 (ChainAt.cons partS538k16h16_5 (chainS538k16h16_6)))))) (ChainAt.cons partS538k16h16_56 (ChainAt.cons partS538k16h16_57 (chainS538k16h16_58)))

private theorem coverS538k16h16 : Covers true policyS538k16h16 16 16 :=
  chainS538k16h16_0

theorem rangeS538k16h16 : Section true 538 574 16 16 :=
  section_of (N:=538) (M:=574) (k:=16) (H:=16) (p:=11356) (u:=100686) (P:=38920) coverS538k16h16 tollS538k16h16 gainS538k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
