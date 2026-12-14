module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k10h10 : Mid.Policy := ⟨500, 574, 37, 10, 9530, 93172, false⟩

private theorem gainS500k10h10 : WorstPoint.Gram.checkGain true 10 21668 500 75 = true := by
  decide +kernel

private theorem tollS500k10h10 : WorstPoint.crestToll policyS500k10h10 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k10h10_0 : entry true policyS500k10h10 10 10 254000 252407 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS500k10h10_2 : entry true policyS500k10h10 10 10 252407 220708 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k10h10_3 : entry true policyS500k10h10 10 10 220708 208298 2 1884185 0 500000 = true := by
  decide +kernel

private theorem partS500k10h10_4 : entry true policyS500k10h10 10 10 208298 203104 2 1830589 0 500000 = true := by
  decide +kernel

private theorem partS500k10h10_5 : entry true policyS500k10h10 10 10 203104 200226 2 1807685 0 500000 = true := by
  decide +kernel

private theorem partS500k10h10_7 : entry true policyS500k10h10 10 10 200226 183851 2 1794867 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_8 : entry true policyS500k10h10 10 10 183851 171417 2 1720115 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_9 : entry true policyS500k10h10 10 10 171417 163422 2 1661103 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_10 : entry true policyS500k10h10 10 10 163422 158126 2 1622021 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_11 : entry true policyS500k10h10 10 10 158126 154171 2 1595605 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_12 : entry true policyS500k10h10 10 10 154171 151493 2 1575587 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_13 : entry true policyS500k10h10 10 10 151493 149440 2 1561887 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_14 : entry true policyS500k10h10 10 10 149440 147312 2 1551301 0 250000 = true := by
  decide +kernel

private theorem partS500k10h10_16 : entry true policyS500k10h10 10 10 147312 134157 2 1540251 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_17 : entry true policyS500k10h10 10 10 134157 123335 2 1470099 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_18 : entry true policyS500k10h10 10 10 123335 110047 2 1409765 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_19 : entry true policyS500k10h10 10 10 110047 96424 2 1331935 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_20 : entry true policyS500k10h10 10 10 96424 86482 2 1247091 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_21 : entry true policyS500k10h10 10 10 86482 80663 2 1181315 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_22 : entry true policyS500k10h10 10 10 80663 76824 3 1141051 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_23 : entry true policyS500k10h10 10 10 76824 72932 3 1113687 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_24 : entry true policyS500k10h10 10 10 72932 68980 3 1085239 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_25 : entry true policyS500k10h10 10 10 68980 65184 3 1055563 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_26 : entry true policyS500k10h10 10 10 65184 62012 3 1026249 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_27 : entry true policyS500k10h10 10 10 62012 58876 3 1001091 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_28 : entry true policyS500k10h10 10 10 58876 56337 3 975577 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_29 : entry true policyS500k10h10 10 10 56337 53277 3 954419 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_30 : entry true policyS500k10h10 10 10 53277 49978 3 928275 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_31 : entry true policyS500k10h10 10 10 49978 46783 3 899233 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_32 : entry true policyS500k10h10 10 10 46783 43355 3 870177 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_33 : entry true policyS500k10h10 10 10 43355 39982 3 837877 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_34 : entry true policyS500k10h10 10 10 39982 36619 3 804821 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_35 : entry true policyS500k10h10 10 10 36619 33246 3 770445 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_36 : entry true policyS500k10h10 10 10 33246 29906 3 734341 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_37 : entry true policyS500k10h10 10 10 29906 26899 3 696737 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_38 : entry true policyS500k10h10 10 10 26899 23825 3 661039 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_39 : entry true policyS500k10h10 10 10 23825 20632 3 622415 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_40 : entry true policyS500k10h10 10 10 20632 17697 3 579555 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_41 : entry true policyS500k10h10 10 10 17697 15061 3 537123 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_42 : entry true policyS500k10h10 10 10 15061 12846 3 495895 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_43 : entry true policyS500k10h10 10 10 12846 11063 3 458363 0 125000 = true := by
  decide +kernel

private theorem partS500k10h10_45 : entry true policyS500k10h10 10 10 11063 8671 3 425725 0 11188 = true := by
  decide +kernel

private theorem partS500k10h10_46 : entry true policyS500k10h10 10 10 8671 6645 4 377475 0 11188 = true := by
  decide +kernel

private theorem partS500k10h10_47 : entry true policyS500k10h10 10 10 6645 3187 4 331069 0 11188 = true := by
  decide +kernel

private theorem partS500k10h10_48 : entry true policyS500k10h10 10 10 3187 0 2 230816 0 11188 = true := by
  decide +kernel

private theorem partS500k10h10_49 : entry true policyS500k10h10 10 10 11063 7256 4 324033 11188 125000 = true := by
  decide +kernel

private theorem partS500k10h10_50 : entry true policyS500k10h10 10 10 7256 0 2 191976 11188 125000 = true := by
  decide +kernel

private theorem chainS500k10h10_44 : ChainAt true policyS500k10h10 10 10 11063 0 125000 :=
  ChainAt.split (mid:=11188) (ChainAt.cons partS500k10h10_45 (ChainAt.cons partS500k10h10_46 (ChainAt.cons partS500k10h10_47 (ChainAt.endAt partS500k10h10_48)))) (ChainAt.cons partS500k10h10_49 (ChainAt.endAt partS500k10h10_50))

private theorem chainS500k10h10_41 : ChainAt true policyS500k10h10 10 10 17697 0 125000 :=
  ChainAt.cons partS500k10h10_41 (ChainAt.cons partS500k10h10_42 (ChainAt.cons partS500k10h10_43 (chainS500k10h10_44)))

private theorem chainS500k10h10_27 : ChainAt true policyS500k10h10 10 10 62012 0 125000 :=
  ChainAt.cons partS500k10h10_27 (ChainAt.cons partS500k10h10_28 (ChainAt.cons partS500k10h10_29 (ChainAt.cons partS500k10h10_30 (ChainAt.cons partS500k10h10_31 (ChainAt.cons partS500k10h10_32 (ChainAt.cons partS500k10h10_33 (ChainAt.cons partS500k10h10_34 (ChainAt.cons partS500k10h10_35 (ChainAt.cons partS500k10h10_36 (ChainAt.cons partS500k10h10_37 (ChainAt.cons partS500k10h10_38 (ChainAt.cons partS500k10h10_39 (ChainAt.cons partS500k10h10_40 (chainS500k10h10_41))))))))))))))

private theorem partS500k10h10_51 : entry true policyS500k10h10 10 10 147312 124271 2 1446427 125000 250000 = true := by
  decide +kernel

private theorem partS500k10h10_52 : entry true policyS500k10h10 10 10 124271 105282 2 1280105 125000 250000 = true := by
  decide +kernel

private theorem partS500k10h10_53 : entry true policyS500k10h10 10 10 105282 90893 2 1119301 125000 250000 = true := by
  decide +kernel

private theorem partS500k10h10_54 : entry true policyS500k10h10 10 10 90893 73630 3 973881 125000 250000 = true := by
  decide +kernel

private theorem partS500k10h10_55 : entry true policyS500k10h10 10 10 73630 50966 3 745491 125000 250000 = true := by
  decide +kernel

private theorem chainS500k10h10_56 : ChainAt true policyS500k10h10 10 10 50966 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 50966) < 125000)

private theorem chainS500k10h10_15 : ChainAt true policyS500k10h10 10 10 147312 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k10h10_16 (ChainAt.cons partS500k10h10_17 (ChainAt.cons partS500k10h10_18 (ChainAt.cons partS500k10h10_19 (ChainAt.cons partS500k10h10_20 (ChainAt.cons partS500k10h10_21 (ChainAt.cons partS500k10h10_22 (ChainAt.cons partS500k10h10_23 (ChainAt.cons partS500k10h10_24 (ChainAt.cons partS500k10h10_25 (ChainAt.cons partS500k10h10_26 (chainS500k10h10_27)))))))))))) (ChainAt.cons partS500k10h10_51 (ChainAt.cons partS500k10h10_52 (ChainAt.cons partS500k10h10_53 (ChainAt.cons partS500k10h10_54 (ChainAt.cons partS500k10h10_55 (chainS500k10h10_56))))))

private theorem chainS500k10h10_13 : ChainAt true policyS500k10h10 10 10 151493 0 250000 :=
  ChainAt.cons partS500k10h10_13 (ChainAt.cons partS500k10h10_14 (chainS500k10h10_15))

private theorem partS500k10h10_57 : entry true policyS500k10h10 10 10 200226 179033 2 1710661 250000 500000 = true := by
  decide +kernel

private theorem partS500k10h10_58 : entry true policyS500k10h10 10 10 179033 157964 2 1560715 250000 500000 = true := by
  decide +kernel

private theorem partS500k10h10_59 : entry true policyS500k10h10 10 10 157964 128423 2 1386719 250000 500000 = true := by
  decide +kernel

private theorem partS500k10h10_60 : entry true policyS500k10h10 10 10 128423 97397 2 1057059 250000 500000 = true := by
  decide +kernel

private theorem chainS500k10h10_61 : ChainAt true policyS500k10h10 10 10 97397 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 97397) < 250000)

private theorem chainS500k10h10_6 : ChainAt true policyS500k10h10 10 10 200226 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k10h10_7 (ChainAt.cons partS500k10h10_8 (ChainAt.cons partS500k10h10_9 (ChainAt.cons partS500k10h10_10 (ChainAt.cons partS500k10h10_11 (ChainAt.cons partS500k10h10_12 (chainS500k10h10_13))))))) (ChainAt.cons partS500k10h10_57 (ChainAt.cons partS500k10h10_58 (ChainAt.cons partS500k10h10_59 (ChainAt.cons partS500k10h10_60 (chainS500k10h10_61)))))

private theorem partS500k10h10_62 : entry true policyS500k10h10 10 10 252407 197395 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k10h10_63 : entry true policyS500k10h10 10 10 197395 141713 2 1402897 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k10h10_64 : ChainAt true policyS500k10h10 10 10 141713 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 141713) < 500000)

private theorem chainS500k10h10_1 : ChainAt true policyS500k10h10 10 10 252407 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k10h10_2 (ChainAt.cons partS500k10h10_3 (ChainAt.cons partS500k10h10_4 (ChainAt.cons partS500k10h10_5 (chainS500k10h10_6))))) (ChainAt.cons partS500k10h10_62 (ChainAt.cons partS500k10h10_63 (chainS500k10h10_64)))

private theorem coverS500k10h10 : Covers true policyS500k10h10 10 10 :=
  ChainAt.cons partS500k10h10_0 (chainS500k10h10_1)

theorem rangeS500k10h10 : Section true 500 574 10 10 :=
  section_of (N:=500) (M:=574) (k:=10) (H:=10) (p:=9530) (u:=93172) (P:=21668) coverS500k10h10 tollS500k10h10 gainS500k10h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
