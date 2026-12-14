module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k17h17 : Mid.Policy := ⟨538, 574, 37, 17, 11617, 101894, false⟩

private theorem gainS538k17h17 : WorstPoint.Gram.checkGain true 17 41694 538 37 = true := by
  decide +kernel

private theorem tollS538k17h17 : WorstPoint.crestToll policyS538k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k17h17_1 : entry true policyS538k17h17 17 17 254000 227737 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS538k17h17_2 : entry true policyS538k17h17 17 17 227737 216912 4 1913873 0 500000 = true := by
  decide +kernel

private theorem partS538k17h17_3 : entry true policyS538k17h17 17 17 216912 211715 4 1867955 0 500000 = true := by
  decide +kernel

private theorem partS538k17h17_4 : entry true policyS538k17h17 17 17 211715 209051 4 1845501 0 500000 = true := by
  decide +kernel

private theorem partS538k17h17_6 : entry true policyS538k17h17 17 17 209051 194350 4 1833885 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_7 : entry true policyS538k17h17 17 17 194350 185963 4 1768407 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_8 : entry true policyS538k17h17 17 17 185963 181056 4 1729939 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_9 : entry true policyS538k17h17 17 17 181056 174392 4 1707029 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_10 : entry true policyS538k17h17 17 17 174392 170388 4 1675413 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_11 : entry true policyS538k17h17 17 17 170388 167407 4 1656125 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_12 : entry true policyS538k17h17 17 17 167407 165246 4 1641619 0 250000 = true := by
  decide +kernel

private theorem partS538k17h17_14 : entry true policyS538k17h17 17 17 165246 153385 4 1631021 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_15 : entry true policyS538k17h17 17 17 153385 144862 4 1571577 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_16 : entry true policyS538k17h17 17 17 144862 138628 5 1527431 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_17 : entry true policyS538k17h17 17 17 138628 133598 5 1494313 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_18 : entry true policyS538k17h17 17 17 133598 130535 5 1467045 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_19 : entry true policyS538k17h17 17 17 130535 128419 5 1450187 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_20 : entry true policyS538k17h17 17 17 128419 126530 5 1438425 0 125000 = true := by
  decide +kernel

private theorem partS538k17h17_22 : entry true policyS538k17h17 17 17 126530 115310 5 1427845 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_23 : entry true policyS538k17h17 17 17 115310 102641 5 1363295 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_24 : entry true policyS538k17h17 17 17 102641 93085 5 1286507 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_25 : entry true policyS538k17h17 17 17 93085 85356 5 618133843526 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_26 : entry true policyS538k17h17 17 17 85356 75152 5 648543822172 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_27 : entry true policyS538k17h17 17 17 75152 62078 5 689405790960 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_28 : entry true policyS538k17h17 17 17 62078 46159 5 743029744648 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_29 : entry true policyS538k17h17 17 17 46159 23950 5 864386 0 62500 = true := by
  decide +kernel

private theorem partS538k17h17_30 : entry true policyS538k17h17 17 17 23950 0 3 624032 0 62500 = true := by
  decide +kernel

private theorem chainS538k17h17_27 : ChainAt true policyS538k17h17 17 17 75152 0 62500 :=
  ChainAt.cons partS538k17h17_27 (ChainAt.cons partS538k17h17_28 (ChainAt.cons partS538k17h17_29 (ChainAt.endAt partS538k17h17_30)))

private theorem partS538k17h17_31 : entry true policyS538k17h17 17 17 126530 108521 5 1371011 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_32 : entry true policyS538k17h17 17 17 108521 94474 5 1248913 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_33 : entry true policyS538k17h17 17 17 94474 84459 5 1143515 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_34 : entry true policyS538k17h17 17 17 84459 77520 5 419721480832 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_35 : entry true policyS538k17h17 17 17 77520 69300 5 446579446030 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_36 : entry true policyS538k17h17 17 17 69300 58072 5 920206 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_37 : entry true policyS538k17h17 17 17 58072 42328 5 796918 62500 125000 = true := by
  decide +kernel

private theorem partS538k17h17_38 : entry true policyS538k17h17 17 17 42328 14866 5 569174 62500 125000 = true := by
  decide +kernel

private theorem chainS538k17h17_39 : ChainAt true policyS538k17h17 17 17 14866 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 14866) < 62500)

private theorem chainS538k17h17_36 : ChainAt true policyS538k17h17 17 17 69300 62500 125000 :=
  ChainAt.cons partS538k17h17_36 (ChainAt.cons partS538k17h17_37 (ChainAt.cons partS538k17h17_38 (chainS538k17h17_39)))

private theorem chainS538k17h17_21 : ChainAt true policyS538k17h17 17 17 126530 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS538k17h17_22 (ChainAt.cons partS538k17h17_23 (ChainAt.cons partS538k17h17_24 (ChainAt.cons partS538k17h17_25 (ChainAt.cons partS538k17h17_26 (chainS538k17h17_27)))))) (ChainAt.cons partS538k17h17_31 (ChainAt.cons partS538k17h17_32 (ChainAt.cons partS538k17h17_33 (ChainAt.cons partS538k17h17_34 (ChainAt.cons partS538k17h17_35 (chainS538k17h17_36))))))

private theorem partS538k17h17_40 : entry true policyS538k17h17 17 17 165246 148631 4 1561309 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_41 : entry true policyS538k17h17 17 17 148631 131362 5 1455251 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_42 : entry true policyS538k17h17 17 17 131362 116827 5 1334025 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_43 : entry true policyS538k17h17 17 17 116827 104872 5 1220265 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_44 : entry true policyS538k17h17 17 17 104872 94849 5 1115497 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_45 : entry true policyS538k17h17 17 17 94849 85542 5 1016635 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_46 : entry true policyS538k17h17 17 17 85542 76914 5 911639 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_47 : entry true policyS538k17h17 17 17 76914 66773 5 796410 125000 250000 = true := by
  decide +kernel

private theorem partS538k17h17_48 : entry true policyS538k17h17 17 17 66773 48484 5 260574877332 125000 250000 = true := by
  decide +kernel

private theorem chainS538k17h17_49 : ChainAt true policyS538k17h17 17 17 48484 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48484) < 125000)

private theorem chainS538k17h17_13 : ChainAt true policyS538k17h17 17 17 165246 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS538k17h17_14 (ChainAt.cons partS538k17h17_15 (ChainAt.cons partS538k17h17_16 (ChainAt.cons partS538k17h17_17 (ChainAt.cons partS538k17h17_18 (ChainAt.cons partS538k17h17_19 (ChainAt.cons partS538k17h17_20 (chainS538k17h17_21)))))))) (ChainAt.cons partS538k17h17_40 (ChainAt.cons partS538k17h17_41 (ChainAt.cons partS538k17h17_42 (ChainAt.cons partS538k17h17_43 (ChainAt.cons partS538k17h17_44 (ChainAt.cons partS538k17h17_45 (ChainAt.cons partS538k17h17_46 (ChainAt.cons partS538k17h17_47 (ChainAt.cons partS538k17h17_48 (chainS538k17h17_49))))))))))

private theorem partS538k17h17_50 : entry true policyS538k17h17 17 17 209051 182299 5 1767863 250000 500000 = true := by
  decide +kernel

private theorem partS538k17h17_51 : entry true policyS538k17h17 17 17 182299 164020 4 1585179 250000 500000 = true := by
  decide +kernel

private theorem partS538k17h17_52 : entry true policyS538k17h17 17 17 164020 138651 5 1440053 250000 500000 = true := by
  decide +kernel

private theorem partS538k17h17_53 : entry true policyS538k17h17 17 17 138651 111826 5 1189411 250000 500000 = true := by
  decide +kernel

private theorem partS538k17h17_54 : entry true policyS538k17h17 17 17 111826 78925 6 703033 250000 500000 = true := by
  decide +kernel

private theorem chainS538k17h17_55 : ChainAt true policyS538k17h17 17 17 78925 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 78925) < 250000)

private theorem chainS538k17h17_5 : ChainAt true policyS538k17h17 17 17 209051 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS538k17h17_6 (ChainAt.cons partS538k17h17_7 (ChainAt.cons partS538k17h17_8 (ChainAt.cons partS538k17h17_9 (ChainAt.cons partS538k17h17_10 (ChainAt.cons partS538k17h17_11 (ChainAt.cons partS538k17h17_12 (chainS538k17h17_13)))))))) (ChainAt.cons partS538k17h17_50 (ChainAt.cons partS538k17h17_51 (ChainAt.cons partS538k17h17_52 (ChainAt.cons partS538k17h17_53 (ChainAt.cons partS538k17h17_54 (chainS538k17h17_55))))))

private theorem partS538k17h17_56 : entry true policyS538k17h17 17 17 254000 208007 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS538k17h17_57 : entry true policyS538k17h17 17 17 208007 155155 5 1577813 500000 1000000 = true := by
  decide +kernel

private theorem chainS538k17h17_58 : ChainAt true policyS538k17h17 17 17 155155 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 155155) < 500000)

private theorem chainS538k17h17_0 : ChainAt true policyS538k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS538k17h17_1 (ChainAt.cons partS538k17h17_2 (ChainAt.cons partS538k17h17_3 (ChainAt.cons partS538k17h17_4 (chainS538k17h17_5))))) (ChainAt.cons partS538k17h17_56 (ChainAt.cons partS538k17h17_57 (chainS538k17h17_58)))

private theorem coverS538k17h17 : Covers true policyS538k17h17 17 17 :=
  chainS538k17h17_0

theorem rangeS538k17h17 : Section true 538 574 17 17 :=
  section_of (N:=538) (M:=574) (k:=17) (H:=17) (p:=11617) (u:=101894) (P:=41694) coverS538k17h17 tollS538k17h17 gainS538k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
