module

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 425 to 449, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS425k11h11 : Mid.Policy := ⟨425, 449, 39, 11, 11005, 96604, false⟩

private theorem gainS425k11h11 : WorstPoint.Gram.checkGain true 11 24246 425 25 = true := by
  decide +kernel

private theorem tollS425k11h11 : WorstPoint.crestToll policyS425k11h11 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS425k11h11_1 : entry true policyS425k11h11 11 11 254000 230164 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS425k11h11_2 : entry true policyS425k11h11 11 11 230164 222150 2 1924019 0 500000 = true := by
  decide +kernel

private theorem partS425k11h11_3 : entry true policyS425k11h11 11 11 222150 219793 2 1890313 0 500000 = true := by
  decide +kernel

private theorem partS425k11h11_4 : entry true policyS425k11h11 11 11 219793 218294 2 1880285 0 500000 = true := by
  decide +kernel

private theorem partS425k11h11_6 : entry true policyS425k11h11 11 11 218294 205126 2 1873879 0 250000 = true := by
  decide +kernel

private theorem partS425k11h11_7 : entry true policyS425k11h11 11 11 205126 199708 2 1816635 0 250000 = true := by
  decide +kernel

private theorem partS425k11h11_8 : entry true policyS425k11h11 11 11 199708 196632 2 1792551 0 250000 = true := by
  decide +kernel

private theorem partS425k11h11_10 : entry true policyS425k11h11 11 11 196632 186499 2 1778731 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_11 : entry true policyS425k11h11 11 11 186499 176893 2 4447736869 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_12 : entry true policyS425k11h11 11 11 176893 165014 2 4449691795 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_13 : entry true policyS425k11h11 11 11 165014 152152 2 4449634327 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_14 : entry true policyS425k11h11 11 11 152152 137340 2 4449569717 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_15 : entry true policyS425k11h11 11 11 137340 126933 2 4249491627 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_16 : entry true policyS425k11h11 11 11 126933 119872 2 4249434357 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_17 : entry true policyS425k11h11 11 11 119872 107327 3 4249394151 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_18 : entry true policyS425k11h11 11 11 107327 92734 3 4249319681 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_19 : entry true policyS425k11h11 11 11 92734 80611 3 4251227343 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_20 : entry true policyS425k11h11 11 11 80611 71534 3 4451145135 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_21 : entry true policyS425k11h11 11 11 71534 65448 3 4471079305 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_22 : entry true policyS425k11h11 11 11 65448 61731 3 4471032785 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_23 : entry true policyS425k11h11 11 11 61731 59043 3 4471003301 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_24 : entry true policyS425k11h11 11 11 59043 57523 3 4470981423 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_25 : entry true policyS425k11h11 11 11 57523 56354 3 4270968631 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_26 : entry true policyS425k11h11 11 11 56354 54961 3 4270958831 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_27 : entry true policyS425k11h11 11 11 54961 53578 3 4270947023 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_28 : entry true policyS425k11h11 11 11 53578 52578 3 4270935149 0 125000 = true := by
  decide +kernel

private theorem partS425k11h11_30 : entry true policyS425k11h11 11 11 52578 43229 4 3870926067 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_31 : entry true policyS425k11h11 11 11 43229 35671 4 4072840737 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_32 : entry true policyS425k11h11 11 11 35671 28659 4 4072764545 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_33 : entry true policyS425k11h11 11 11 28659 22710 4 4092686253 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_34 : entry true policyS425k11h11 11 11 22710 15739 4 3892611687 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_35 : entry true policyS425k11h11 11 11 15739 7684 4 3892510715 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_36 : entry true policyS425k11h11 11 11 7684 0 2 355634 0 55678 = true := by
  decide +kernel

private theorem partS425k11h11_37 : entry true policyS425k11h11 11 11 52578 41649 4 4472759755 55678 125000 = true := by
  decide +kernel

private theorem partS425k11h11_38 : entry true policyS425k11h11 11 11 41649 27931 4 4472603903 55678 125000 = true := by
  decide +kernel

private theorem partS425k11h11_39 : entry true policyS425k11h11 11 11 27931 6886 4 4294238433 55678 125000 = true := by
  decide +kernel

private theorem chainS425k11h11_40 : ChainAt true policyS425k11h11 11 11 6886 55678 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 6886) < 55678)

private theorem chainS425k11h11_29 : ChainAt true policyS425k11h11 11 11 52578 0 125000 :=
  ChainAt.split (mid:=55678) (ChainAt.cons partS425k11h11_30 (ChainAt.cons partS425k11h11_31 (ChainAt.cons partS425k11h11_32 (ChainAt.cons partS425k11h11_33 (ChainAt.cons partS425k11h11_34 (ChainAt.cons partS425k11h11_35 (ChainAt.endAt partS425k11h11_36))))))) (ChainAt.cons partS425k11h11_37 (ChainAt.cons partS425k11h11_38 (ChainAt.cons partS425k11h11_39 (chainS425k11h11_40))))

private theorem chainS425k11h11_27 : ChainAt true policyS425k11h11 11 11 54961 0 125000 :=
  ChainAt.cons partS425k11h11_27 (ChainAt.cons partS425k11h11_28 (chainS425k11h11_29))

private theorem chainS425k11h11_13 : ChainAt true policyS425k11h11 11 11 165014 0 125000 :=
  ChainAt.cons partS425k11h11_13 (ChainAt.cons partS425k11h11_14 (ChainAt.cons partS425k11h11_15 (ChainAt.cons partS425k11h11_16 (ChainAt.cons partS425k11h11_17 (ChainAt.cons partS425k11h11_18 (ChainAt.cons partS425k11h11_19 (ChainAt.cons partS425k11h11_20 (ChainAt.cons partS425k11h11_21 (ChainAt.cons partS425k11h11_22 (ChainAt.cons partS425k11h11_23 (ChainAt.cons partS425k11h11_24 (ChainAt.cons partS425k11h11_25 (ChainAt.cons partS425k11h11_26 (chainS425k11h11_27))))))))))))))

private theorem partS425k11h11_41 : entry true policyS425k11h11 11 11 196632 186591 2 1741141 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_42 : entry true policyS425k11h11 11 11 186591 177963 2 4449690519 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_43 : entry true policyS425k11h11 11 11 177963 165985 2 4449641445 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_44 : entry true policyS425k11h11 11 11 165985 152224 2 4449570275 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_45 : entry true policyS425k11h11 11 11 152224 134691 2 4449483413 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_46 : entry true policyS425k11h11 11 11 134691 115110 3 4449362879 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_47 : entry true policyS425k11h11 11 11 115110 99691 3 4451210377 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_48 : entry true policyS425k11h11 11 11 99691 85483 3 4451070351 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_49 : entry true policyS425k11h11 11 11 85483 71724 3 4450915369 125000 250000 = true := by
  decide +kernel

private theorem partS425k11h11_50 : entry true policyS425k11h11 11 11 71724 55202 4 4472717823 125000 250000 = true := by
  decide +kernel

private theorem chainS425k11h11_51 : ChainAt true policyS425k11h11 11 11 55202 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55202) < 125000)

private theorem chainS425k11h11_44 : ChainAt true policyS425k11h11 11 11 165985 125000 250000 :=
  ChainAt.cons partS425k11h11_44 (ChainAt.cons partS425k11h11_45 (ChainAt.cons partS425k11h11_46 (ChainAt.cons partS425k11h11_47 (ChainAt.cons partS425k11h11_48 (ChainAt.cons partS425k11h11_49 (ChainAt.cons partS425k11h11_50 (chainS425k11h11_51)))))))

private theorem chainS425k11h11_9 : ChainAt true policyS425k11h11 11 11 196632 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS425k11h11_10 (ChainAt.cons partS425k11h11_11 (ChainAt.cons partS425k11h11_12 (chainS425k11h11_13)))) (ChainAt.cons partS425k11h11_41 (ChainAt.cons partS425k11h11_42 (ChainAt.cons partS425k11h11_43 (chainS425k11h11_44))))

private theorem partS425k11h11_52 : entry true policyS425k11h11 11 11 218294 200116 2 1825117 250000 500000 = true := by
  decide +kernel

private theorem partS425k11h11_53 : entry true policyS425k11h11 11 11 200116 193637 2 1709931 250000 500000 = true := by
  decide +kernel

private theorem partS425k11h11_54 : entry true policyS425k11h11 11 11 193637 190869 2 1666119 250000 500000 = true := by
  decide +kernel

private theorem partS425k11h11_55 : entry true policyS425k11h11 11 11 190869 189573 2 1646889 250000 500000 = true := by
  decide +kernel

private theorem partS425k11h11_56 : entry true policyS425k11h11 11 11 189573 188555 2 1637773 250000 500000 = true := by
  decide +kernel

private theorem partS425k11h11_58 : entry true policyS425k11h11 11 11 188555 178809 2 4449635007 250000 375000 = true := by
  decide +kernel

private theorem partS425k11h11_59 : entry true policyS425k11h11 11 11 178809 163051 2 4449563463 250000 375000 = true := by
  decide +kernel

private theorem partS425k11h11_60 : entry true policyS425k11h11 11 11 163051 148317 3 1431725 250000 375000 = true := by
  decide +kernel

private theorem partS425k11h11_61 : entry true policyS425k11h11 11 11 148317 133172 3 1294351 250000 375000 = true := by
  decide +kernel

private theorem partS425k11h11_62 : entry true policyS425k11h11 11 11 133172 112066 3 1122053 250000 375000 = true := by
  decide +kernel

private theorem partS425k11h11_63 : entry true policyS425k11h11 11 11 112066 84209 3 712501 250000 375000 = true := by
  decide +kernel

private theorem chainS425k11h11_64 : ChainAt true policyS425k11h11 11 11 84209 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 84209) < 250000)

private theorem chainS425k11h11_59 : ChainAt true policyS425k11h11 11 11 178809 250000 375000 :=
  ChainAt.cons partS425k11h11_59 (ChainAt.cons partS425k11h11_60 (ChainAt.cons partS425k11h11_61 (ChainAt.cons partS425k11h11_62 (ChainAt.cons partS425k11h11_63 (chainS425k11h11_64)))))

private theorem partS425k11h11_65 : entry true policyS425k11h11 11 11 188555 166528 3 1516173 375000 500000 = true := by
  decide +kernel

private theorem partS425k11h11_66 : entry true policyS425k11h11 11 11 166528 134810 3 1231393 375000 500000 = true := by
  decide +kernel

private theorem chainS425k11h11_67 : ChainAt true policyS425k11h11 11 11 134810 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 134810) < 375000)

private theorem chainS425k11h11_66 : ChainAt true policyS425k11h11 11 11 166528 375000 500000 :=
  ChainAt.cons partS425k11h11_66 (chainS425k11h11_67)

private theorem chainS425k11h11_57 : ChainAt true policyS425k11h11 11 11 188555 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS425k11h11_58 (chainS425k11h11_59)) (ChainAt.cons partS425k11h11_65 (chainS425k11h11_66))

private theorem chainS425k11h11_5 : ChainAt true policyS425k11h11 11 11 218294 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS425k11h11_6 (ChainAt.cons partS425k11h11_7 (ChainAt.cons partS425k11h11_8 (chainS425k11h11_9)))) (ChainAt.cons partS425k11h11_52 (ChainAt.cons partS425k11h11_53 (ChainAt.cons partS425k11h11_54 (ChainAt.cons partS425k11h11_55 (ChainAt.cons partS425k11h11_56 (chainS425k11h11_57))))))

private theorem partS425k11h11_68 : entry true policyS425k11h11 11 11 254000 209690 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS425k11h11_69 : entry true policyS425k11h11 11 11 209690 171769 3 1600855 500000 1000000 = true := by
  decide +kernel

private theorem chainS425k11h11_70 : ChainAt true policyS425k11h11 11 11 171769 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 171769) < 500000)

private theorem chainS425k11h11_0 : ChainAt true policyS425k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS425k11h11_1 (ChainAt.cons partS425k11h11_2 (ChainAt.cons partS425k11h11_3 (ChainAt.cons partS425k11h11_4 (chainS425k11h11_5))))) (ChainAt.cons partS425k11h11_68 (ChainAt.cons partS425k11h11_69 (chainS425k11h11_70)))

private theorem coverS425k11h11 : Covers true policyS425k11h11 11 11 :=
  chainS425k11h11_0

theorem rangeS425k11h11 : Section true 425 449 11 11 :=
  section_of (N:=425) (M:=449) (k:=11) (H:=11) (p:=11005) (u:=96604) (P:=24246) coverS425k11h11 tollS425k11h11 gainS425k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
