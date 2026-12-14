module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 715 to 739, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS715k19h19 : Mid.Policy := ⟨715, 739, 8, 5, 9560, 100754, false⟩

private theorem gainS715k19h19 : WorstPoint.Gram.checkGain true 19 48815 715 25 = true := by
  decide +kernel

private theorem tollS715k19h19 : WorstPoint.hitToll policyS715k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS715k19h19_0 : entry true policyS715k19h19 19 19 254000 142711 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_1 : entry true policyS715k19h19 19 19 142711 122767 5 1514287 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_2 : entry true policyS715k19h19 19 19 122767 108705 5 1404727 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_3 : entry true policyS715k19h19 19 19 108705 98503 5 1322019 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_4 : entry true policyS715k19h19 19 19 98503 92105 5 1258609 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_5 : entry true policyS715k19h19 19 19 92105 88369 5 1217155 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_6 : entry true policyS715k19h19 19 19 88369 85942 5 1192279 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_7 : entry true policyS715k19h19 19 19 85942 84557 5 1175837 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_8 : entry true policyS715k19h19 19 19 84557 83666 5 1166349 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_9 : entry true policyS715k19h19 19 19 83666 83177 5 1160205 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_10 : entry true policyS715k19h19 19 19 83177 82927 5 1156819 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_11 : entry true policyS715k19h19 19 19 82927 82543 5 1155083 0 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_13 : entry true policyS715k19h19 19 19 82543 77786 5 1152413 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_14 : entry true policyS715k19h19 19 19 77786 75098 5 1118806 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_15 : entry true policyS715k19h19 19 19 75098 71484 5 1099362 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_16 : entry true policyS715k19h19 19 19 71484 66230 5 1072660 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_17 : entry true policyS715k19h19 19 19 66230 59005 4 1032608 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_18 : entry true policyS715k19h19 19 19 59005 48383 4 974838 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_19 : entry true policyS715k19h19 19 19 48383 32511 4 883046 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_20 : entry true policyS715k19h19 19 19 32511 5116 4 724434 0 90785 = true := by
  decide +kernel

private theorem partS715k19h19_21 : entry true policyS715k19h19 19 19 5116 0 2 289306 0 90785 = true := by
  decide +kernel

private theorem chainS715k19h19_13 : ChainAt true policyS715k19h19 19 19 82543 0 90785 :=
  ChainAt.cons partS715k19h19_13 (ChainAt.cons partS715k19h19_14 (ChainAt.cons partS715k19h19_15 (ChainAt.cons partS715k19h19_16 (ChainAt.cons partS715k19h19_17 (ChainAt.cons partS715k19h19_18 (ChainAt.cons partS715k19h19_19 (ChainAt.cons partS715k19h19_20 (ChainAt.endAt partS715k19h19_21))))))))

private theorem partS715k19h19_22 : entry true policyS715k19h19 19 19 82543 81176 5 1152413 90785 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_23 : entry true policyS715k19h19 19 19 81176 80428 5 1142859 90785 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_24 : entry true policyS715k19h19 19 19 80428 79984 5 1137595 90785 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_25 : entry true policyS715k19h19 19 19 79984 79642 5 1134459 90785 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_27 : entry true policyS715k19h19 19 19 79642 77367 5 1132039 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_28 : entry true policyS715k19h19 19 19 77367 76179 5 1115799 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_29 : entry true policyS715k19h19 19 19 76179 74735 5 1107222 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_30 : entry true policyS715k19h19 19 19 74735 72754 5 1096710 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_31 : entry true policyS715k19h19 19 19 72754 69609 5 1082118 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_32 : entry true policyS715k19h19 19 19 69609 65357 5 1058542 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_33 : entry true policyS715k19h19 19 19 65357 59213 5 1025802 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_34 : entry true policyS715k19h19 19 19 59213 49944 5 976550 90785 132648 = true := by
  decide +kernel

private theorem partS715k19h19_35 : entry true policyS715k19h19 19 19 49944 33036 5 897128 90785 132648 = true := by
  decide +kernel

private theorem chainS715k19h19_36 : ChainAt true policyS715k19h19 19 19 33036 90785 132648 :=
  ChainAt.close (by decide +kernel : min 132648 (Maple.exteriorCost 33036) < 90785)

private theorem partS715k19h19_37 : entry true policyS715k19h19 19 19 79642 77751 5 1132039 132648 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_38 : entry true policyS715k19h19 19 19 77751 76422 5 1118557 132648 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_39 : entry true policyS715k19h19 19 19 76422 75294 5 1108983 132648 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_40 : entry true policyS715k19h19 19 19 75294 73840 5 1100792 132648 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_41 : entry true policyS715k19h19 19 19 73840 70996 5 1090142 132648 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_42 : entry true policyS715k19h19 19 19 70996 66203 5 1069004 132648 1000000 = true := by
  decide +kernel

private theorem partS715k19h19_43 : entry true policyS715k19h19 19 19 66203 57545 5 1032398 132648 1000000 = true := by
  decide +kernel

private theorem chainS715k19h19_44 : ChainAt true policyS715k19h19 19 19 57545 132648 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 57545) < 132648)

private theorem chainS715k19h19_26 : ChainAt true policyS715k19h19 19 19 79642 90785 1000000 :=
  ChainAt.split (mid:=132648) (ChainAt.cons partS715k19h19_27 (ChainAt.cons partS715k19h19_28 (ChainAt.cons partS715k19h19_29 (ChainAt.cons partS715k19h19_30 (ChainAt.cons partS715k19h19_31 (ChainAt.cons partS715k19h19_32 (ChainAt.cons partS715k19h19_33 (ChainAt.cons partS715k19h19_34 (ChainAt.cons partS715k19h19_35 (chainS715k19h19_36)))))))))) (ChainAt.cons partS715k19h19_37 (ChainAt.cons partS715k19h19_38 (ChainAt.cons partS715k19h19_39 (ChainAt.cons partS715k19h19_40 (ChainAt.cons partS715k19h19_41 (ChainAt.cons partS715k19h19_42 (ChainAt.cons partS715k19h19_43 (chainS715k19h19_44))))))))

private theorem chainS715k19h19_22 : ChainAt true policyS715k19h19 19 19 82543 90785 1000000 :=
  ChainAt.cons partS715k19h19_22 (ChainAt.cons partS715k19h19_23 (ChainAt.cons partS715k19h19_24 (ChainAt.cons partS715k19h19_25 (chainS715k19h19_26))))

private theorem chainS715k19h19_12 : ChainAt true policyS715k19h19 19 19 82543 0 1000000 :=
  ChainAt.split (mid:=90785) (chainS715k19h19_13) (chainS715k19h19_22)

private theorem coverS715k19h19 : Covers true policyS715k19h19 19 19 :=
  ChainAt.cons partS715k19h19_0 (ChainAt.cons partS715k19h19_1 (ChainAt.cons partS715k19h19_2 (ChainAt.cons partS715k19h19_3 (ChainAt.cons partS715k19h19_4 (ChainAt.cons partS715k19h19_5 (ChainAt.cons partS715k19h19_6 (ChainAt.cons partS715k19h19_7 (ChainAt.cons partS715k19h19_8 (ChainAt.cons partS715k19h19_9 (ChainAt.cons partS715k19h19_10 (ChainAt.cons partS715k19h19_11 (chainS715k19h19_12))))))))))))

theorem rangeS715k19h19 : Section true 715 739 19 19 :=
  section_of (p:=9560) (u:=100754) (P:=48815) coverS715k19h19 tollS715k19h19 gainS715k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
