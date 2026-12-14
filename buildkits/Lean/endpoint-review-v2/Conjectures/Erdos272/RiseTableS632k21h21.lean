module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k21h21 : Mid.Policy := ⟨632, 689, 8, 5, 11642, 103648, false⟩

private theorem gainS632k21h21 : WorstPoint.Gram.checkGain true 21 53839 632 58 = true := by
  decide +kernel

private theorem tollS632k21h21 : WorstPoint.hitToll policyS632k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k21h21_0 : entry true policyS632k21h21 21 21 254000 177999 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_1 : entry true policyS632k21h21 21 21 177999 172546 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_2 : entry true policyS632k21h21 21 21 172546 167809 5 1664749 0 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_3 : entry true policyS632k21h21 21 21 167809 165829 5 1641781 0 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_4 : entry true policyS632k21h21 21 21 165829 164958 5 1632087 0 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_5 : entry true policyS632k21h21 21 21 164958 164548 5 1627803 0 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_7 : entry true policyS632k21h21 21 21 164548 154516 5 1625783 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_8 : entry true policyS632k21h21 21 21 154516 151448 5 1575543 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_9 : entry true policyS632k21h21 21 21 151448 148227 5 1559854 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_10 : entry true policyS632k21h21 21 21 148227 144785 5 1543212 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_11 : entry true policyS632k21h21 21 21 144785 140976 5 1525226 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_12 : entry true policyS632k21h21 21 21 140976 136693 5 1505072 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_13 : entry true policyS632k21h21 21 21 136693 131851 5 1482082 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_14 : entry true policyS632k21h21 21 21 131851 126386 5 1455652 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_15 : entry true policyS632k21h21 21 21 126386 120215 5 1425234 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_16 : entry true policyS632k21h21 21 21 120215 107848 5 1390082 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_17 : entry true policyS632k21h21 21 21 107848 91044 5 1316810 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_18 : entry true policyS632k21h21 21 21 91044 71876 5 1210140 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_19 : entry true policyS632k21h21 21 21 71876 47015 5 1075588 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_20 : entry true policyS632k21h21 21 21 47015 12408 5 870518 0 207679 = true := by
  decide +kernel

private theorem partS632k21h21_21 : entry true policyS632k21h21 21 21 12408 0 2 448766 0 207679 = true := by
  decide +kernel

private theorem chainS632k21h21_13 : ChainAt true policyS632k21h21 21 21 136693 0 207679 :=
  ChainAt.cons partS632k21h21_13 (ChainAt.cons partS632k21h21_14 (ChainAt.cons partS632k21h21_15 (ChainAt.cons partS632k21h21_16 (ChainAt.cons partS632k21h21_17 (ChainAt.cons partS632k21h21_18 (ChainAt.cons partS632k21h21_19 (ChainAt.cons partS632k21h21_20 (ChainAt.endAt partS632k21h21_21))))))))

private theorem partS632k21h21_22 : entry true policyS632k21h21 21 21 164548 158053 5 1488073 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_23 : entry true policyS632k21h21 21 21 158053 153490 5 1438333 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_24 : entry true policyS632k21h21 21 21 153490 150277 5 1401887 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_25 : entry true policyS632k21h21 21 21 150277 147023 5 1375388 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_26 : entry true policyS632k21h21 21 21 147023 142638 5 1347784 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_27 : entry true policyS632k21h21 21 21 142638 136576 5 1309232 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_28 : entry true policyS632k21h21 21 21 136576 128200 5 1253008 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_29 : entry true policyS632k21h21 21 21 128200 116411 5 1168420 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_30 : entry true policyS632k21h21 21 21 116411 98988 5 1029842 207679 1000000 = true := by
  decide +kernel

private theorem partS632k21h21_31 : entry true policyS632k21h21 21 21 98988 67700 5 726614 207679 1000000 = true := by
  decide +kernel

private theorem chainS632k21h21_32 : ChainAt true policyS632k21h21 21 21 67700 207679 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 67700) < 207679)

private theorem chainS632k21h21_28 : ChainAt true policyS632k21h21 21 21 136576 207679 1000000 :=
  ChainAt.cons partS632k21h21_28 (ChainAt.cons partS632k21h21_29 (ChainAt.cons partS632k21h21_30 (ChainAt.cons partS632k21h21_31 (chainS632k21h21_32))))

private theorem chainS632k21h21_6 : ChainAt true policyS632k21h21 21 21 164548 0 1000000 :=
  ChainAt.split (mid:=207679) (ChainAt.cons partS632k21h21_7 (ChainAt.cons partS632k21h21_8 (ChainAt.cons partS632k21h21_9 (ChainAt.cons partS632k21h21_10 (ChainAt.cons partS632k21h21_11 (ChainAt.cons partS632k21h21_12 (chainS632k21h21_13))))))) (ChainAt.cons partS632k21h21_22 (ChainAt.cons partS632k21h21_23 (ChainAt.cons partS632k21h21_24 (ChainAt.cons partS632k21h21_25 (ChainAt.cons partS632k21h21_26 (ChainAt.cons partS632k21h21_27 (chainS632k21h21_28)))))))

private theorem coverS632k21h21 : Covers true policyS632k21h21 21 21 :=
  ChainAt.cons partS632k21h21_0 (ChainAt.cons partS632k21h21_1 (ChainAt.cons partS632k21h21_2 (ChainAt.cons partS632k21h21_3 (ChainAt.cons partS632k21h21_4 (ChainAt.cons partS632k21h21_5 (chainS632k21h21_6))))))

theorem rangeS632k21h21 : Section true 632 689 21 21 :=
  section_of (p:=11642) (u:=103648) (P:=53839) coverS632k21h21 tollS632k21h21 gainS632k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
