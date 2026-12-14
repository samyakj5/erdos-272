module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k21h21 : Mid.Policy := ⟨690, 739, 8, 5, 10613, 102620, false⟩

private theorem gainS690k21h21 : WorstPoint.Gram.checkGain true 21 54331 690 50 = true := by
  decide +kernel

private theorem tollS690k21h21 : WorstPoint.hitToll policyS690k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k21h21_0 : entry true policyS690k21h21 21 21 254000 161001 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_1 : entry true policyS690k21h21 21 21 161001 148036 5 1608199 0 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_2 : entry true policyS690k21h21 21 21 148036 143119 5 1542219 0 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_3 : entry true policyS690k21h21 21 21 143119 141125 5 1516445 0 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_4 : entry true policyS690k21h21 21 21 141125 140431 5 1505867 0 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_5 : entry true policyS690k21h21 21 21 140431 140206 5 1502167 0 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_7 : entry true policyS690k21h21 21 21 140206 131672 5 1500965 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_8 : entry true policyS690k21h21 21 21 131672 128964 5 1454666 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_9 : entry true policyS690k21h21 21 21 128964 126048 5 1439664 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_10 : entry true policyS690k21h21 21 21 126048 122951 5 1423330 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_11 : entry true policyS690k21h21 21 21 122951 115220 5 1405776 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_12 : entry true policyS690k21h21 21 21 115220 104230 5 1360964 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_13 : entry true policyS690k21h21 21 21 104230 90905 5 1294588 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_14 : entry true policyS690k21h21 21 21 90905 75685 5 1209220 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_15 : entry true policyS690k21h21 21 21 75685 58225 5 1103638 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_16 : entry true policyS690k21h21 21 21 58225 34442 5 968396 0 168648 = true := by
  decide +kernel

private theorem partS690k21h21_17 : entry true policyS690k21h21 21 21 34442 0 4 745544 0 168648 = true := by
  decide +kernel

private theorem chainS690k21h21_13 : ChainAt true policyS690k21h21 21 21 104230 0 168648 :=
  ChainAt.cons partS690k21h21_13 (ChainAt.cons partS690k21h21_14 (ChainAt.cons partS690k21h21_15 (ChainAt.cons partS690k21h21_16 (ChainAt.endAt partS690k21h21_17))))

private theorem partS690k21h21_18 : entry true policyS690k21h21 21 21 140206 133169 5 1500965 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_19 : entry true policyS690k21h21 21 21 133169 129312 5 1462895 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_20 : entry true policyS690k21h21 21 21 129312 127329 5 1441601 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_21 : entry true policyS690k21h21 21 21 127329 125799 5 1430528 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_22 : entry true policyS690k21h21 21 21 125799 123883 5 1421928 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_23 : entry true policyS690k21h21 21 21 123883 121450 5 1411082 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_24 : entry true policyS690k21h21 21 21 121450 118442 5 1397188 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_25 : entry true policyS690k21h21 21 21 118442 114295 5 1379818 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_26 : entry true policyS690k21h21 21 21 114295 108928 5 1355502 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_27 : entry true policyS690k21h21 21 21 108928 97845 5 1323370 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_28 : entry true policyS690k21h21 21 21 97845 83727 5 1254408 168648 1000000 = true := by
  decide +kernel

private theorem partS690k21h21_29 : entry true policyS690k21h21 21 21 83727 63922 5 1160626 168648 1000000 = true := by
  decide +kernel

private theorem chainS690k21h21_30 : ChainAt true policyS690k21h21 21 21 63922 168648 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 63922) < 168648)

private theorem chainS690k21h21_24 : ChainAt true policyS690k21h21 21 21 121450 168648 1000000 :=
  ChainAt.cons partS690k21h21_24 (ChainAt.cons partS690k21h21_25 (ChainAt.cons partS690k21h21_26 (ChainAt.cons partS690k21h21_27 (ChainAt.cons partS690k21h21_28 (ChainAt.cons partS690k21h21_29 (chainS690k21h21_30))))))

private theorem chainS690k21h21_6 : ChainAt true policyS690k21h21 21 21 140206 0 1000000 :=
  ChainAt.split (mid:=168648) (ChainAt.cons partS690k21h21_7 (ChainAt.cons partS690k21h21_8 (ChainAt.cons partS690k21h21_9 (ChainAt.cons partS690k21h21_10 (ChainAt.cons partS690k21h21_11 (ChainAt.cons partS690k21h21_12 (chainS690k21h21_13))))))) (ChainAt.cons partS690k21h21_18 (ChainAt.cons partS690k21h21_19 (ChainAt.cons partS690k21h21_20 (ChainAt.cons partS690k21h21_21 (ChainAt.cons partS690k21h21_22 (ChainAt.cons partS690k21h21_23 (chainS690k21h21_24)))))))

private theorem coverS690k21h21 : Covers true policyS690k21h21 21 21 :=
  ChainAt.cons partS690k21h21_0 (ChainAt.cons partS690k21h21_1 (ChainAt.cons partS690k21h21_2 (ChainAt.cons partS690k21h21_3 (ChainAt.cons partS690k21h21_4 (ChainAt.cons partS690k21h21_5 (chainS690k21h21_6))))))

theorem rangeS690k21h21 : Section true 690 739 21 21 :=
  section_of (p:=10613) (u:=102620) (P:=54331) coverS690k21h21 tollS690k21h21 gainS690k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
