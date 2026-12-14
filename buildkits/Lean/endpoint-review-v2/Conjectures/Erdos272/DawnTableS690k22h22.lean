module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k22h22 : Mid.Policy := ⟨690, 739, 8, 5, 10952, 103546, false⟩

private theorem gainS690k22h22 : WorstPoint.Gram.checkGain true 22 57066 690 50 = true := by
  decide +kernel

private theorem tollS690k22h22 : WorstPoint.hitToll policyS690k22h22 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k22h22_0 : entry true policyS690k22h22 22 22 254000 166073 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_1 : entry true policyS690k22h22 22 22 166073 156278 6 1633285 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_2 : entry true policyS690k22h22 22 22 156278 152161 6 1584482 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_3 : entry true policyS690k22h22 22 22 152161 147801 5 1563514 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_4 : entry true policyS690k22h22 22 22 147801 143119 5 1540996 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_5 : entry true policyS690k22h22 22 22 143119 138159 5 1516444 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_6 : entry true policyS690k22h22 22 22 138159 132711 5 1489990 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_7 : entry true policyS690k22h22 22 22 132711 126906 5 1460382 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_8 : entry true policyS690k22h22 22 22 126906 120694 5 1428156 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_9 : entry true policyS690k22h22 22 22 120694 107656 5 1392842 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_10 : entry true policyS690k22h22 22 22 107656 86529 5 1315640 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_11 : entry true policyS690k22h22 22 22 86529 61850 5 1179834 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_12 : entry true policyS690k22h22 22 22 61850 31034 5 997988 0 1000000 = true := by
  decide +kernel

private theorem partS690k22h22_13 : entry true policyS690k22h22 22 22 31034 0 3 707860 0 1000000 = true := by
  decide +kernel

private theorem coverS690k22h22 : Covers true policyS690k22h22 22 22 :=
  ChainAt.cons partS690k22h22_0 (ChainAt.cons partS690k22h22_1 (ChainAt.cons partS690k22h22_2 (ChainAt.cons partS690k22h22_3 (ChainAt.cons partS690k22h22_4 (ChainAt.cons partS690k22h22_5 (ChainAt.cons partS690k22h22_6 (ChainAt.cons partS690k22h22_7 (ChainAt.cons partS690k22h22_8 (ChainAt.cons partS690k22h22_9 (ChainAt.cons partS690k22h22_10 (ChainAt.cons partS690k22h22_11 (ChainAt.cons partS690k22h22_12 (ChainAt.endAt partS690k22h22_13)))))))))))))

theorem rangeS690k22h22 : Section true 690 739 22 22 :=
  section_of (p:=10952) (u:=103546) (P:=57066) coverS690k22h22 tollS690k22h22 gainS690k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
