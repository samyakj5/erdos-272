module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 14 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k14h15 : Mid.Policy := ⟨900, 999, 8, 5, 6655, 92611, false⟩

private theorem gainW900k14h15 : WorstPoint.Gram.checkGain false 14 31618 900 100 = true := by
  decide +kernel

private theorem tollW900k14h15 : WorstPoint.hitToll policyW900k14h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k14h15_0 : entry false policyW900k14h15 14 15 254000 122625 2 999 = true := by
  decide +kernel

private theorem partW900k14h15_1 : entry false policyW900k14h15 14 15 122625 103978 2 999 = true := by
  decide +kernel

private theorem partW900k14h15_2 : entry false policyW900k14h15 14 15 103978 75426 3 999 = true := by
  decide +kernel

private theorem partW900k14h15_3 : entry false policyW900k14h15 14 15 75426 57735 3 999 = true := by
  decide +kernel

private theorem partW900k14h15_4 : entry false policyW900k14h15 14 15 57735 46638 3 999 = true := by
  decide +kernel

private theorem partW900k14h15_5 : entry false policyW900k14h15 14 15 46638 39767 3 999 = true := by
  decide +kernel

private theorem partW900k14h15_6 : entry false policyW900k14h15 14 15 39767 35634 3 999 = true := by
  decide +kernel

private theorem partW900k14h15_7 : entry false policyW900k14h15 14 15 35634 33034 3 999 = true := by
  decide +kernel

private theorem partW900k14h15_8 : entry false policyW900k14h15 14 15 33034 30989 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_9 : entry false policyW900k14h15 14 15 30989 29164 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_10 : entry false policyW900k14h15 14 15 29164 27465 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_11 : entry false policyW900k14h15 14 15 27465 25931 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_12 : entry false policyW900k14h15 14 15 25931 23939 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_13 : entry false policyW900k14h15 14 15 23939 22084 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_14 : entry false policyW900k14h15 14 15 22084 19882 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_15 : entry false policyW900k14h15 14 15 19882 16208 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_16 : entry false policyW900k14h15 14 15 16208 10372 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_17 : entry false policyW900k14h15 14 15 10372 1163 4 999 = true := by
  decide +kernel

private theorem partW900k14h15_18 : entry false policyW900k14h15 14 15 1163 0 1 1 = true := by
  decide +kernel

private theorem coverW900k14h15 : Covers false policyW900k14h15 14 15 :=
  ChainAt.cons partW900k14h15_0 (ChainAt.cons partW900k14h15_1 (ChainAt.cons partW900k14h15_2 (ChainAt.cons partW900k14h15_3 (ChainAt.cons partW900k14h15_4 (ChainAt.cons partW900k14h15_5 (ChainAt.cons partW900k14h15_6 (ChainAt.cons partW900k14h15_7 (ChainAt.cons partW900k14h15_8 (ChainAt.cons partW900k14h15_9 (ChainAt.cons partW900k14h15_10 (ChainAt.cons partW900k14h15_11 (ChainAt.cons partW900k14h15_12 (ChainAt.cons partW900k14h15_13 (ChainAt.cons partW900k14h15_14 (ChainAt.cons partW900k14h15_15 (ChainAt.cons partW900k14h15_16 (ChainAt.cons partW900k14h15_17 (ChainAt.endAt partW900k14h15_18))))))))))))))))))

theorem rangeW900k14h15 : Section false 900 999 14 15 :=
  section_of (p:=6655) (u:=92611) (P:=31618) coverW900k14h15 tollW900k14h15 gainW900k14h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
