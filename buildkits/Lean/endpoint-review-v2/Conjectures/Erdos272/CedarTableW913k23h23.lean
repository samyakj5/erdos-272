module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 913 to 924, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW913k23h23 : Mid.Policy := ⟨913, 924, 8, 5, 8144, 98509, false⟩

private theorem gainW913k23h23 : WorstPoint.Gram.checkGain false 23 51434 913 12 = true := by
  decide +kernel

private theorem tollW913k23h23 : WorstPoint.hitToll policyW913k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW913k23h23_0 : entry false policyW913k23h23 23 23 254000 145489 5 999 = true := by
  decide +kernel

private theorem partW913k23h23_1 : entry false policyW913k23h23 23 23 145489 125965 5 999 = true := by
  decide +kernel

private theorem partW913k23h23_2 : entry false policyW913k23h23 23 23 125965 122969 5 999 = true := by
  decide +kernel

private theorem partW913k23h23_3 : entry false policyW913k23h23 23 23 122969 113853 5 999 = true := by
  decide +kernel

private theorem partW913k23h23_4 : entry false policyW913k23h23 23 23 113853 107396 5 999 = true := by
  decide +kernel

private theorem partW913k23h23_5 : entry false policyW913k23h23 23 23 107396 90614 6 999 = true := by
  decide +kernel

private theorem partW913k23h23_6 : entry false policyW913k23h23 23 23 90614 78794 6 0 = true := by
  decide +kernel

private theorem partW913k23h23_7 : entry false policyW913k23h23 23 23 78794 63852 5 0 = true := by
  decide +kernel

private theorem partW913k23h23_8 : entry false policyW913k23h23 23 23 63852 44146 5 0 = true := by
  decide +kernel

private theorem partW913k23h23_9 : entry false policyW913k23h23 23 23 44146 16945 5 0 = true := by
  decide +kernel

private theorem partW913k23h23_10 : entry false policyW913k23h23 23 23 16945 0 2 0 = true := by
  decide +kernel

private theorem coverW913k23h23 : Covers false policyW913k23h23 23 23 :=
  ChainAt.cons partW913k23h23_0 (ChainAt.cons partW913k23h23_1 (ChainAt.cons partW913k23h23_2 (ChainAt.cons partW913k23h23_3 (ChainAt.cons partW913k23h23_4 (ChainAt.cons partW913k23h23_5 (ChainAt.cons partW913k23h23_6 (ChainAt.cons partW913k23h23_7 (ChainAt.cons partW913k23h23_8 (ChainAt.cons partW913k23h23_9 (ChainAt.endAt partW913k23h23_10))))))))))

theorem rangeW913k23h23 : Section false 913 924 23 23 :=
  section_of (p:=8144) (u:=98509) (P:=51434) coverW913k23h23 tollW913k23h23 gainW913k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
