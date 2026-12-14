module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 875 to 899, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW875k17h17 : Mid.Policy := ⟨875, 899, 7, 5, 7114, 95425, false⟩

private theorem gainW875k17h17 : WorstPoint.Gram.checkGain false 17 39094 875 25 = true := by
  decide +kernel

private theorem tollW875k17h17 : WorstPoint.hitToll policyW875k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW875k17h17_0 : entry false policyW875k17h17 17 17 254000 112944 3 999 = true := by
  decide +kernel

private theorem partW875k17h17_1 : entry false policyW875k17h17 17 17 112944 75433 4 999 = true := by
  decide +kernel

private theorem partW875k17h17_2 : entry false policyW875k17h17 17 17 75433 53110 4 999 = true := by
  decide +kernel

private theorem partW875k17h17_3 : entry false policyW875k17h17 17 17 53110 39869 4 999 = true := by
  decide +kernel

private theorem partW875k17h17_4 : entry false policyW875k17h17 17 17 39869 31694 4 999 = true := by
  decide +kernel

private theorem partW875k17h17_5 : entry false policyW875k17h17 17 17 31694 26233 4 999 = true := by
  decide +kernel

private theorem partW875k17h17_6 : entry false policyW875k17h17 17 17 26233 22524 4 999 = true := by
  decide +kernel

private theorem partW875k17h17_7 : entry false policyW875k17h17 17 17 22524 18687 5 999 = true := by
  decide +kernel

private theorem partW875k17h17_8 : entry false policyW875k17h17 17 17 18687 12872 4 0 = true := by
  decide +kernel

private theorem partW875k17h17_9 : entry false policyW875k17h17 17 17 12872 0 3 0 = true := by
  decide +kernel

private theorem coverW875k17h17 : Covers false policyW875k17h17 17 17 :=
  ChainAt.cons partW875k17h17_0 (ChainAt.cons partW875k17h17_1 (ChainAt.cons partW875k17h17_2 (ChainAt.cons partW875k17h17_3 (ChainAt.cons partW875k17h17_4 (ChainAt.cons partW875k17h17_5 (ChainAt.cons partW875k17h17_6 (ChainAt.cons partW875k17h17_7 (ChainAt.cons partW875k17h17_8 (ChainAt.endAt partW875k17h17_9)))))))))

theorem rangeW875k17h17 : Section false 875 899 17 17 :=
  section_of (p:=7114) (u:=95425) (P:=39094) coverW875k17h17 tollW875k17h17 gainW875k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
