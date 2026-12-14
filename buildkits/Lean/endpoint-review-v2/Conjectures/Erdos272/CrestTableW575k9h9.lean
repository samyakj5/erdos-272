module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k9h9 : Mid.Policy := ⟨575, 631, 8, 5, 7082, 89936, false⟩

private theorem gainW575k9h9 : WorstPoint.Gram.checkGain false 9 15135 575 57 = true := by
  decide +kernel

private theorem tollW575k9h9 : WorstPoint.crestToll policyW575k9h9 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k9h9_0 : entry false policyW575k9h9 9 9 254000 45717 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW575k9h9_1 : entry false policyW575k9h9 9 9 45717 33385 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k9h9_2 : entry false policyW575k9h9 9 9 33385 23941 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k9h9_3 : entry false policyW575k9h9 9 9 23941 16495 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k9h9_4 : entry false policyW575k9h9 9 9 16495 8910 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k9h9_5 : entry false policyW575k9h9 9 9 8910 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW575k9h9 : Covers false policyW575k9h9 9 9 :=
  ChainAt.cons partW575k9h9_0 (ChainAt.cons partW575k9h9_1 (ChainAt.cons partW575k9h9_2 (ChainAt.cons partW575k9h9_3 (ChainAt.cons partW575k9h9_4 (ChainAt.endAt partW575k9h9_5)))))

theorem rangeW575k9h9 : Section false 575 631 9 9 :=
  section_of (p:=7082) (u:=89936) (P:=15135) coverW575k9h9 tollW575k9h9 gainW575k9h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
