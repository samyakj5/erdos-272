module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 8 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k8h8 : Mid.Policy := ⟨575, 631, 8, 5, 6220, 88769, false⟩

private theorem gainW575k8h8 : WorstPoint.Gram.checkGain false 8 12191 575 57 = true := by
  decide +kernel

private theorem tollW575k8h8 : WorstPoint.crestToll policyW575k8h8 8 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k8h8_0 : entry false policyW575k8h8 8 8 254000 17318 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW575k8h8_1 : entry false policyW575k8h8 8 8 17318 6682 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k8h8_2 : entry false policyW575k8h8 8 8 6682 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW575k8h8 : Covers false policyW575k8h8 8 8 :=
  ChainAt.cons partW575k8h8_0 (ChainAt.cons partW575k8h8_1 (ChainAt.endAt partW575k8h8_2))

theorem rangeW575k8h8 : Section false 575 631 8 8 :=
  section_of (p:=6220) (u:=88769) (P:=12191) coverW575k8h8 tollW575k8h8 gainW575k8h8
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
