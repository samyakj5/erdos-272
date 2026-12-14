module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k12h12 : Mid.Policy := ⟨690, 739, 8, 5, 7117, 92589, false⟩

private theorem gainW690k12h12 : WorstPoint.Gram.checkGain false 12 24679 690 50 = true := by
  decide +kernel

private theorem tollW690k12h12 : WorstPoint.hitToll policyW690k12h12 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k12h12_0 : entry false policyW690k12h12 12 12 254000 110310 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_1 : entry false policyW690k12h12 12 12 110310 73622 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_2 : entry false policyW690k12h12 12 12 73622 54821 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_3 : entry false policyW690k12h12 12 12 54821 45799 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_4 : entry false policyW690k12h12 12 12 45799 38581 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_5 : entry false policyW690k12h12 12 12 38581 32539 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_6 : entry false policyW690k12h12 12 12 32539 27520 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_7 : entry false policyW690k12h12 12 12 27520 23269 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_8 : entry false policyW690k12h12 12 12 23269 19705 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_9 : entry false policyW690k12h12 12 12 19705 14778 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_10 : entry false policyW690k12h12 12 12 14778 8542 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k12h12_11 : entry false policyW690k12h12 12 12 8542 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverW690k12h12 : Covers false policyW690k12h12 12 12 :=
  ChainAt.cons partW690k12h12_0 (ChainAt.cons partW690k12h12_1 (ChainAt.cons partW690k12h12_2 (ChainAt.cons partW690k12h12_3 (ChainAt.cons partW690k12h12_4 (ChainAt.cons partW690k12h12_5 (ChainAt.cons partW690k12h12_6 (ChainAt.cons partW690k12h12_7 (ChainAt.cons partW690k12h12_8 (ChainAt.cons partW690k12h12_9 (ChainAt.cons partW690k12h12_10 (ChainAt.endAt partW690k12h12_11)))))))))))

theorem rangeW690k12h12 : Section false 690 739 12 12 :=
  section_of (p:=7117) (u:=92589) (P:=24679) coverW690k12h12 tollW690k12h12 gainW690k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
