module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k27h31 : Mid.Policy := ⟨690, 739, 8, 5, 12650, 101538, false⟩

private theorem gainW690k27h31 : WorstPoint.Gram.checkGain false 27 51131 690 50 = true := by
  decide +kernel

private theorem tollW690k27h31 : WorstPoint.hitToll policyW690k27h31 31 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k27h31_0 : entry false policyW690k27h31 27 31 254000 135321 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k27h31_1 : entry false policyW690k27h31 27 31 135321 94617 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k27h31_2 : entry false policyW690k27h31 27 31 94617 48860 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k27h31_3 : entry false policyW690k27h31 27 31 48860 435 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k27h31_4 : entry false policyW690k27h31 27 31 435 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverW690k27h31 : Covers false policyW690k27h31 27 31 :=
  ChainAt.cons partW690k27h31_0 (ChainAt.cons partW690k27h31_1 (ChainAt.cons partW690k27h31_2 (ChainAt.cons partW690k27h31_3 (ChainAt.endAt partW690k27h31_4))))

theorem rangeW690k27h31 : Section false 690 739 27 31 :=
  section_of (p:=12650) (u:=101538) (P:=51131) coverW690k27h31 tollW690k27h31 gainW690k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
