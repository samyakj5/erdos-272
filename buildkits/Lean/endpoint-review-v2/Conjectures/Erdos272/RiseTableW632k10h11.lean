module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k10h11 : Mid.Policy := ⟨632, 689, 8, 5, 7492, 90936, false⟩

private theorem gainW632k10h11 : WorstPoint.Gram.checkGain false 10 18806 632 58 = true := by
  decide +kernel

private theorem tollW632k10h11 : WorstPoint.hitToll policyW632k10h11 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k10h11_0 : entry false policyW632k10h11 10 11 254000 94191 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_1 : entry false policyW632k10h11 10 11 94191 69631 2 1230825 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_2 : entry false policyW632k10h11 10 11 69631 52486 2 1058709 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_3 : entry false policyW632k10h11 10 11 52486 40092 2 919595 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_4 : entry false policyW632k10h11 10 11 40092 31357 2 804121 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_5 : entry false policyW632k10h11 10 11 31357 24893 3 711519 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_6 : entry false policyW632k10h11 10 11 24893 16333 3 634303 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_7 : entry false policyW632k10h11 10 11 16333 4506 3 514405 0 1000000 = true := by
  decide +kernel

private theorem partW632k10h11_8 : entry false policyW632k10h11 10 11 4506 0 3 271709 0 1000000 = true := by
  decide +kernel

private theorem coverW632k10h11 : Covers false policyW632k10h11 10 11 :=
  ChainAt.cons partW632k10h11_0 (ChainAt.cons partW632k10h11_1 (ChainAt.cons partW632k10h11_2 (ChainAt.cons partW632k10h11_3 (ChainAt.cons partW632k10h11_4 (ChainAt.cons partW632k10h11_5 (ChainAt.cons partW632k10h11_6 (ChainAt.cons partW632k10h11_7 (ChainAt.endAt partW632k10h11_8))))))))

theorem rangeW632k10h11 : Section false 632 689 10 11 :=
  section_of (p:=7492) (u:=90936) (P:=18806) coverW632k10h11 tollW632k10h11 gainW632k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
