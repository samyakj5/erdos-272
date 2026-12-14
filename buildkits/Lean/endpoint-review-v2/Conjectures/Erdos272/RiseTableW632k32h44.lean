module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 32 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k32h44 : Mid.Policy := ⟨632, 689, 8, 5, 15974, 102046, false⟩

private theorem gainW632k32h44 : WorstPoint.Gram.checkGain false 32 49424 632 58 = true := by
  decide +kernel

private theorem tollW632k32h44 : WorstPoint.hitToll policyW632k32h44 44 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k32h44_0 : entry false policyW632k32h44 32 44 254000 93971 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k32h44_1 : entry false policyW632k32h44 32 44 93971 22976 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k32h44_2 : entry false policyW632k32h44 32 44 22976 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW632k32h44 : Covers false policyW632k32h44 32 44 :=
  ChainAt.cons partW632k32h44_0 (ChainAt.cons partW632k32h44_1 (ChainAt.endAt partW632k32h44_2))

theorem rangeW632k32h44 : Section false 632 689 32 44 :=
  section_of (p:=15974) (u:=102046) (P:=49424) coverW632k32h44 tollW632k32h44 gainW632k32h44
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
