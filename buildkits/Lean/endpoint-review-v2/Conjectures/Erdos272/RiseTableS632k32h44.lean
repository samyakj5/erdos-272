module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 32 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k32h44 : Mid.Policy := ⟨632, 689, 8, 5, 16189, 114222, false⟩

private theorem gainS632k32h44 : WorstPoint.Gram.checkGain true 32 82982 632 58 = true := by
  decide +kernel

private theorem tollS632k32h44 : WorstPoint.hitToll policyS632k32h44 45 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k32h44_0 : entry true policyS632k32h44 32 44 254000 75560 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k32h44_1 : entry true policyS632k32h44 32 44 75560 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem coverS632k32h44 : Covers true policyS632k32h44 32 44 :=
  ChainAt.cons partS632k32h44_0 (ChainAt.endAt partS632k32h44_1)

theorem rangeS632k32h44 : Section true 632 689 32 44 :=
  section_of (p:=16189) (u:=114222) (P:=82982) coverS632k32h44 tollS632k32h44 gainS632k32h44
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
