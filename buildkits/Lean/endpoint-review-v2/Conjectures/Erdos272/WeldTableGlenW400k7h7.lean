module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 7 to 7. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenW400k7h7 : Mid.Policy := ⟨400, 449, 14, 7, 8158, 87561, false⟩

private theorem gainGlenW400k7h7 : WorstPoint.Gram.checkGain false 7 8004 400 50 = true := by
  decide +kernel

private theorem tollGlenW400k7h7 : WorstPoint.crestToll policyGlenW400k7h7 7 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenW400k7h7_0 : entry false policyGlenW400k7h7 7 7 254000 37439 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenW400k7h7_1 : entry false policyGlenW400k7h7 7 7 37439 27298 2 778969 0 1000000 = true := by
  decide +kernel

private theorem partGlenW400k7h7_2 : entry false policyGlenW400k7h7 7 7 27298 13895 2 665887 0 1000000 = true := by
  decide +kernel

private theorem partGlenW400k7h7_3 : entry false policyGlenW400k7h7 7 7 13895 0 2 476511 0 1000000 = true := by
  decide +kernel

private theorem coverGlenW400k7h7 : Covers false policyGlenW400k7h7 7 7 :=
  ChainAt.cons partGlenW400k7h7_0 (ChainAt.cons partGlenW400k7h7_1 (ChainAt.cons partGlenW400k7h7_2 (ChainAt.endAt partGlenW400k7h7_3)))

theorem rangeGlenW400k7h7 : Section false 400 449 7 7 :=
  section_of (N:=400) (M:=449) (k:=7) (H:=7) (p:=8158) (u:=87561) (P:=8004) coverGlenW400k7h7 tollGlenW400k7h7 gainGlenW400k7h7
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
