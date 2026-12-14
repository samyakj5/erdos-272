module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 6 to 6. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenS400k6h6 : Mid.Policy := ⟨400, 449, 12, 6, 8158, 87746, false⟩

private theorem gainGlenS400k6h6 : WorstPoint.Gram.checkGain true 6 8337 400 50 = true := by
  decide +kernel

private theorem tollGlenS400k6h6 : WorstPoint.crestToll policyGlenS400k6h6 7 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenS400k6h6_0 : entry true policyGlenS400k6h6 6 6 254000 4754 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k6h6_1 : entry true policyGlenS400k6h6 6 6 4754 0 2 280799 0 1000000 = true := by
  decide +kernel

private theorem coverGlenS400k6h6 : Covers true policyGlenS400k6h6 6 6 :=
  ChainAt.cons partGlenS400k6h6_0 (ChainAt.endAt partGlenS400k6h6_1)

theorem rangeGlenS400k6h6 : Section true 400 449 6 6 :=
  section_of (N:=400) (M:=449) (k:=6) (H:=6) (p:=8158) (u:=87746) (P:=8337) coverGlenS400k6h6 tollGlenS400k6h6 gainGlenS400k6h6
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
