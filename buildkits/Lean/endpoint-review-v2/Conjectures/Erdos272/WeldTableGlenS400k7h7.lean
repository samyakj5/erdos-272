module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 7 to 7. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenS400k7h7 : Mid.Policy := ⟨400, 449, 14, 7, 9023, 89528, false⟩

private theorem gainGlenS400k7h7 : WorstPoint.Gram.checkGain true 7 11537 400 50 = true := by
  decide +kernel

private theorem tollGlenS400k7h7 : WorstPoint.crestToll policyGlenS400k7h7 8 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenS400k7h7_0 : entry true policyGlenS400k7h7 7 7 254000 35472 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k7h7_1 : entry true policyGlenS400k7h7 7 7 35472 15866 2 758363 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k7h7_2 : entry true policyGlenS400k7h7 7 7 15866 0 2 508843 0 1000000 = true := by
  decide +kernel

private theorem coverGlenS400k7h7 : Covers true policyGlenS400k7h7 7 7 :=
  ChainAt.cons partGlenS400k7h7_0 (ChainAt.cons partGlenS400k7h7_1 (ChainAt.endAt partGlenS400k7h7_2))

theorem rangeGlenS400k7h7 : Section true 400 449 7 7 :=
  section_of (N:=400) (M:=449) (k:=7) (H:=7) (p:=9023) (u:=89528) (P:=11537) coverGlenS400k7h7 tollGlenS400k7h7 gainGlenS400k7h7
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
