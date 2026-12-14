module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 8 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenS400k8h8 : Mid.Policy := ⟨400, 449, 16, 8, 10259, 91260, false⟩

private theorem gainGlenS400k8h8 : WorstPoint.Gram.checkGain true 8 14648 400 50 = true := by
  decide +kernel

private theorem tollGlenS400k8h8 : WorstPoint.crestToll policyGlenS400k8h8 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenS400k8h8_0 : entry true policyGlenS400k8h8 8 8 254000 71240 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_1 : entry true policyGlenS400k8h8 8 8 71240 57854 2 1072635 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_2 : entry true policyGlenS400k8h8 8 8 57854 45635 2 967117 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_3 : entry true policyGlenS400k8h8 8 8 45635 35119 2 859497 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_4 : entry true policyGlenS400k8h8 8 8 35119 26442 2 754605 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_5 : entry true policyGlenS400k8h8 8 8 26442 16854 3 655441 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_6 : entry true policyGlenS400k8h8 8 8 16854 2633 3 524293 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k8h8_7 : entry true policyGlenS400k8h8 8 8 2633 0 3 210253 0 1000000 = true := by
  decide +kernel

private theorem coverGlenS400k8h8 : Covers true policyGlenS400k8h8 8 8 :=
  ChainAt.cons partGlenS400k8h8_0 (ChainAt.cons partGlenS400k8h8_1 (ChainAt.cons partGlenS400k8h8_2 (ChainAt.cons partGlenS400k8h8_3 (ChainAt.cons partGlenS400k8h8_4 (ChainAt.cons partGlenS400k8h8_5 (ChainAt.cons partGlenS400k8h8_6 (ChainAt.endAt partGlenS400k8h8_7)))))))

theorem rangeGlenS400k8h8 : Section true 400 449 8 8 :=
  section_of (N:=400) (M:=449) (k:=8) (H:=8) (p:=10259) (u:=91260) (P:=14648) coverGlenS400k8h8 tollGlenS400k8h8 gainGlenS400k8h8
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
