module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k8h9 : Mid.Policy := ⟨632, 689, 8, 5, 6800, 90081, false⟩

private theorem gainS632k8h9 : WorstPoint.Gram.checkGain true 8 16448 632 58 = true := by
  decide +kernel

private theorem tollS632k8h9 : WorstPoint.hitToll policyS632k8h9 10 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k8h9_0 : entry true policyS632k8h9 8 9 254000 33337 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS632k8h9_1 : entry true policyS632k8h9 8 9 33337 22491 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k8h9_2 : entry true policyS632k8h9 8 9 22491 14266 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k8h9_3 : entry true policyS632k8h9 8 9 14266 3193 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k8h9_4 : entry true policyS632k8h9 8 9 3193 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS632k8h9 : Covers true policyS632k8h9 8 9 :=
  ChainAt.cons partS632k8h9_0 (ChainAt.cons partS632k8h9_1 (ChainAt.cons partS632k8h9_2 (ChainAt.cons partS632k8h9_3 (ChainAt.endAt partS632k8h9_4))))

theorem rangeS632k8h9 : Section true 632 689 8 9 :=
  section_of (p:=6800) (u:=90081) (P:=16448) coverS632k8h9 tollS632k8h9 gainS632k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
