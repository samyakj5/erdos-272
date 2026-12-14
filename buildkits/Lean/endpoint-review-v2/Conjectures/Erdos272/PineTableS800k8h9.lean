module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k8h9 : Mid.Policy := ⟨800, 849, 3, 2, 5317, 89557, false⟩

private theorem gainS800k8h9 : WorstPoint.Gram.checkGain true 8 17281 800 50 = true := by
  decide +kernel

private theorem tollS800k8h9 : WorstPoint.hitToll policyS800k8h9 10 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k8h9_0 : entry true policyS800k8h9 8 9 254000 6693 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS800k8h9_1 : entry true policyS800k8h9 8 9 6693 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS800k8h9 : Covers true policyS800k8h9 8 9 :=
  ChainAt.cons partS800k8h9_0 (ChainAt.endAt partS800k8h9_1)

theorem rangeS800k8h9 : Section true 800 849 8 9 :=
  section_of (p:=5317) (u:=89557) (P:=17281) coverS800k8h9 tollS800k8h9 gainS800k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
