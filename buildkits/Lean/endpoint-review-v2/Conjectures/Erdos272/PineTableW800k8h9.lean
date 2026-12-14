module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k8h9 : Mid.Policy := ⟨800, 849, 3, 2, 5131, 88547, false⟩

private theorem gainW800k8h9 : WorstPoint.Gram.checkGain false 8 13851 800 50 = true := by
  decide +kernel

private theorem tollW800k8h9 : WorstPoint.hitToll policyW800k8h9 9 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k8h9_0 : entry false policyW800k8h9 8 9 254000 7703 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW800k8h9_1 : entry false policyW800k8h9 8 9 7703 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW800k8h9 : Covers false policyW800k8h9 8 9 :=
  ChainAt.cons partW800k8h9_0 (ChainAt.endAt partW800k8h9_1)

theorem rangeW800k8h9 : Section false 800 849 8 9 :=
  section_of (p:=5131) (u:=88547) (P:=13851) coverW800k8h9 tollW800k8h9 gainW800k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
