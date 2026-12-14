module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k10h11 : Mid.Policy := ⟨800, 849, 3, 2, 5865, 90302, false⟩

private theorem gainW800k10h11 : WorstPoint.Gram.checkGain false 10 19811 800 50 = true := by
  decide +kernel

private theorem tollW800k10h11 : WorstPoint.hitToll policyW800k10h11 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k10h11_0 : entry false policyW800k10h11 10 11 254000 54698 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW800k10h11_1 : entry false policyW800k10h11 10 11 54698 31597 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k10h11_2 : entry false policyW800k10h11 10 11 31597 18248 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k10h11_3 : entry false policyW800k10h11 10 11 18248 7847 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k10h11_4 : entry false policyW800k10h11 10 11 7847 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW800k10h11 : Covers false policyW800k10h11 10 11 :=
  ChainAt.cons partW800k10h11_0 (ChainAt.cons partW800k10h11_1 (ChainAt.cons partW800k10h11_2 (ChainAt.cons partW800k10h11_3 (ChainAt.endAt partW800k10h11_4))))

theorem rangeW800k10h11 : Section false 800 849 10 11 :=
  section_of (p:=5865) (u:=90302) (P:=19811) coverW800k10h11 tollW800k10h11 gainW800k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
