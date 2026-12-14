module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 32 to 50. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k32h50 : Mid.Policy := ⟨800, 849, 3, 2, 13284, 101554, false⟩

private theorem gainW800k32h50 : WorstPoint.Gram.checkGain false 32 58024 800 50 = true := by
  decide +kernel

private theorem tollW800k32h50 : WorstPoint.hitToll policyW800k32h50 50 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k32h50_0 : entry false policyW800k32h50 32 50 254000 96460 7 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k32h50_1 : entry false policyW800k32h50 32 50 96460 25771 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k32h50_2 : entry false policyW800k32h50 32 50 25771 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW800k32h50 : Covers false policyW800k32h50 32 50 :=
  ChainAt.cons partW800k32h50_0 (ChainAt.cons partW800k32h50_1 (ChainAt.endAt partW800k32h50_2))

theorem rangeW800k32h50 : Section false 800 849 32 50 :=
  section_of (p:=13284) (u:=101554) (P:=58024) coverW800k32h50 tollW800k32h50 gainW800k32h50
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
