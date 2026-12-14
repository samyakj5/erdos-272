module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 32 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k32h36 : Mid.Policy := ⟨450, 499, 36, 32, 20149, 100175, false⟩

private theorem gainW450k32h36 : WorstPoint.Gram.checkGain false 32 33494 450 50 = true := by
  decide +kernel

private theorem tollW450k32h36 : WorstPoint.crestToll policyW450k32h36 36 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k32h36_0 : entry false policyW450k32h36 32 36 254000 131427 4 1000 0 1000000 = true := by
  decide +kernel

private theorem partW450k32h36_1 : entry false policyW450k32h36 32 36 131427 40088 5 1455116 0 1000000 = true := by
  decide +kernel

private theorem partW450k32h36_2 : entry false policyW450k32h36 32 36 40088 0 2 805880 0 1000000 = true := by
  decide +kernel

private theorem coverW450k32h36 : Covers false policyW450k32h36 32 36 :=
  ChainAt.cons partW450k32h36_0 (ChainAt.cons partW450k32h36_1 (ChainAt.endAt partW450k32h36_2))

theorem rangeW450k32h36 : Section false 450 499 32 36 :=
  section_of (N:=450) (M:=499) (k:=32) (H:=36) (p:=20149) (u:=100175) (P:=33494) coverW450k32h36 tollW450k32h36 gainW450k32h36
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
