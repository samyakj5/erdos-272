module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 32 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k32h36 : Mid.Policy := ⟨450, 499, 36, 32, 20479, 123417, false⟩

private theorem gainS450k32h36 : WorstPoint.Gram.checkGain true 32 79886 450 50 = true := by
  decide +kernel

private theorem tollS450k32h36 : WorstPoint.crestToll policyS450k32h36 37 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k32h36_0 : entry true policyS450k32h36 32 36 254000 101970 4 1000 0 1000000 = true := by
  decide +kernel

private theorem partS450k32h36_1 : entry true policyS450k32h36 32 36 101970 0 3 1282310 0 1000000 = true := by
  decide +kernel

private theorem coverS450k32h36 : Covers true policyS450k32h36 32 36 :=
  ChainAt.cons partS450k32h36_0 (ChainAt.endAt partS450k32h36_1)

theorem rangeS450k32h36 : Section true 450 499 32 36 :=
  section_of (N:=450) (M:=499) (k:=32) (H:=36) (p:=20479) (u:=123417) (P:=79886) coverS450k32h36 tollS450k32h36 gainS450k32h36
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
