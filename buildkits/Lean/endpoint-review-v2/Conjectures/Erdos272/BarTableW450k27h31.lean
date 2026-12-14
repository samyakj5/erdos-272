module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k27h31 : Mid.Policy := ⟨450, 499, 36, 27, 19045, 102947, false⟩

private theorem gainW450k27h31 : WorstPoint.Gram.checkGain false 27 39028 450 50 = true := by
  decide +kernel

private theorem tollW450k27h31 : WorstPoint.crestToll policyW450k27h31 31 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k27h31_0 : entry false policyW450k27h31 27 31 254000 174072 4 1000 0 1000000 = true := by
  decide +kernel

private theorem partW450k27h31_1 : entry false policyW450k27h31 27 31 174072 106516 5 199579873456 0 1000000 = true := by
  decide +kernel

private theorem partW450k27h31_2 : entry false policyW450k27h31 27 31 106516 34355 5 1310472 0 1000000 = true := by
  decide +kernel

private theorem partW450k27h31_3 : entry false policyW450k27h31 27 31 34355 0 2 746406 0 1000000 = true := by
  decide +kernel

private theorem coverW450k27h31 : Covers false policyW450k27h31 27 31 :=
  ChainAt.cons partW450k27h31_0 (ChainAt.cons partW450k27h31_1 (ChainAt.cons partW450k27h31_2 (ChainAt.endAt partW450k27h31_3)))

theorem rangeW450k27h31 : Section false 450 499 27 31 :=
  section_of (N:=450) (M:=499) (k:=27) (H:=31) (p:=19045) (u:=102947) (P:=39028) coverW450k27h31 tollW450k27h31 gainW450k27h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
