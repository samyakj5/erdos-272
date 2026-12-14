module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k27h31 : Mid.Policy := ⟨450, 499, 36, 27, 19231, 117193, false⟩

private theorem gainS450k27h31 : WorstPoint.Gram.checkGain true 27 67463 450 50 = true := by
  decide +kernel

private theorem tollS450k27h31 : WorstPoint.crestToll policyS450k27h31 32 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k27h31_0 : entry true policyS450k27h31 27 31 254000 149159 4 1000 0 1000000 = true := by
  decide +kernel

private theorem partS450k27h31_1 : entry true policyS450k27h31 27 31 149159 61887 5 278615828460 0 1000000 = true := by
  decide +kernel

private theorem partS450k27h31_2 : entry true policyS450k27h31 27 31 61887 0 3 1000084 0 1000000 = true := by
  decide +kernel

private theorem coverS450k27h31 : Covers true policyS450k27h31 27 31 :=
  ChainAt.cons partS450k27h31_0 (ChainAt.cons partS450k27h31_1 (ChainAt.endAt partS450k27h31_2))

theorem rangeS450k27h31 : Section true 450 499 27 31 :=
  section_of (N:=450) (M:=499) (k:=27) (H:=31) (p:=19231) (u:=117193) (P:=67463) coverS450k27h31 tollS450k27h31 gainS450k27h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
