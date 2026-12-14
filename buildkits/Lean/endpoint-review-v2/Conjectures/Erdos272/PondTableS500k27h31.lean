module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k27h31 : Mid.Policy := ⟨500, 574, 37, 27, 17680, 113466, false⟩

private theorem gainS500k27h31 : WorstPoint.Gram.checkGain true 27 68262 500 75 = true := by
  decide +kernel

private theorem tollS500k27h31 : WorstPoint.crestToll policyS500k27h31 32 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k27h31_0 : entry true policyS500k27h31 27 31 254000 159755 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS500k27h31_1 : entry true policyS500k27h31 27 31 159755 82354 5 269117872892 0 1000000 = true := by
  decide +kernel

private theorem partS500k27h31_2 : entry true policyS500k27h31 27 31 82354 838 5 1152896 0 1000000 = true := by
  decide +kernel

private theorem partS500k27h31_3 : entry true policyS500k27h31 27 31 838 0 2 120794 0 1000000 = true := by
  decide +kernel

private theorem coverS500k27h31 : Covers true policyS500k27h31 27 31 :=
  ChainAt.cons partS500k27h31_0 (ChainAt.cons partS500k27h31_1 (ChainAt.cons partS500k27h31_2 (ChainAt.endAt partS500k27h31_3)))

theorem rangeS500k27h31 : Section true 500 574 27 31 :=
  section_of (N:=500) (M:=574) (k:=27) (H:=31) (p:=17680) (u:=113466) (P:=68262) coverS500k27h31 tollS500k27h31 gainS500k27h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
