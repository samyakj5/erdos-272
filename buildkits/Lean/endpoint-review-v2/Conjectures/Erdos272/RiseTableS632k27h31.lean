module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k27h31 : Mid.Policy := ⟨632, 689, 8, 5, 13988, 109488, false⟩

private theorem gainS632k27h31 : WorstPoint.Gram.checkGain true 27 69933 632 58 = true := by
  decide +kernel

private theorem tollS632k27h31 : WorstPoint.hitToll policyS632k27h31 32 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k27h31_0 : entry true policyS632k27h31 27 31 254000 117600 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k27h31_1 : entry true policyS632k27h31 27 31 117600 57337 5 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k27h31_2 : entry true policyS632k27h31 27 31 57337 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem coverS632k27h31 : Covers true policyS632k27h31 27 31 :=
  ChainAt.cons partS632k27h31_0 (ChainAt.cons partS632k27h31_1 (ChainAt.endAt partS632k27h31_2))

theorem rangeS632k27h31 : Section true 632 689 27 31 :=
  section_of (p:=13988) (u:=109488) (P:=69933) coverS632k27h31 tollS632k27h31 gainS632k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
