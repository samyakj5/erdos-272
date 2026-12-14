module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k27h31 : Mid.Policy := ⟨800, 849, 3, 2, 11030, 105556, false⟩

private theorem gainS800k27h31 : WorstPoint.Gram.checkGain true 27 71613 800 50 = true := by
  decide +kernel

private theorem tollS800k27h31 : WorstPoint.hitToll policyS800k27h31 32 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k27h31_0 : entry true policyS800k27h31 27 31 254000 123121 7 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k27h31_1 : entry true policyS800k27h31 27 31 123121 68287 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k27h31_2 : entry true policyS800k27h31 27 31 68287 13739 5 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k27h31_3 : entry true policyS800k27h31 27 31 13739 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS800k27h31 : Covers true policyS800k27h31 27 31 :=
  ChainAt.cons partS800k27h31_0 (ChainAt.cons partS800k27h31_1 (ChainAt.cons partS800k27h31_2 (ChainAt.endAt partS800k27h31_3)))

theorem rangeS800k27h31 : Section true 800 849 27 31 :=
  section_of (p:=11030) (u:=105556) (P:=71613) coverS800k27h31 tollS800k27h31 gainS800k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
