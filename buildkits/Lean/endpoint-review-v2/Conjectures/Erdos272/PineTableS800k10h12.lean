module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 10 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k10h12 : Mid.Policy := ⟨800, 849, 3, 2, 6657, 91367, false⟩

private theorem gainS800k10h12 : WorstPoint.Gram.checkGain true 10 23429 800 50 = true := by
  decide +kernel

private theorem tollS800k10h12 : WorstPoint.hitToll policyS800k10h12 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k10h12_0 : entry true policyS800k10h12 10 12 254000 82383 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_1 : entry true policyS800k10h12 10 12 82383 57810 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_2 : entry true policyS800k10h12 10 12 57810 44713 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_3 : entry true policyS800k10h12 10 12 44713 38108 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_4 : entry true policyS800k10h12 10 12 38108 34858 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_5 : entry true policyS800k10h12 10 12 34858 32110 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_6 : entry true policyS800k10h12 10 12 32110 29704 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_7 : entry true policyS800k10h12 10 12 29704 27553 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_8 : entry true policyS800k10h12 10 12 27553 25667 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_9 : entry true policyS800k10h12 10 12 25667 23910 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_10 : entry true policyS800k10h12 10 12 23910 21512 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_11 : entry true policyS800k10h12 10 12 21512 19300 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_12 : entry true policyS800k10h12 10 12 19300 15639 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_13 : entry true policyS800k10h12 10 12 15639 9433 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k10h12_14 : entry true policyS800k10h12 10 12 9433 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem chainS800k10h12_13 : ChainAt true policyS800k10h12 10 12 15639 0 1000000 :=
  ChainAt.cons partS800k10h12_13 (ChainAt.endAt partS800k10h12_14)

private theorem coverS800k10h12 : Covers true policyS800k10h12 10 12 :=
  ChainAt.cons partS800k10h12_0 (ChainAt.cons partS800k10h12_1 (ChainAt.cons partS800k10h12_2 (ChainAt.cons partS800k10h12_3 (ChainAt.cons partS800k10h12_4 (ChainAt.cons partS800k10h12_5 (ChainAt.cons partS800k10h12_6 (ChainAt.cons partS800k10h12_7 (ChainAt.cons partS800k10h12_8 (ChainAt.cons partS800k10h12_9 (ChainAt.cons partS800k10h12_10 (ChainAt.cons partS800k10h12_11 (ChainAt.cons partS800k10h12_12 (chainS800k10h12_13)))))))))))))

theorem rangeS800k10h12 : Section true 800 849 10 12 :=
  section_of (p:=6657) (u:=91367) (P:=23429) coverS800k10h12 tollS800k10h12 gainS800k10h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
