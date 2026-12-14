module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k23h23 : Mid.Policy := ⟨800, 849, 3, 2, 9587, 102341, false⟩

private theorem gainS800k23h23 : WorstPoint.Gram.checkGain true 23 60697 800 50 = true := by
  decide +kernel

private theorem tollS800k23h23 : WorstPoint.hitToll policyS800k23h23 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k23h23_0 : entry true policyS800k23h23 23 23 254000 144816 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_1 : entry true policyS800k23h23 23 23 144816 129992 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_2 : entry true policyS800k23h23 23 23 129992 119340 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_3 : entry true policyS800k23h23 23 23 119340 102035 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_4 : entry true policyS800k23h23 23 23 102035 79240 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_5 : entry true policyS800k23h23 23 23 79240 51563 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_6 : entry true policyS800k23h23 23 23 51563 16591 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k23h23_7 : entry true policyS800k23h23 23 23 16591 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem coverS800k23h23 : Covers true policyS800k23h23 23 23 :=
  ChainAt.cons partS800k23h23_0 (ChainAt.cons partS800k23h23_1 (ChainAt.cons partS800k23h23_2 (ChainAt.cons partS800k23h23_3 (ChainAt.cons partS800k23h23_4 (ChainAt.cons partS800k23h23_5 (ChainAt.cons partS800k23h23_6 (ChainAt.endAt partS800k23h23_7)))))))

theorem rangeS800k23h23 : Section true 800 849 23 23 :=
  section_of (p:=9587) (u:=102341) (P:=60697) coverS800k23h23 tollS800k23h23 gainS800k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
