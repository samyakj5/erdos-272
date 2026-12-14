module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k22h22 : Mid.Policy := ⟨800, 849, 3, 2, 9443, 101527, false⟩

private theorem gainS800k22h22 : WorstPoint.Gram.checkGain true 22 57933 800 50 = true := by
  decide +kernel

private theorem tollS800k22h22 : WorstPoint.hitToll policyS800k22h22 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k22h22_0 : entry true policyS800k22h22 22 22 254000 142250 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_1 : entry true policyS800k22h22 22 22 142250 126049 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_2 : entry true policyS800k22h22 22 22 126049 119619 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_3 : entry true policyS800k22h22 22 22 119619 110110 6 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_4 : entry true policyS800k22h22 22 22 110110 100640 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_5 : entry true policyS800k22h22 22 22 100640 88707 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_6 : entry true policyS800k22h22 22 22 88707 73273 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_7 : entry true policyS800k22h22 22 22 73273 53391 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_8 : entry true policyS800k22h22 22 22 53391 26697 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k22h22_9 : entry true policyS800k22h22 22 22 26697 0 3 1000 0 1000000 = true := by
  decide +kernel

private theorem coverS800k22h22 : Covers true policyS800k22h22 22 22 :=
  ChainAt.cons partS800k22h22_0 (ChainAt.cons partS800k22h22_1 (ChainAt.cons partS800k22h22_2 (ChainAt.cons partS800k22h22_3 (ChainAt.cons partS800k22h22_4 (ChainAt.cons partS800k22h22_5 (ChainAt.cons partS800k22h22_6 (ChainAt.cons partS800k22h22_7 (ChainAt.cons partS800k22h22_8 (ChainAt.endAt partS800k22h22_9)))))))))

theorem rangeS800k22h22 : Section true 800 849 22 22 :=
  section_of (p:=9443) (u:=101527) (P:=57933) coverS800k22h22 tollS800k22h22 gainS800k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
