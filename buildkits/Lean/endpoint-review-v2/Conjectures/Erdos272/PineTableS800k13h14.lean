module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 13 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k13h14 : Mid.Policy := ⟨800, 849, 3, 2, 7342, 93997, false⟩

private theorem gainS800k13h14 : WorstPoint.Gram.checkGain true 13 32358 800 50 = true := by
  decide +kernel

private theorem tollS800k13h14 : WorstPoint.hitToll policyS800k13h14 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k13h14_0 : entry true policyS800k13h14 13 14 254000 114612 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_1 : entry true policyS800k13h14 13 14 114612 81173 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_2 : entry true policyS800k13h14 13 14 81173 59883 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_3 : entry true policyS800k13h14 13 14 59883 47024 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_4 : entry true policyS800k13h14 13 14 47024 39184 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_5 : entry true policyS800k13h14 13 14 39184 34309 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_6 : entry true policyS800k13h14 13 14 34309 30829 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_7 : entry true policyS800k13h14 13 14 30829 27561 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_8 : entry true policyS800k13h14 13 14 27561 24447 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_9 : entry true policyS800k13h14 13 14 24447 21038 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_10 : entry true policyS800k13h14 13 14 21038 17126 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_11 : entry true policyS800k13h14 13 14 17126 11083 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_12 : entry true policyS800k13h14 13 14 11083 1569 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k13h14_13 : entry true policyS800k13h14 13 14 1569 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS800k13h14 : Covers true policyS800k13h14 13 14 :=
  ChainAt.cons partS800k13h14_0 (ChainAt.cons partS800k13h14_1 (ChainAt.cons partS800k13h14_2 (ChainAt.cons partS800k13h14_3 (ChainAt.cons partS800k13h14_4 (ChainAt.cons partS800k13h14_5 (ChainAt.cons partS800k13h14_6 (ChainAt.cons partS800k13h14_7 (ChainAt.cons partS800k13h14_8 (ChainAt.cons partS800k13h14_9 (ChainAt.cons partS800k13h14_10 (ChainAt.cons partS800k13h14_11 (ChainAt.cons partS800k13h14_12 (ChainAt.endAt partS800k13h14_13)))))))))))))

theorem rangeS800k13h14 : Section true 800 849 13 14 :=
  section_of (p:=7342) (u:=93997) (P:=32358) coverS800k13h14 tollS800k13h14 gainS800k13h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
