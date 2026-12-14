module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k14h14 : Mid.Policy := ⟨632, 689, 8, 5, 9365, 96554, false⟩

private theorem gainS632k14h14 : WorstPoint.Gram.checkGain true 14 34289 632 58 = true := by
  decide +kernel

private theorem tollS632k14h14 : WorstPoint.hitToll policyS632k14h14 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k14h14_0 : entry true policyS632k14h14 14 14 254000 142089 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_1 : entry true policyS632k14h14 14 14 142089 112939 3 1510989 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_2 : entry true policyS632k14h14 14 14 112939 89384 3 1347457 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_3 : entry true policyS632k14h14 14 14 89384 74297 3 1199089 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_4 : entry true policyS632k14h14 14 14 74297 63927 4 1093501 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_5 : entry true policyS632k14h14 14 14 63927 54917 4 1014553 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_6 : entry true policyS632k14h14 14 14 54917 47338 4 940577 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_7 : entry true policyS632k14h14 14 14 47338 40774 4 873493 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_8 : entry true policyS632k14h14 14 14 40774 35033 4 810905 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_9 : entry true policyS632k14h14 14 14 35033 29920 4 751887 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_10 : entry true policyS632k14h14 14 14 29920 25158 4 695097 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_11 : entry true policyS632k14h14 14 14 25158 20854 4 637653 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_12 : entry true policyS632k14h14 14 14 20854 16809 4 580839 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_13 : entry true policyS632k14h14 14 14 16809 6102 3 521800 0 1000000 = true := by
  decide +kernel

private theorem partS632k14h14_14 : entry true policyS632k14h14 14 14 6102 0 2 315662 0 1000000 = true := by
  decide +kernel

private theorem chainS632k14h14_13 : ChainAt true policyS632k14h14 14 14 16809 0 1000000 :=
  ChainAt.cons partS632k14h14_13 (ChainAt.endAt partS632k14h14_14)

private theorem coverS632k14h14 : Covers true policyS632k14h14 14 14 :=
  ChainAt.cons partS632k14h14_0 (ChainAt.cons partS632k14h14_1 (ChainAt.cons partS632k14h14_2 (ChainAt.cons partS632k14h14_3 (ChainAt.cons partS632k14h14_4 (ChainAt.cons partS632k14h14_5 (ChainAt.cons partS632k14h14_6 (ChainAt.cons partS632k14h14_7 (ChainAt.cons partS632k14h14_8 (ChainAt.cons partS632k14h14_9 (ChainAt.cons partS632k14h14_10 (ChainAt.cons partS632k14h14_11 (ChainAt.cons partS632k14h14_12 (chainS632k14h14_13)))))))))))))

theorem rangeS632k14h14 : Section true 632 689 14 14 :=
  section_of (p:=9365) (u:=96554) (P:=34289) coverS632k14h14 tollS632k14h14 gainS632k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
