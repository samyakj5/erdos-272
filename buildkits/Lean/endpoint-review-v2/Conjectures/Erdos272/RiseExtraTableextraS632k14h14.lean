module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 689, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS632k14h14 : Mid.Policy := ⟨632, 689, 7, 4, 9365, 96554, false⟩

private theorem gainextraS632k14h14 : WorstPoint.Gram.checkGain true 14 34289 632 58 = true := by
  decide +kernel

private theorem tollextraS632k14h14 : WorstPoint.hitToll policyextraS632k14h14 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS632k14h14_0 : entry true policyextraS632k14h14 14 14 254000 143188 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_1 : entry true policyextraS632k14h14 14 14 143188 114550 3 1516809 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_2 : entry true policyextraS632k14h14 14 14 114550 92008 3 1357011 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_3 : entry true policyextraS632k14h14 14 14 92008 77067 3 1216515 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_4 : entry true policyextraS632k14h14 14 14 77067 67033 4 1113639 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_5 : entry true policyextraS632k14h14 14 14 67033 58374 4 1038831 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_6 : entry true policyextraS632k14h14 14 14 58374 51077 4 969631 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_7 : entry true policyextraS632k14h14 14 14 51077 44932 4 907211 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_8 : entry true policyextraS632k14h14 14 14 44932 39546 4 851089 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_9 : entry true policyextraS632k14h14 14 14 39546 34818 4 798649 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_10 : entry true policyextraS632k14h14 14 14 34818 30578 4 749585 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_11 : entry true policyextraS632k14h14 14 14 30578 26603 4 702665 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_12 : entry true policyextraS632k14h14 14 14 26603 22968 4 655619 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_13 : entry true policyextraS632k14h14 14 14 22968 19620 4 609409 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_14 : entry true policyextraS632k14h14 14 14 19620 14905 3 563486 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k14h14_15 : entry true policyextraS632k14h14 14 14 14905 0 3 491546 0 1000000 = true := by
  decide +kernel

private theorem chainextraS632k14h14_13 : ChainAt true policyextraS632k14h14 14 14 22968 0 1000000 :=
  ChainAt.cons partextraS632k14h14_13 (ChainAt.cons partextraS632k14h14_14 (ChainAt.endAt partextraS632k14h14_15))

private theorem coverextraS632k14h14 : Covers true policyextraS632k14h14 14 14 :=
  ChainAt.cons partextraS632k14h14_0 (ChainAt.cons partextraS632k14h14_1 (ChainAt.cons partextraS632k14h14_2 (ChainAt.cons partextraS632k14h14_3 (ChainAt.cons partextraS632k14h14_4 (ChainAt.cons partextraS632k14h14_5 (ChainAt.cons partextraS632k14h14_6 (ChainAt.cons partextraS632k14h14_7 (ChainAt.cons partextraS632k14h14_8 (ChainAt.cons partextraS632k14h14_9 (ChainAt.cons partextraS632k14h14_10 (ChainAt.cons partextraS632k14h14_11 (ChainAt.cons partextraS632k14h14_12 (chainextraS632k14h14_13)))))))))))))

theorem rangeextraS632k14h14 : Section true 632 689 14 14 :=
  section_of (p:=9365) (u:=96554) (P:=34289) coverextraS632k14h14 tollextraS632k14h14 gainextraS632k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
