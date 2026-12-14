module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW575k12h12 : Mid.Policy := ⟨575, 631, 24, 12, 8452, 93153, false⟩

private theorem gainextraW575k12h12 : WorstPoint.Gram.checkGain false 12 23255 575 57 = true := by
  decide +kernel

private theorem tollextraW575k12h12 : WorstPoint.crestToll policyextraW575k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraW575k12h12_0 : entry false policyextraW575k12h12 12 12 254000 140905 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_1 : entry false policyextraW575k12h12 12 12 140905 113760 2 1505495 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_2 : entry false policyextraW575k12h12 12 12 113760 93454 2 1353135 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_3 : entry false policyextraW575k12h12 12 12 93454 79356 3 1226811 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_4 : entry false policyextraW575k12h12 12 12 79356 67584 3 1130809 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_5 : entry false policyextraW575k12h12 12 12 67584 57556 3 1043879 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_6 : entry false policyextraW575k12h12 12 12 57556 49409 3 963635 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_7 : entry false policyextraW575k12h12 12 12 49409 42757 3 893127 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_8 : entry false policyextraW575k12h12 12 12 42757 37126 3 831113 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_9 : entry false policyextraW575k12h12 12 12 37126 32216 3 774727 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_10 : entry false policyextraW575k12h12 12 12 32216 28026 3 721955 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_11 : entry false policyextraW575k12h12 12 12 28026 24286 3 673641 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_12 : entry false policyextraW575k12h12 12 12 24286 20272 4 627361 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_13 : entry false policyextraW575k12h12 12 12 20272 15043 4 573521 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_14 : entry false policyextraW575k12h12 12 12 15043 8736 4 494601 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_15 : entry false policyextraW575k12h12 12 12 8736 1299 4 377869 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k12h12_16 : entry false policyextraW575k12h12 12 12 1299 0 2 148168 0 1000000 = true := by
  decide +kernel

private theorem chainextraW575k12h12_13 : ChainAt false policyextraW575k12h12 12 12 20272 0 1000000 :=
  ChainAt.cons partextraW575k12h12_13 (ChainAt.cons partextraW575k12h12_14 (ChainAt.cons partextraW575k12h12_15 (ChainAt.endAt partextraW575k12h12_16)))

private theorem coverextraW575k12h12 : Covers false policyextraW575k12h12 12 12 :=
  ChainAt.cons partextraW575k12h12_0 (ChainAt.cons partextraW575k12h12_1 (ChainAt.cons partextraW575k12h12_2 (ChainAt.cons partextraW575k12h12_3 (ChainAt.cons partextraW575k12h12_4 (ChainAt.cons partextraW575k12h12_5 (ChainAt.cons partextraW575k12h12_6 (ChainAt.cons partextraW575k12h12_7 (ChainAt.cons partextraW575k12h12_8 (ChainAt.cons partextraW575k12h12_9 (ChainAt.cons partextraW575k12h12_10 (ChainAt.cons partextraW575k12h12_11 (ChainAt.cons partextraW575k12h12_12 (chainextraW575k12h12_13)))))))))))))

theorem rangeextraW575k12h12 : Section false 575 631 12 12 :=
  section_of (k:=12) (H:=12) (N:=575) (M:=631) (p:=8452) (u:=93153) (P:=23255) coverextraW575k12h12 tollextraW575k12h12 gainextraW575k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
