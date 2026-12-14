module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k13h13 : Mid.Policy := ⟨575, 631, 26, 13, 9497, 96071, false⟩

private theorem gainextraS575k13h13 : WorstPoint.Gram.checkGain true 13 30621 575 57 = true := by
  decide +kernel

private theorem tollextraS575k13h13 : WorstPoint.crestToll policyextraS575k13h13 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k13h13_0 : entry true policyextraS575k13h13 13 13 254000 149751 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_1 : entry true policyextraS575k13h13 13 13 149751 124293 3 1551909 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_2 : entry true policyextraS575k13h13 13 13 124293 103514 3 1414211 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_3 : entry true policyextraS575k13h13 13 13 103514 86225 3 1290945 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_4 : entry true policyextraS575k13h13 13 13 86225 74298 3 1178565 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_5 : entry true policyextraS575k13h13 13 13 74298 66196 3 1094309 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_6 : entry true policyextraS575k13h13 13 13 66196 59295 4 1033145 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_7 : entry true policyextraS575k13h13 13 13 59295 53172 4 978025 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_8 : entry true policyextraS575k13h13 13 13 53172 47788 4 926365 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_9 : entry true policyextraS575k13h13 13 13 47788 42904 4 878421 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_10 : entry true policyextraS575k13h13 13 13 42904 38495 4 832533 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_11 : entry true policyextraS575k13h13 13 13 38495 34386 4 788807 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_12 : entry true policyextraS575k13h13 13 13 34386 30421 4 745741 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_13 : entry true policyextraS575k13h13 13 13 30421 26620 4 701667 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_14 : entry true policyextraS575k13h13 13 13 26620 22939 4 656627 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_15 : entry true policyextraS575k13h13 13 13 22939 19430 4 609827 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_16 : entry true policyextraS575k13h13 13 13 19430 16154 4 561569 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_17 : entry true policyextraS575k13h13 13 13 16154 11264 3 512394 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k13h13_18 : entry true policyextraS575k13h13 13 13 11264 0 3 428528 0 1000000 = true := by
  decide +kernel

private theorem chainextraS575k13h13_13 : ChainAt true policyextraS575k13h13 13 13 30421 0 1000000 :=
  ChainAt.cons partextraS575k13h13_13 (ChainAt.cons partextraS575k13h13_14 (ChainAt.cons partextraS575k13h13_15 (ChainAt.cons partextraS575k13h13_16 (ChainAt.cons partextraS575k13h13_17 (ChainAt.endAt partextraS575k13h13_18)))))

private theorem coverextraS575k13h13 : Covers true policyextraS575k13h13 13 13 :=
  ChainAt.cons partextraS575k13h13_0 (ChainAt.cons partextraS575k13h13_1 (ChainAt.cons partextraS575k13h13_2 (ChainAt.cons partextraS575k13h13_3 (ChainAt.cons partextraS575k13h13_4 (ChainAt.cons partextraS575k13h13_5 (ChainAt.cons partextraS575k13h13_6 (ChainAt.cons partextraS575k13h13_7 (ChainAt.cons partextraS575k13h13_8 (ChainAt.cons partextraS575k13h13_9 (ChainAt.cons partextraS575k13h13_10 (ChainAt.cons partextraS575k13h13_11 (ChainAt.cons partextraS575k13h13_12 (chainextraS575k13h13_13)))))))))))))

theorem rangeextraS575k13h13 : Section true 575 631 13 13 :=
  section_of (k:=13) (H:=13) (N:=575) (M:=631) (p:=9497) (u:=96071) (P:=30621) coverextraS575k13h13 tollextraS575k13h13 gainextraS575k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
