module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL604k14h14 : Mid.Policy := ⟨604, 631, 28, 14, 8727, 97750, false⟩

private theorem gainextraL604k14h14 : WorstPoint.Gram.checkGain true 13 31108 604 28 = true := by
  decide +kernel

private theorem tollextraL604k14h14 : WorstPoint.crestToll policyextraL604k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL604k14h14_0 : entry false policyextraL604k14h14 14 14 254000 148373 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_1 : entry false policyextraL604k14h14 14 14 148373 120906 3 1544771 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_2 : entry false policyextraL604k14h14 14 14 120906 98914 3 1394863 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_3 : entry false policyextraL604k14h14 14 14 98914 82063 3 1262025 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_4 : entry false policyextraL604k14h14 14 14 82063 70817 4 1149867 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_5 : entry false policyextraL604k14h14 14 14 70817 61145 4 1068461 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_6 : entry false policyextraL604k14h14 14 14 61145 52987 4 993103 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_7 : entry false policyextraL604k14h14 14 14 52987 46058 4 924759 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_8 : entry false policyextraL604k14h14 14 14 46058 40070 4 862447 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_9 : entry false policyextraL604k14h14 14 14 40070 34768 4 804701 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_10 : entry false policyextraL604k14h14 14 14 34768 30036 4 749849 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_11 : entry false policyextraL604k14h14 14 14 30036 25550 4 697237 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_12 : entry false policyextraL604k14h14 14 14 25550 21357 4 643377 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_13 : entry false policyextraL604k14h14 14 14 21357 17616 4 588563 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_14 : entry false policyextraL604k14h14 14 14 17616 11365 3 534902 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k14h14_15 : entry false policyextraL604k14h14 14 14 11365 0 3 430428 0 1000000 = true := by
  decide +kernel

private theorem chainextraL604k14h14_13 : ChainAt false policyextraL604k14h14 14 14 21357 0 1000000 :=
  ChainAt.cons partextraL604k14h14_13 (ChainAt.cons partextraL604k14h14_14 (ChainAt.endAt partextraL604k14h14_15))

private theorem coverextraL604k14h14 : Covers false policyextraL604k14h14 14 14 :=
  ChainAt.cons partextraL604k14h14_0 (ChainAt.cons partextraL604k14h14_1 (ChainAt.cons partextraL604k14h14_2 (ChainAt.cons partextraL604k14h14_3 (ChainAt.cons partextraL604k14h14_4 (ChainAt.cons partextraL604k14h14_5 (ChainAt.cons partextraL604k14h14_6 (ChainAt.cons partextraL604k14h14_7 (ChainAt.cons partextraL604k14h14_8 (ChainAt.cons partextraL604k14h14_9 (ChainAt.cons partextraL604k14h14_10 (ChainAt.cons partextraL604k14h14_11 (ChainAt.cons partextraL604k14h14_12 (chainextraL604k14h14_13)))))))))))))

theorem rangeextraL604k14h14 : Section 604 631 14 14 :=
  section_of (k:=14) (H:=14) (N:=604) (M:=631) (p:=8727) (u:=97750) (P:=31108) coverextraL604k14h14 tollextraL604k14h14 gainextraL604k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
