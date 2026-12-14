module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenS400k9h9 : Mid.Policy := ⟨400, 449, 18, 9, 10623, 92956, false⟩

private theorem gainGlenS400k9h9 : WorstPoint.Gram.checkGain true 9 17693 400 50 = true := by
  decide +kernel

private theorem tollGlenS400k9h9 : WorstPoint.crestToll policyGlenS400k9h9 10 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenS400k9h9_0 : entry true policyGlenS400k9h9 9 9 254000 112044 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_1 : entry true policyGlenS400k9h9 9 9 112044 107601 2 1343921 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_2 : entry true policyGlenS400k9h9 9 9 107601 102088 2 1317105 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_3 : entry true policyGlenS400k9h9 9 9 102088 96445 2 1283051 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_4 : entry true policyGlenS400k9h9 9 9 96445 90745 2 1247225 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_5 : entry true policyGlenS400k9h9 9 9 90745 84803 2 1209959 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_6 : entry true policyGlenS400k9h9 9 9 84803 79749 2 1169841 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_7 : entry true policyGlenS400k9h9 9 9 79749 75020 2 1134597 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_8 : entry true policyGlenS400k9h9 9 9 75020 71439 2 1100593 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_9 : entry true policyGlenS400k9h9 9 9 71439 67944 2 1074125 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_10 : entry true policyGlenS400k9h9 9 9 67944 65240 2 1047645 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_11 : entry true policyGlenS400k9h9 9 9 65240 63321 2 1026687 0 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_13 : entry true policyGlenS400k9h9 9 9 63321 56322 2 1011549 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_14 : entry true policyGlenS400k9h9 9 9 56322 50237 3 954293 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_15 : entry true policyGlenS400k9h9 9 9 50237 43924 3 901547 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_16 : entry true policyGlenS400k9h9 9 9 43924 37775 3 843325 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_17 : entry true policyGlenS400k9h9 9 9 37775 32004 3 782433 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_18 : entry true policyGlenS400k9h9 9 9 32004 26734 3 720589 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_19 : entry true policyGlenS400k9h9 9 9 26734 20724 3 659023 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_20 : entry true policyGlenS400k9h9 9 9 20724 13496 3 580835 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_21 : entry true policyGlenS400k9h9 9 9 13496 6808 3 469691 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_22 : entry true policyGlenS400k9h9 9 9 6808 776 3 335045 0 67937 = true := by
  decide +kernel

private theorem partGlenS400k9h9_23 : entry true policyGlenS400k9h9 9 9 776 0 2 116428 0 67937 = true := by
  decide +kernel

private theorem chainGlenS400k9h9_13 : ChainAt true policyGlenS400k9h9 9 9 63321 0 67937 :=
  ChainAt.cons partGlenS400k9h9_13 (ChainAt.cons partGlenS400k9h9_14 (ChainAt.cons partGlenS400k9h9_15 (ChainAt.cons partGlenS400k9h9_16 (ChainAt.cons partGlenS400k9h9_17 (ChainAt.cons partGlenS400k9h9_18 (ChainAt.cons partGlenS400k9h9_19 (ChainAt.cons partGlenS400k9h9_20 (ChainAt.cons partGlenS400k9h9_21 (ChainAt.cons partGlenS400k9h9_22 (ChainAt.endAt partGlenS400k9h9_23))))))))))

private theorem partGlenS400k9h9_24 : entry true policyGlenS400k9h9 9 9 63321 51976 3 839519 67937 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_25 : entry true policyGlenS400k9h9 9 9 51976 36472 3 694575 67937 1000000 = true := by
  decide +kernel

private theorem partGlenS400k9h9_26 : entry true policyGlenS400k9h9 9 9 36472 14291 3 382781 67937 1000000 = true := by
  decide +kernel

private theorem chainGlenS400k9h9_27 : ChainAt true policyGlenS400k9h9 9 9 14291 67937 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 14291) < 67937)

private theorem chainGlenS400k9h9_24 : ChainAt true policyGlenS400k9h9 9 9 63321 67937 1000000 :=
  ChainAt.cons partGlenS400k9h9_24 (ChainAt.cons partGlenS400k9h9_25 (ChainAt.cons partGlenS400k9h9_26 (chainGlenS400k9h9_27)))

private theorem chainGlenS400k9h9_12 : ChainAt true policyGlenS400k9h9 9 9 63321 0 1000000 :=
  ChainAt.split (mid:=67937) (chainGlenS400k9h9_13) (chainGlenS400k9h9_24)

private theorem coverGlenS400k9h9 : Covers true policyGlenS400k9h9 9 9 :=
  ChainAt.cons partGlenS400k9h9_0 (ChainAt.cons partGlenS400k9h9_1 (ChainAt.cons partGlenS400k9h9_2 (ChainAt.cons partGlenS400k9h9_3 (ChainAt.cons partGlenS400k9h9_4 (ChainAt.cons partGlenS400k9h9_5 (ChainAt.cons partGlenS400k9h9_6 (ChainAt.cons partGlenS400k9h9_7 (ChainAt.cons partGlenS400k9h9_8 (ChainAt.cons partGlenS400k9h9_9 (ChainAt.cons partGlenS400k9h9_10 (ChainAt.cons partGlenS400k9h9_11 (chainGlenS400k9h9_12))))))))))))

theorem rangeGlenS400k9h9 : Section true 400 449 9 9 :=
  section_of (N:=400) (M:=449) (k:=9) (H:=9) (p:=10623) (u:=92956) (P:=17693) coverGlenS400k9h9 tollGlenS400k9h9 gainGlenS400k9h9
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
