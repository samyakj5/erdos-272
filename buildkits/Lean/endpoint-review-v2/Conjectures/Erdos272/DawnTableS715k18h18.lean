module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 715 to 739, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS715k18h18 : Mid.Policy := ⟨715, 739, 8, 5, 9353, 99812, false⟩

private theorem gainS715k18h18 : WorstPoint.Gram.checkGain true 18 46030 715 25 = true := by
  decide +kernel

private theorem tollS715k18h18 : WorstPoint.hitToll policyS715k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS715k18h18_0 : entry true policyS715k18h18 18 18 254000 138224 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_1 : entry true policyS715k18h18 18 18 138224 115915 4 1490341 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_2 : entry true policyS715k18h18 18 18 115915 99036 4 1365053 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_3 : entry true policyS715k18h18 18 18 99036 88259 5 1262001 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_4 : entry true policyS715k18h18 18 18 88259 81495 5 1191539 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_5 : entry true policyS715k18h18 18 18 81495 76881 5 1145095 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_6 : entry true policyS715k18h18 18 18 76881 73712 5 1112299 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_7 : entry true policyS715k18h18 18 18 73712 71591 5 1089201 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_8 : entry true policyS715k18h18 18 18 71591 70077 5 1073461 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_9 : entry true policyS715k18h18 18 18 70077 69113 5 1062085 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_10 : entry true policyS715k18h18 18 18 69113 68429 5 1054777 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_11 : entry true policyS715k18h18 18 18 68429 67906 5 1049559 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_12 : entry true policyS715k18h18 18 18 67906 67595 5 1045553 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_13 : entry true policyS715k18h18 18 18 67595 67343 5 1043163 0 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_15 : entry true policyS715k18h18 18 18 67343 63321 5 1041223 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_16 : entry true policyS715k18h18 18 18 63321 60935 5 1009749 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_17 : entry true policyS715k18h18 18 18 60935 57458 4 990602 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_18 : entry true policyS715k18h18 18 18 57458 51482 4 962016 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_19 : entry true policyS715k18h18 18 18 51482 41283 4 910786 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_20 : entry true policyS715k18h18 18 18 41283 23951 4 815930 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_21 : entry true policyS715k18h18 18 18 23951 0 3 622246 0 72616 = true := by
  decide +kernel

private theorem partS715k18h18_22 : entry true policyS715k18h18 18 18 67343 65773 5 1041223 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_23 : entry true policyS715k18h18 18 18 65773 64588 5 1029051 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_24 : entry true policyS715k18h18 18 18 64588 63496 5 1019769 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_25 : entry true policyS715k18h18 18 18 63496 62742 5 1011139 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_26 : entry true policyS715k18h18 18 18 62742 61540 4 1005136 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_27 : entry true policyS715k18h18 18 18 61540 59414 4 995492 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_28 : entry true policyS715k18h18 18 18 59414 55590 4 978200 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_29 : entry true policyS715k18h18 18 18 55590 48729 4 946302 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_30 : entry true policyS715k18h18 18 18 48729 36276 4 886186 72616 1000000 = true := by
  decide +kernel

private theorem partS715k18h18_31 : entry true policyS715k18h18 18 18 36276 11441 4 765052 72616 1000000 = true := by
  decide +kernel

private theorem chainS715k18h18_32 : ChainAt true policyS715k18h18 18 18 11441 72616 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 11441) < 72616)

private theorem chainS715k18h18_14 : ChainAt true policyS715k18h18 18 18 67343 0 1000000 :=
  ChainAt.split (mid:=72616) (ChainAt.cons partS715k18h18_15 (ChainAt.cons partS715k18h18_16 (ChainAt.cons partS715k18h18_17 (ChainAt.cons partS715k18h18_18 (ChainAt.cons partS715k18h18_19 (ChainAt.cons partS715k18h18_20 (ChainAt.endAt partS715k18h18_21))))))) (ChainAt.cons partS715k18h18_22 (ChainAt.cons partS715k18h18_23 (ChainAt.cons partS715k18h18_24 (ChainAt.cons partS715k18h18_25 (ChainAt.cons partS715k18h18_26 (ChainAt.cons partS715k18h18_27 (ChainAt.cons partS715k18h18_28 (ChainAt.cons partS715k18h18_29 (ChainAt.cons partS715k18h18_30 (ChainAt.cons partS715k18h18_31 (chainS715k18h18_32)))))))))))

private theorem chainS715k18h18_13 : ChainAt true policyS715k18h18 18 18 67595 0 1000000 :=
  ChainAt.cons partS715k18h18_13 (chainS715k18h18_14)

private theorem coverS715k18h18 : Covers true policyS715k18h18 18 18 :=
  ChainAt.cons partS715k18h18_0 (ChainAt.cons partS715k18h18_1 (ChainAt.cons partS715k18h18_2 (ChainAt.cons partS715k18h18_3 (ChainAt.cons partS715k18h18_4 (ChainAt.cons partS715k18h18_5 (ChainAt.cons partS715k18h18_6 (ChainAt.cons partS715k18h18_7 (ChainAt.cons partS715k18h18_8 (ChainAt.cons partS715k18h18_9 (ChainAt.cons partS715k18h18_10 (ChainAt.cons partS715k18h18_11 (ChainAt.cons partS715k18h18_12 (chainS715k18h18_13)))))))))))))

theorem rangeS715k18h18 : Section true 715 739 18 18 :=
  section_of (p:=9353) (u:=99812) (P:=46030) coverS715k18h18 tollS715k18h18 gainS715k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
