module

public import Conjectures.Erdos272.RidgeChain

/-! Refined column bounds for boards 500 to 574, witness sizes 9 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RidgeCheck
open Conjectures.Erdos272.ShortBound.BasinCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k9h10 : Mid.Policy := ⟨500, 574, 2, 1, 9530, 91861, false⟩

private theorem gainS500k9h10 : WorstPoint.Gram.checkGain true 9 18657 500 75 = true := by
  decide +kernel

private theorem tollS500k9h10 : WorstPoint.crestToll policyS500k9h10 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k9h10_0 : entry true policyS500k9h10 9 10 254000 110139 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_1 : entry true policyS500k9h10 9 10 110139 104459 2 1332489 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_2 : entry true policyS500k9h10 9 10 104459 98004 2 1297807 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_3 : entry true policyS500k9h10 9 10 98004 90860 2 1257225 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_4 : entry true policyS500k9h10 9 10 90860 83376 2 1210721 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_5 : entry true policyS500k9h10 9 10 83376 76515 2 1159999 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_6 : entry true policyS500k9h10 9 10 76515 70550 2 1111455 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_7 : entry true policyS500k9h10 9 10 70550 65986 2 1067451 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_8 : entry true policyS500k9h10 9 10 65986 62160 2 1032511 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_9 : entry true policyS500k9h10 9 10 62160 59260 2 1002279 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_10 : entry true policyS500k9h10 9 10 59260 57338 2 978737 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_11 : entry true policyS500k9h10 9 10 57338 55527 2 962817 0 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_13 : entry true policyS500k9h10 9 10 55527 47707 3 947569 0 59009 = true := by
  decide +kernel

private theorem partS500k9h10_14 : entry true policyS500k9h10 9 10 47707 39103 3 878679 0 59009 = true := by
  decide +kernel

private theorem partS500k9h10_15 : entry true policyS500k9h10 9 10 39103 30701 3 795981 0 59009 = true := by
  decide +kernel

private theorem partS500k9h10_16 : entry true policyS500k9h10 9 10 30701 23223 3 705871 0 59009 = true := by
  decide +kernel

private theorem partS500k9h10_17 : entry true policyS500k9h10 9 10 23223 14954 3 614565 0 59009 = true := by
  decide +kernel

private theorem partS500k9h10_18 : entry true policyS500k9h10 9 10 14954 6190 3 494149 0 59009 = true := by
  decide +kernel

private theorem partS500k9h10_19 : entry true policyS500k9h10 9 10 6190 0 3 319709 0 59009 = true := by
  decide +kernel

private theorem chainS500k9h10_13 : ChainAt true policyS500k9h10 9 10 55527 0 59009 :=
  ChainAt.cons partS500k9h10_13 (ChainAt.cons partS500k9h10_14 (ChainAt.cons partS500k9h10_15 (ChainAt.cons partS500k9h10_16 (ChainAt.cons partS500k9h10_17 (ChainAt.cons partS500k9h10_18 (ChainAt.endAt partS500k9h10_19))))))

private theorem partS500k9h10_20 : entry true policyS500k9h10 9 10 55527 46732 3 778983 59009 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_21 : entry true policyS500k9h10 9 10 46732 35142 3 661135 59009 1000000 = true := by
  decide +kernel

private theorem partS500k9h10_22 : entry true policyS500k9h10 9 10 35142 18678 3 445709 59009 1000000 = true := by
  decide +kernel

private theorem chainS500k9h10_23 : ChainAt true policyS500k9h10 9 10 18678 59009 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18678) < 59009)

private theorem chainS500k9h10_20 : ChainAt true policyS500k9h10 9 10 55527 59009 1000000 :=
  ChainAt.cons partS500k9h10_20 (ChainAt.cons partS500k9h10_21 (ChainAt.cons partS500k9h10_22 (chainS500k9h10_23)))

private theorem chainS500k9h10_12 : ChainAt true policyS500k9h10 9 10 55527 0 1000000 :=
  ChainAt.split (mid:=59009) (chainS500k9h10_13) (chainS500k9h10_20)

private theorem coverS500k9h10 : Covers true policyS500k9h10 9 10 :=
  ChainAt.cons partS500k9h10_0 (ChainAt.cons partS500k9h10_1 (ChainAt.cons partS500k9h10_2 (ChainAt.cons partS500k9h10_3 (ChainAt.cons partS500k9h10_4 (ChainAt.cons partS500k9h10_5 (ChainAt.cons partS500k9h10_6 (ChainAt.cons partS500k9h10_7 (ChainAt.cons partS500k9h10_8 (ChainAt.cons partS500k9h10_9 (ChainAt.cons partS500k9h10_10 (ChainAt.cons partS500k9h10_11 (chainS500k9h10_12))))))))))))

theorem rangeS500k9h10 : Section true 500 574 9 10 :=
  section_of (N:=500) (M:=574) (k:=9) (H:=10) (p:=9530) (u:=91861) (P:=18657) coverS500k9h10 tollS500k9h10 gainS500k9h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.RidgeCheck
