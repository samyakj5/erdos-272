module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k19h19 : Mid.Policy := ⟨800, 849, 3, 2, 8647, 99061, false⟩

private theorem gainS800k19h19 : WorstPoint.Gram.checkGain true 19 49558 800 50 = true := by
  decide +kernel

private theorem tollS800k19h19 : WorstPoint.hitToll policyS800k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k19h19_0 : entry true policyS800k19h19 19 19 254000 131886 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_1 : entry true policyS800k19h19 19 19 131886 109643 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_2 : entry true policyS800k19h19 19 19 109643 89035 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_3 : entry true policyS800k19h19 19 19 89035 77044 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_4 : entry true policyS800k19h19 19 19 77044 69884 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_5 : entry true policyS800k19h19 19 19 69884 65689 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_6 : entry true policyS800k19h19 19 19 65689 63238 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_7 : entry true policyS800k19h19 19 19 63238 61496 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_8 : entry true policyS800k19h19 19 19 61496 60494 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_9 : entry true policyS800k19h19 19 19 60494 59872 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_11 : entry true policyS800k19h19 19 19 59872 56246 5 1999 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_12 : entry true policyS800k19h19 19 19 56246 54525 5 1999 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_13 : entry true policyS800k19h19 19 19 54525 53626 5 1999 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_14 : entry true policyS800k19h19 19 19 53626 52769 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_15 : entry true policyS800k19h19 19 19 52769 51494 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_16 : entry true policyS800k19h19 19 19 51494 49564 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_17 : entry true policyS800k19h19 19 19 49564 46486 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_18 : entry true policyS800k19h19 19 19 46486 41639 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_19 : entry true policyS800k19h19 19 19 41639 33685 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_20 : entry true policyS800k19h19 19 19 33685 20132 5 1000 0 63964 = true := by
  decide +kernel

private theorem partS800k19h19_21 : entry true policyS800k19h19 19 19 20132 0 3 1000 0 63964 = true := by
  decide +kernel

private theorem chainS800k19h19_13 : ChainAt true policyS800k19h19 19 19 54525 0 63964 :=
  ChainAt.cons partS800k19h19_13 (ChainAt.cons partS800k19h19_14 (ChainAt.cons partS800k19h19_15 (ChainAt.cons partS800k19h19_16 (ChainAt.cons partS800k19h19_17 (ChainAt.cons partS800k19h19_18 (ChainAt.cons partS800k19h19_19 (ChainAt.cons partS800k19h19_20 (ChainAt.endAt partS800k19h19_21))))))))

private theorem partS800k19h19_22 : entry true policyS800k19h19 19 19 59872 58158 5 1999 63964 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_23 : entry true policyS800k19h19 19 19 58158 57030 5 1999 63964 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_24 : entry true policyS800k19h19 19 19 57030 56275 5 1999 63964 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_25 : entry true policyS800k19h19 19 19 56275 55807 5 1999 63964 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_27 : entry true policyS800k19h19 19 19 55807 54089 5 1999 63964 91309 = true := by
  decide +kernel

private theorem partS800k19h19_28 : entry true policyS800k19h19 19 19 54089 53037 5 1999 63964 91309 = true := by
  decide +kernel

private theorem partS800k19h19_29 : entry true policyS800k19h19 19 19 53037 51572 5 1000 63964 91309 = true := by
  decide +kernel

private theorem partS800k19h19_30 : entry true policyS800k19h19 19 19 51572 49209 5 1000 63964 91309 = true := by
  decide +kernel

private theorem partS800k19h19_31 : entry true policyS800k19h19 19 19 49209 45253 5 1000 63964 91309 = true := by
  decide +kernel

private theorem partS800k19h19_32 : entry true policyS800k19h19 19 19 45253 38466 5 1000 63964 91309 = true := by
  decide +kernel

private theorem partS800k19h19_33 : entry true policyS800k19h19 19 19 38466 25627 5 1000 63964 91309 = true := by
  decide +kernel

private theorem chainS800k19h19_34 : ChainAt true policyS800k19h19 19 19 25627 63964 91309 :=
  ChainAt.close (by decide +kernel : min 91309 (Maple.exteriorCost 25627) < 63964)

private theorem partS800k19h19_35 : entry true policyS800k19h19 19 19 55807 53462 5 1999 91309 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_36 : entry true policyS800k19h19 19 19 53462 51077 5 1000 91309 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_37 : entry true policyS800k19h19 19 19 51077 46623 5 1000 91309 1000000 = true := by
  decide +kernel

private theorem partS800k19h19_38 : entry true policyS800k19h19 19 19 46623 37351 5 1000 91309 1000000 = true := by
  decide +kernel

private theorem chainS800k19h19_39 : ChainAt true policyS800k19h19 19 19 37351 91309 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37351) < 91309)

private theorem chainS800k19h19_26 : ChainAt true policyS800k19h19 19 19 55807 63964 1000000 :=
  ChainAt.split (mid:=91309) (ChainAt.cons partS800k19h19_27 (ChainAt.cons partS800k19h19_28 (ChainAt.cons partS800k19h19_29 (ChainAt.cons partS800k19h19_30 (ChainAt.cons partS800k19h19_31 (ChainAt.cons partS800k19h19_32 (ChainAt.cons partS800k19h19_33 (chainS800k19h19_34)))))))) (ChainAt.cons partS800k19h19_35 (ChainAt.cons partS800k19h19_36 (ChainAt.cons partS800k19h19_37 (ChainAt.cons partS800k19h19_38 (chainS800k19h19_39)))))

private theorem chainS800k19h19_24 : ChainAt true policyS800k19h19 19 19 57030 63964 1000000 :=
  ChainAt.cons partS800k19h19_24 (ChainAt.cons partS800k19h19_25 (chainS800k19h19_26))

private theorem chainS800k19h19_10 : ChainAt true policyS800k19h19 19 19 59872 0 1000000 :=
  ChainAt.split (mid:=63964) (ChainAt.cons partS800k19h19_11 (ChainAt.cons partS800k19h19_12 (chainS800k19h19_13))) (ChainAt.cons partS800k19h19_22 (ChainAt.cons partS800k19h19_23 (chainS800k19h19_24)))

private theorem coverS800k19h19 : Covers true policyS800k19h19 19 19 :=
  ChainAt.cons partS800k19h19_0 (ChainAt.cons partS800k19h19_1 (ChainAt.cons partS800k19h19_2 (ChainAt.cons partS800k19h19_3 (ChainAt.cons partS800k19h19_4 (ChainAt.cons partS800k19h19_5 (ChainAt.cons partS800k19h19_6 (ChainAt.cons partS800k19h19_7 (ChainAt.cons partS800k19h19_8 (ChainAt.cons partS800k19h19_9 (chainS800k19h19_10))))))))))

theorem rangeS800k19h19 : Section true 800 849 19 19 :=
  section_of (p:=8647) (u:=99061) (P:=49558) coverS800k19h19 tollS800k19h19 gainS800k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
