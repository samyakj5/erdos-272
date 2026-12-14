module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k20h20 : Mid.Policy := ⟨800, 849, 3, 2, 9012, 99888, false⟩

private theorem gainS800k20h20 : WorstPoint.Gram.checkGain true 20 52364 800 50 = true := by
  decide +kernel

private theorem tollS800k20h20 : WorstPoint.hitToll policyS800k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k20h20_0 : entry true policyS800k20h20 20 20 254000 133959 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_1 : entry true policyS800k20h20 20 20 133959 113474 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_2 : entry true policyS800k20h20 20 20 113474 95005 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_3 : entry true policyS800k20h20 20 20 95005 84700 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_4 : entry true policyS800k20h20 20 20 84700 79016 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_5 : entry true policyS800k20h20 20 20 79016 75845 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_6 : entry true policyS800k20h20 20 20 75845 74255 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_7 : entry true policyS800k20h20 20 20 74255 73378 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_8 : entry true policyS800k20h20 20 20 73378 72833 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_10 : entry true policyS800k20h20 20 20 72833 68594 5 1999 0 79088 = true := by
  decide +kernel

private theorem partS800k20h20_11 : entry true policyS800k20h20 20 20 68594 64062 5 1000 0 79088 = true := by
  decide +kernel

private theorem partS800k20h20_12 : entry true policyS800k20h20 20 20 64062 57828 5 1000 0 79088 = true := by
  decide +kernel

private theorem partS800k20h20_13 : entry true policyS800k20h20 20 20 57828 49192 5 1000 0 79088 = true := by
  decide +kernel

private theorem partS800k20h20_14 : entry true policyS800k20h20 20 20 49192 36757 5 1000 0 79088 = true := by
  decide +kernel

private theorem partS800k20h20_15 : entry true policyS800k20h20 20 20 36757 17488 5 1000 0 79088 = true := by
  decide +kernel

private theorem partS800k20h20_16 : entry true policyS800k20h20 20 20 17488 0 2 1000 0 79088 = true := by
  decide +kernel

private theorem chainS800k20h20_13 : ChainAt true policyS800k20h20 20 20 57828 0 79088 :=
  ChainAt.cons partS800k20h20_13 (ChainAt.cons partS800k20h20_14 (ChainAt.cons partS800k20h20_15 (ChainAt.endAt partS800k20h20_16)))

private theorem partS800k20h20_17 : entry true policyS800k20h20 20 20 72833 71218 5 1999 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_18 : entry true policyS800k20h20 20 20 71218 70022 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_19 : entry true policyS800k20h20 20 20 70022 68218 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_20 : entry true policyS800k20h20 20 20 68218 65365 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_21 : entry true policyS800k20h20 20 20 65365 61075 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_22 : entry true policyS800k20h20 20 20 61075 54385 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_23 : entry true policyS800k20h20 20 20 54385 43682 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem partS800k20h20_24 : entry true policyS800k20h20 20 20 43682 24753 5 1000 79088 1000000 = true := by
  decide +kernel

private theorem chainS800k20h20_25 : ChainAt true policyS800k20h20 20 20 24753 79088 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24753) < 79088)

private theorem chainS800k20h20_20 : ChainAt true policyS800k20h20 20 20 68218 79088 1000000 :=
  ChainAt.cons partS800k20h20_20 (ChainAt.cons partS800k20h20_21 (ChainAt.cons partS800k20h20_22 (ChainAt.cons partS800k20h20_23 (ChainAt.cons partS800k20h20_24 (chainS800k20h20_25)))))

private theorem chainS800k20h20_9 : ChainAt true policyS800k20h20 20 20 72833 0 1000000 :=
  ChainAt.split (mid:=79088) (ChainAt.cons partS800k20h20_10 (ChainAt.cons partS800k20h20_11 (ChainAt.cons partS800k20h20_12 (chainS800k20h20_13)))) (ChainAt.cons partS800k20h20_17 (ChainAt.cons partS800k20h20_18 (ChainAt.cons partS800k20h20_19 (chainS800k20h20_20))))

private theorem coverS800k20h20 : Covers true policyS800k20h20 20 20 :=
  ChainAt.cons partS800k20h20_0 (ChainAt.cons partS800k20h20_1 (ChainAt.cons partS800k20h20_2 (ChainAt.cons partS800k20h20_3 (ChainAt.cons partS800k20h20_4 (ChainAt.cons partS800k20h20_5 (ChainAt.cons partS800k20h20_6 (ChainAt.cons partS800k20h20_7 (ChainAt.cons partS800k20h20_8 (chainS800k20h20_9)))))))))

theorem rangeS800k20h20 : Section true 800 849 20 20 :=
  section_of (p:=9012) (u:=99888) (P:=52364) coverS800k20h20 tollS800k20h20 gainS800k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
