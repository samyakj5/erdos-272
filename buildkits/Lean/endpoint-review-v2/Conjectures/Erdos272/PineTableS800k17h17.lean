module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k17h17 : Mid.Policy := ⟨800, 849, 3, 2, 8060, 97395, false⟩

private theorem gainS800k17h17 : WorstPoint.Gram.checkGain true 17 43900 800 50 = true := by
  decide +kernel

private theorem tollS800k17h17 : WorstPoint.hitToll policyS800k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k17h17_0 : entry true policyS800k17h17 17 17 254000 124077 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_1 : entry true policyS800k17h17 17 17 124077 92175 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_2 : entry true policyS800k17h17 17 17 92175 70732 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_3 : entry true policyS800k17h17 17 17 70732 58762 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_4 : entry true policyS800k17h17 17 17 58762 51533 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_5 : entry true policyS800k17h17 17 17 51533 46251 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_6 : entry true policyS800k17h17 17 17 46251 42337 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_7 : entry true policyS800k17h17 17 17 42337 39361 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_8 : entry true policyS800k17h17 17 17 39361 37058 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_9 : entry true policyS800k17h17 17 17 37058 35372 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_10 : entry true policyS800k17h17 17 17 35372 33962 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_11 : entry true policyS800k17h17 17 17 33962 32932 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_12 : entry true policyS800k17h17 17 17 32932 32197 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_13 : entry true policyS800k17h17 17 17 32197 31631 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_14 : entry true policyS800k17h17 17 17 31631 30998 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_15 : entry true policyS800k17h17 17 17 30998 30476 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_16 : entry true policyS800k17h17 17 17 30476 29991 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_18 : entry true policyS800k17h17 17 17 29991 27798 5 1999 0 30949 = true := by
  decide +kernel

private theorem partS800k17h17_19 : entry true policyS800k17h17 17 17 27798 24981 4 1000 0 30949 = true := by
  decide +kernel

private theorem partS800k17h17_20 : entry true policyS800k17h17 17 17 24981 17879 4 1000 0 30949 = true := by
  decide +kernel

private theorem partS800k17h17_21 : entry true policyS800k17h17 17 17 17879 0 4 1000 0 30949 = true := by
  decide +kernel

private theorem partS800k17h17_22 : entry true policyS800k17h17 17 17 29991 28096 5 1999 30949 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_23 : entry true policyS800k17h17 17 17 28096 25954 4 1000 30949 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_24 : entry true policyS800k17h17 17 17 25954 21023 4 1000 30949 1000000 = true := by
  decide +kernel

private theorem partS800k17h17_25 : entry true policyS800k17h17 17 17 21023 7490 4 1000 30949 1000000 = true := by
  decide +kernel

private theorem chainS800k17h17_26 : ChainAt true policyS800k17h17 17 17 7490 30949 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 7490) < 30949)

private theorem chainS800k17h17_17 : ChainAt true policyS800k17h17 17 17 29991 0 1000000 :=
  ChainAt.split (mid:=30949) (ChainAt.cons partS800k17h17_18 (ChainAt.cons partS800k17h17_19 (ChainAt.cons partS800k17h17_20 (ChainAt.endAt partS800k17h17_21)))) (ChainAt.cons partS800k17h17_22 (ChainAt.cons partS800k17h17_23 (ChainAt.cons partS800k17h17_24 (ChainAt.cons partS800k17h17_25 (chainS800k17h17_26)))))

private theorem chainS800k17h17_13 : ChainAt true policyS800k17h17 17 17 32197 0 1000000 :=
  ChainAt.cons partS800k17h17_13 (ChainAt.cons partS800k17h17_14 (ChainAt.cons partS800k17h17_15 (ChainAt.cons partS800k17h17_16 (chainS800k17h17_17))))

private theorem coverS800k17h17 : Covers true policyS800k17h17 17 17 :=
  ChainAt.cons partS800k17h17_0 (ChainAt.cons partS800k17h17_1 (ChainAt.cons partS800k17h17_2 (ChainAt.cons partS800k17h17_3 (ChainAt.cons partS800k17h17_4 (ChainAt.cons partS800k17h17_5 (ChainAt.cons partS800k17h17_6 (ChainAt.cons partS800k17h17_7 (ChainAt.cons partS800k17h17_8 (ChainAt.cons partS800k17h17_9 (ChainAt.cons partS800k17h17_10 (ChainAt.cons partS800k17h17_11 (ChainAt.cons partS800k17h17_12 (chainS800k17h17_13)))))))))))))

theorem rangeS800k17h17 : Section true 800 849 17 17 :=
  section_of (p:=8060) (u:=97395) (P:=43900) coverS800k17h17 tollS800k17h17 gainS800k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
