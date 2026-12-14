module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 715 to 739, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS715k17h17 : Mid.Policy := ⟨715, 739, 8, 5, 8911, 98864, false⟩

private theorem gainS715k17h17 : WorstPoint.Gram.checkGain true 17 43228 715 25 = true := by
  decide +kernel

private theorem tollS715k17h17 : WorstPoint.hitToll policyS715k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS715k17h17_0 : entry true policyS715k17h17 17 17 254000 133867 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_1 : entry true policyS715k17h17 17 17 133867 109128 4 1466715 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_2 : entry true policyS715k17h17 17 17 109128 89004 4 1324583 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_3 : entry true policyS715k17h17 17 17 89004 76891 4 1196543 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_4 : entry true policyS715k17h17 17 17 76891 69443 4 1112371 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_5 : entry true policyS715k17h17 17 17 69443 64570 4 1057283 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_6 : entry true policyS715k17h17 17 17 64570 61391 4 1019627 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_7 : entry true policyS715k17h17 17 17 61391 58949 5 994291 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_8 : entry true policyS715k17h17 17 17 58949 57195 5 974379 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_9 : entry true policyS715k17h17 17 17 57195 55883 5 959821 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_10 : entry true policyS715k17h17 17 17 55883 54726 5 948785 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_11 : entry true policyS715k17h17 17 17 54726 53846 5 938945 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_12 : entry true policyS715k17h17 17 17 53846 53191 5 931391 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_13 : entry true policyS715k17h17 17 17 53191 52585 5 925729 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_14 : entry true policyS715k17h17 17 17 52585 52082 5 920459 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_15 : entry true policyS715k17h17 17 17 52082 51630 5 916061 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_16 : entry true policyS715k17h17 17 17 51630 51199 5 912091 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_17 : entry true policyS715k17h17 17 17 51199 50815 5 908289 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_18 : entry true policyS715k17h17 17 17 50815 50513 5 904889 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_19 : entry true policyS715k17h17 17 17 50513 50263 5 902205 0 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_21 : entry true policyS715k17h17 17 17 50263 47062 5 899979 0 53081 = true := by
  decide +kernel

private theorem partS715k17h17_22 : entry true policyS715k17h17 17 17 47062 42769 4 870952 0 53081 = true := by
  decide +kernel

private theorem partS715k17h17_23 : entry true policyS715k17h17 17 17 42769 34580 4 830428 0 53081 = true := by
  decide +kernel

private theorem partS715k17h17_24 : entry true policyS715k17h17 17 17 34580 18352 4 747028 0 53081 = true := by
  decide +kernel

private theorem partS715k17h17_25 : entry true policyS715k17h17 17 17 18352 0 2 545080 0 53081 = true := by
  decide +kernel

private theorem partS715k17h17_26 : entry true policyS715k17h17 17 17 50263 47525 4 899978 53081 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_27 : entry true policyS715k17h17 17 17 47525 41996 4 875210 53081 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_28 : entry true policyS715k17h17 17 17 41996 30631 4 822918 53081 1000000 = true := by
  decide +kernel

private theorem partS715k17h17_29 : entry true policyS715k17h17 17 17 30631 5825 4 703270 53081 1000000 = true := by
  decide +kernel

private theorem chainS715k17h17_30 : ChainAt true policyS715k17h17 17 17 5825 53081 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 5825) < 53081)

private theorem chainS715k17h17_20 : ChainAt true policyS715k17h17 17 17 50263 0 1000000 :=
  ChainAt.split (mid:=53081) (ChainAt.cons partS715k17h17_21 (ChainAt.cons partS715k17h17_22 (ChainAt.cons partS715k17h17_23 (ChainAt.cons partS715k17h17_24 (ChainAt.endAt partS715k17h17_25))))) (ChainAt.cons partS715k17h17_26 (ChainAt.cons partS715k17h17_27 (ChainAt.cons partS715k17h17_28 (ChainAt.cons partS715k17h17_29 (chainS715k17h17_30)))))

private theorem chainS715k17h17_13 : ChainAt true policyS715k17h17 17 17 53191 0 1000000 :=
  ChainAt.cons partS715k17h17_13 (ChainAt.cons partS715k17h17_14 (ChainAt.cons partS715k17h17_15 (ChainAt.cons partS715k17h17_16 (ChainAt.cons partS715k17h17_17 (ChainAt.cons partS715k17h17_18 (ChainAt.cons partS715k17h17_19 (chainS715k17h17_20)))))))

private theorem coverS715k17h17 : Covers true policyS715k17h17 17 17 :=
  ChainAt.cons partS715k17h17_0 (ChainAt.cons partS715k17h17_1 (ChainAt.cons partS715k17h17_2 (ChainAt.cons partS715k17h17_3 (ChainAt.cons partS715k17h17_4 (ChainAt.cons partS715k17h17_5 (ChainAt.cons partS715k17h17_6 (ChainAt.cons partS715k17h17_7 (ChainAt.cons partS715k17h17_8 (ChainAt.cons partS715k17h17_9 (ChainAt.cons partS715k17h17_10 (ChainAt.cons partS715k17h17_11 (ChainAt.cons partS715k17h17_12 (chainS715k17h17_13)))))))))))))

theorem rangeS715k17h17 : Section true 715 739 17 17 :=
  section_of (p:=8911) (u:=98864) (P:=43228) coverS715k17h17 tollS715k17h17 gainS715k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
