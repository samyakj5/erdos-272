module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k21h21 : Mid.Policy := ⟨740, 799, 8, 5, 9943, 101507, false⟩

private theorem gainS740k21h21 : WorstPoint.Gram.checkGain true 21 54763 740 60 = true := by
  decide +kernel

private theorem tollS740k21h21 : WorstPoint.hitToll policyS740k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k21h21_0 : entry true policyS740k21h21 21 21 254000 152216 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_1 : entry true policyS740k21h21 21 21 152216 136390 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_2 : entry true policyS740k21h21 21 21 136390 130374 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_3 : entry true policyS740k21h21 21 21 130374 128187 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_4 : entry true policyS740k21h21 21 21 128187 127454 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_5 : entry true policyS740k21h21 21 21 127454 127092 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_7 : entry true policyS740k21h21 21 21 127092 118544 5 1999 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_8 : entry true policyS740k21h21 21 21 118544 110246 5 1999 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_9 : entry true policyS740k21h21 21 21 110246 105977 6 1999 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_10 : entry true policyS740k21h21 21 21 105977 102417 5 1000 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_11 : entry true policyS740k21h21 21 21 102417 98058 5 1000 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_12 : entry true policyS740k21h21 21 21 98058 92903 5 1000 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_13 : entry true policyS740k21h21 21 21 92903 86326 5 1000 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_14 : entry true policyS740k21h21 21 21 86326 78380 5 1000 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_15 : entry true policyS740k21h21 21 21 78380 66110 5 1179894 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_16 : entry true policyS740k21h21 21 21 66110 49293 5 1033664 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_17 : entry true policyS740k21h21 21 21 49293 24052 5 890882 0 149418 = true := by
  decide +kernel

private theorem partS740k21h21_18 : entry true policyS740k21h21 21 21 24052 0 3 623150 0 149418 = true := by
  decide +kernel

private theorem chainS740k21h21_13 : ChainAt true policyS740k21h21 21 21 92903 0 149418 :=
  ChainAt.cons partS740k21h21_13 (ChainAt.cons partS740k21h21_14 (ChainAt.cons partS740k21h21_15 (ChainAt.cons partS740k21h21_16 (ChainAt.cons partS740k21h21_17 (ChainAt.endAt partS740k21h21_18)))))

private theorem partS740k21h21_19 : entry true policyS740k21h21 21 21 127092 118389 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_20 : entry true policyS740k21h21 21 21 118389 113952 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_21 : entry true policyS740k21h21 21 21 113952 111638 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_22 : entry true policyS740k21h21 21 21 111638 110287 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_23 : entry true policyS740k21h21 21 21 110287 109344 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_24 : entry true policyS740k21h21 21 21 109344 108872 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_25 : entry true policyS740k21h21 21 21 108872 108638 5 1999 149418 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_27 : entry true policyS740k21h21 21 21 108638 106092 6 1999 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_28 : entry true policyS740k21h21 21 21 106092 103280 5 1000 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_29 : entry true policyS740k21h21 21 21 103280 99652 5 1000 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_30 : entry true policyS740k21h21 21 21 99652 95243 5 1000 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_31 : entry true policyS740k21h21 21 21 95243 89574 5 1000 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_32 : entry true policyS740k21h21 21 21 89574 82120 5 1000 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_33 : entry true policyS740k21h21 21 21 82120 69498 5 1278136 149418 198728 = true := by
  decide +kernel

private theorem partS740k21h21_34 : entry true policyS740k21h21 21 21 69498 47359 5 1065840 149418 198728 = true := by
  decide +kernel

private theorem chainS740k21h21_35 : ChainAt true policyS740k21h21 21 21 47359 149418 198728 :=
  ChainAt.close (by decide +kernel : min 198728 (Maple.exteriorCost 47359) < 149418)

private theorem partS740k21h21_36 : entry true policyS740k21h21 21 21 108638 106438 6 1999 198728 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_37 : entry true policyS740k21h21 21 21 106438 103774 5 1000 198728 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_38 : entry true policyS740k21h21 21 21 103774 99808 5 1000 198728 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_39 : entry true policyS740k21h21 21 21 99808 94008 5 1000 198728 1000000 = true := by
  decide +kernel

private theorem partS740k21h21_40 : entry true policyS740k21h21 21 21 94008 84592 5 1000 198728 1000000 = true := by
  decide +kernel

private theorem chainS740k21h21_41 : ChainAt true policyS740k21h21 21 21 84592 198728 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 84592) < 198728)

private theorem chainS740k21h21_26 : ChainAt true policyS740k21h21 21 21 108638 149418 1000000 :=
  ChainAt.split (mid:=198728) (ChainAt.cons partS740k21h21_27 (ChainAt.cons partS740k21h21_28 (ChainAt.cons partS740k21h21_29 (ChainAt.cons partS740k21h21_30 (ChainAt.cons partS740k21h21_31 (ChainAt.cons partS740k21h21_32 (ChainAt.cons partS740k21h21_33 (ChainAt.cons partS740k21h21_34 (chainS740k21h21_35))))))))) (ChainAt.cons partS740k21h21_36 (ChainAt.cons partS740k21h21_37 (ChainAt.cons partS740k21h21_38 (ChainAt.cons partS740k21h21_39 (ChainAt.cons partS740k21h21_40 (chainS740k21h21_41))))))

private theorem chainS740k21h21_25 : ChainAt true policyS740k21h21 21 21 108872 149418 1000000 :=
  ChainAt.cons partS740k21h21_25 (chainS740k21h21_26)

private theorem chainS740k21h21_6 : ChainAt true policyS740k21h21 21 21 127092 0 1000000 :=
  ChainAt.split (mid:=149418) (ChainAt.cons partS740k21h21_7 (ChainAt.cons partS740k21h21_8 (ChainAt.cons partS740k21h21_9 (ChainAt.cons partS740k21h21_10 (ChainAt.cons partS740k21h21_11 (ChainAt.cons partS740k21h21_12 (chainS740k21h21_13))))))) (ChainAt.cons partS740k21h21_19 (ChainAt.cons partS740k21h21_20 (ChainAt.cons partS740k21h21_21 (ChainAt.cons partS740k21h21_22 (ChainAt.cons partS740k21h21_23 (ChainAt.cons partS740k21h21_24 (chainS740k21h21_25)))))))

private theorem coverS740k21h21 : Covers true policyS740k21h21 21 21 :=
  ChainAt.cons partS740k21h21_0 (ChainAt.cons partS740k21h21_1 (ChainAt.cons partS740k21h21_2 (ChainAt.cons partS740k21h21_3 (ChainAt.cons partS740k21h21_4 (ChainAt.cons partS740k21h21_5 (chainS740k21h21_6))))))

theorem rangeS740k21h21 : Section true 740 799 21 21 :=
  section_of (p:=9943) (u:=101507) (P:=54763) coverS740k21h21 tollS740k21h21 gainS740k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
