module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k17h17 : Mid.Policy := ⟨740, 799, 8, 5, 8767, 98015, false⟩

private theorem gainS740k17h17 : WorstPoint.Gram.checkGain true 17 43601 740 60 = true := by
  decide +kernel

private theorem tollS740k17h17 : WorstPoint.hitToll policyS740k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k17h17_0 : entry true policyS740k17h17 17 17 254000 135639 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_1 : entry true policyS740k17h17 17 17 135639 111581 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_2 : entry true policyS740k17h17 17 17 111581 92014 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_3 : entry true policyS740k17h17 17 17 92014 81034 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_4 : entry true policyS740k17h17 17 17 81034 71728 4 1238137 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_5 : entry true policyS740k17h17 17 17 71728 65020 4 1089351 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_6 : entry true policyS740k17h17 17 17 65020 60338 4 1024029 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_7 : entry true policyS740k17h17 17 17 60338 57152 4 985353 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_8 : entry true policyS740k17h17 17 17 57152 54983 4 959061 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_9 : entry true policyS740k17h17 17 17 54983 53541 4 940741 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_10 : entry true policyS740k17h17 17 17 53541 52342 5 928359 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_11 : entry true policyS740k17h17 17 17 52342 51249 5 917937 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_12 : entry true policyS740k17h17 17 17 51249 50294 5 908331 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_13 : entry true policyS740k17h17 17 17 50294 49474 5 899855 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_14 : entry true policyS740k17h17 17 17 49474 48699 5 892513 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_15 : entry true policyS740k17h17 17 17 48699 48007 5 885515 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_16 : entry true policyS740k17h17 17 17 48007 47349 5 879221 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_17 : entry true policyS740k17h17 17 17 47349 46773 5 873195 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_18 : entry true policyS740k17h17 17 17 46773 46281 5 867885 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_19 : entry true policyS740k17h17 17 17 46281 45827 5 863323 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_20 : entry true policyS740k17h17 17 17 45827 45298 5 859091 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_21 : entry true policyS740k17h17 17 17 45298 44844 5 854135 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_22 : entry true policyS740k17h17 17 17 44844 44428 5 849859 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_23 : entry true policyS740k17h17 17 17 44428 44068 5 845921 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_24 : entry true policyS740k17h17 17 17 44068 43756 5 842497 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_25 : entry true policyS740k17h17 17 17 43756 43454 5 839519 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_26 : entry true policyS740k17h17 17 17 43454 43201 5 836627 0 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_28 : entry true policyS740k17h17 17 17 43201 40294 5 834197 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_29 : entry true policyS740k17h17 17 17 40294 37917 5 805737 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_30 : entry true policyS740k17h17 17 17 37917 35992 5 781693 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_31 : entry true policyS740k17h17 17 17 35992 34265 5 761665 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_32 : entry true policyS740k17h17 17 17 34265 31517 4 743234 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_33 : entry true policyS740k17h17 17 17 31517 25408 4 712922 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_34 : entry true policyS740k17h17 17 17 25408 11839 4 640396 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_35 : entry true policyS740k17h17 17 17 11839 0 2 438030 0 45249 = true := by
  decide +kernel

private theorem partS740k17h17_36 : entry true policyS740k17h17 17 17 43201 41323 5 834197 45249 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_37 : entry true policyS740k17h17 17 17 41323 39336 5 815925 45249 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_38 : entry true policyS740k17h17 17 17 39336 37318 5 796135 45249 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_39 : entry true policyS740k17h17 17 17 37318 35084 5 775517 45249 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_40 : entry true policyS740k17h17 17 17 35084 32722 5 752031 45249 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_41 : entry true policyS740k17h17 17 17 32722 27537 4 726370 45249 1000000 = true := by
  decide +kernel

private theorem partS740k17h17_42 : entry true policyS740k17h17 17 17 27537 14941 4 666572 45249 1000000 = true := by
  decide +kernel

private theorem chainS740k17h17_43 : ChainAt true policyS740k17h17 17 17 14941 45249 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 14941) < 45249)

private theorem chainS740k17h17_27 : ChainAt true policyS740k17h17 17 17 43201 0 1000000 :=
  ChainAt.split (mid:=45249) (ChainAt.cons partS740k17h17_28 (ChainAt.cons partS740k17h17_29 (ChainAt.cons partS740k17h17_30 (ChainAt.cons partS740k17h17_31 (ChainAt.cons partS740k17h17_32 (ChainAt.cons partS740k17h17_33 (ChainAt.cons partS740k17h17_34 (ChainAt.endAt partS740k17h17_35)))))))) (ChainAt.cons partS740k17h17_36 (ChainAt.cons partS740k17h17_37 (ChainAt.cons partS740k17h17_38 (ChainAt.cons partS740k17h17_39 (ChainAt.cons partS740k17h17_40 (ChainAt.cons partS740k17h17_41 (ChainAt.cons partS740k17h17_42 (chainS740k17h17_43))))))))

private theorem chainS740k17h17_13 : ChainAt true policyS740k17h17 17 17 50294 0 1000000 :=
  ChainAt.cons partS740k17h17_13 (ChainAt.cons partS740k17h17_14 (ChainAt.cons partS740k17h17_15 (ChainAt.cons partS740k17h17_16 (ChainAt.cons partS740k17h17_17 (ChainAt.cons partS740k17h17_18 (ChainAt.cons partS740k17h17_19 (ChainAt.cons partS740k17h17_20 (ChainAt.cons partS740k17h17_21 (ChainAt.cons partS740k17h17_22 (ChainAt.cons partS740k17h17_23 (ChainAt.cons partS740k17h17_24 (ChainAt.cons partS740k17h17_25 (ChainAt.cons partS740k17h17_26 (chainS740k17h17_27))))))))))))))

private theorem coverS740k17h17 : Covers true policyS740k17h17 17 17 :=
  ChainAt.cons partS740k17h17_0 (ChainAt.cons partS740k17h17_1 (ChainAt.cons partS740k17h17_2 (ChainAt.cons partS740k17h17_3 (ChainAt.cons partS740k17h17_4 (ChainAt.cons partS740k17h17_5 (ChainAt.cons partS740k17h17_6 (ChainAt.cons partS740k17h17_7 (ChainAt.cons partS740k17h17_8 (ChainAt.cons partS740k17h17_9 (ChainAt.cons partS740k17h17_10 (ChainAt.cons partS740k17h17_11 (ChainAt.cons partS740k17h17_12 (chainS740k17h17_13)))))))))))))

theorem rangeS740k17h17 : Section true 740 799 17 17 :=
  section_of (p:=8767) (u:=98015) (P:=43601) coverS740k17h17 tollS740k17h17 gainS740k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
