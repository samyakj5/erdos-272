module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 590 to 603, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS590k17h17 : Mid.Policy := ⟨590, 603, 8, 5, 10273, 101373, false⟩

private theorem gainS590k17h17 : WorstPoint.Gram.checkGain true 17 42282 590 14 = true := by
  decide +kernel

private theorem tollS590k17h17 : WorstPoint.crestToll policyS590k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS590k17h17_0 : entry true policyS590k17h17 17 17 254000 158407 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_1 : entry true policyS590k17h17 17 17 158407 138652 4 1595527 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_2 : entry true policyS590k17h17 17 17 138652 128772 4 1492953 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_3 : entry true policyS590k17h17 17 17 128772 123780 4 1438905 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_4 : entry true policyS590k17h17 17 17 123780 116133 4 1410807 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_5 : entry true policyS590k17h17 17 17 116133 110028 4 1366643 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_6 : entry true policyS590k17h17 17 17 110028 105939 4 1330331 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_7 : entry true policyS590k17h17 17 17 105939 103401 4 1305443 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_8 : entry true policyS590k17h17 17 17 103401 101647 4 1289753 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_9 : entry true policyS590k17h17 17 17 101647 100603 4 1278797 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_10 : entry true policyS590k17h17 17 17 100603 100038 4 1272231 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_11 : entry true policyS590k17h17 17 17 100038 99668 4 1268663 0 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_13 : entry true policyS590k17h17 17 17 99668 93349 5 1266321 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_14 : entry true policyS590k17h17 17 17 93349 89384 5 1225635 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_15 : entry true policyS590k17h17 17 17 89384 86995 5 1199399 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_16 : entry true policyS590k17h17 17 17 86995 85496 5 1183309 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_17 : entry true policyS590k17h17 17 17 85496 84665 5 1173099 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_18 : entry true policyS590k17h17 17 17 84665 84205 5 1167403 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_19 : entry true policyS590k17h17 17 17 84205 83772 5 1164235 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_20 : entry true policyS590k17h17 17 17 83772 83539 5 1161247 0 112274 = true := by
  decide +kernel

private theorem partS590k17h17_22 : entry true policyS590k17h17 17 17 83539 80017 5 1159637 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_23 : entry true policyS590k17h17 17 17 80017 77799 5 1135003 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_24 : entry true policyS590k17h17 17 17 77799 75334 4 748327867536 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_25 : entry true policyS590k17h17 17 17 75334 72024 4 758635860026 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_26 : entry true policyS590k17h17 17 17 72024 67674 4 772563849564 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_27 : entry true policyS590k17h17 17 17 67674 61962 4 791027835106 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_28 : entry true policyS590k17h17 17 17 61962 54445 4 815549814746 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_29 : entry true policyS590k17h17 17 17 54445 44343 4 936850 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_30 : entry true policyS590k17h17 17 17 44343 27767 4 845822 0 56137 = true := by
  decide +kernel

private theorem partS590k17h17_31 : entry true policyS590k17h17 17 17 27767 0 4 670048 0 56137 = true := by
  decide +kernel

private theorem chainS590k17h17_27 : ChainAt true policyS590k17h17 17 17 67674 0 56137 :=
  ChainAt.cons partS590k17h17_27 (ChainAt.cons partS590k17h17_28 (ChainAt.cons partS590k17h17_29 (ChainAt.cons partS590k17h17_30 (ChainAt.endAt partS590k17h17_31))))

private theorem partS590k17h17_32 : entry true policyS590k17h17 17 17 83539 80681 5 1064539 56137 112274 = true := by
  decide +kernel

private theorem partS590k17h17_33 : entry true policyS590k17h17 17 17 80681 78608 5 1040127 56137 112274 = true := by
  decide +kernel

private theorem partS590k17h17_34 : entry true policyS590k17h17 17 17 78608 77272 5 1022007 56137 112274 = true := by
  decide +kernel

private theorem partS590k17h17_35 : entry true policyS590k17h17 17 17 77272 76392 5 1010135 56137 112274 = true := by
  decide +kernel

private theorem partS590k17h17_36 : entry true policyS590k17h17 17 17 76392 75834 5 1002229 56137 112274 = true := by
  decide +kernel

private theorem partS590k17h17_37 : entry true policyS590k17h17 17 17 75834 75479 5 997179 56137 112274 = true := by
  decide +kernel

private theorem partS590k17h17_39 : entry true policyS590k17h17 17 17 75479 71321 4 545827539776 56137 84205 = true := by
  decide +kernel

private theorem partS590k17h17_40 : entry true policyS590k17h17 17 17 71321 65684 4 562775517990 56137 84205 = true := by
  decide +kernel

private theorem partS590k17h17_41 : entry true policyS590k17h17 17 17 65684 58060 4 585989485644 56137 84205 = true := by
  decide +kernel

private theorem partS590k17h17_42 : entry true policyS590k17h17 17 17 58060 47655 4 617839435384 56137 84205 = true := by
  decide +kernel

private theorem partS590k17h17_43 : entry true policyS590k17h17 17 17 47655 32357 4 686740 56137 84205 = true := by
  decide +kernel

private theorem partS590k17h17_44 : entry true policyS590k17h17 17 17 32357 3256 4 400778 56137 84205 = true := by
  decide +kernel

private theorem chainS590k17h17_45 : ChainAt true policyS590k17h17 17 17 3256 56137 84205 :=
  ChainAt.close (by decide +kernel : min 84205 (Maple.exteriorCost 3256) < 56137)

private theorem partS590k17h17_46 : entry true policyS590k17h17 17 17 75479 72768 5 921845 84205 112274 = true := by
  decide +kernel

private theorem partS590k17h17_47 : entry true policyS590k17h17 17 17 72768 70021 4 452645344988 84205 112274 = true := by
  decide +kernel

private theorem partS590k17h17_48 : entry true policyS590k17h17 17 17 70021 66304 4 463721324886 84205 112274 = true := by
  decide +kernel

private theorem partS590k17h17_49 : entry true policyS590k17h17 17 17 66304 61145 4 478809295388 84205 112274 = true := by
  decide +kernel

private theorem partS590k17h17_50 : entry true policyS590k17h17 17 17 61145 54017 4 499945248962 84205 112274 = true := by
  decide +kernel

private theorem partS590k17h17_51 : entry true policyS590k17h17 17 17 54017 42447 4 639888 84205 112274 = true := by
  decide +kernel

private theorem partS590k17h17_52 : entry true policyS590k17h17 17 17 42447 17691 5 534964890934 84205 112274 = true := by
  decide +kernel

private theorem chainS590k17h17_53 : ChainAt true policyS590k17h17 17 17 17691 84205 112274 :=
  ChainAt.close (by decide +kernel : min 112274 (Maple.exteriorCost 17691) < 84205)

private theorem chainS590k17h17_38 : ChainAt true policyS590k17h17 17 17 75479 56137 112274 :=
  ChainAt.split (mid:=84205) (ChainAt.cons partS590k17h17_39 (ChainAt.cons partS590k17h17_40 (ChainAt.cons partS590k17h17_41 (ChainAt.cons partS590k17h17_42 (ChainAt.cons partS590k17h17_43 (ChainAt.cons partS590k17h17_44 (chainS590k17h17_45))))))) (ChainAt.cons partS590k17h17_46 (ChainAt.cons partS590k17h17_47 (ChainAt.cons partS590k17h17_48 (ChainAt.cons partS590k17h17_49 (ChainAt.cons partS590k17h17_50 (ChainAt.cons partS590k17h17_51 (ChainAt.cons partS590k17h17_52 (chainS590k17h17_53))))))))

private theorem chainS590k17h17_37 : ChainAt true policyS590k17h17 17 17 75834 56137 112274 :=
  ChainAt.cons partS590k17h17_37 (chainS590k17h17_38)

private theorem chainS590k17h17_21 : ChainAt true policyS590k17h17 17 17 83539 0 112274 :=
  ChainAt.split (mid:=56137) (ChainAt.cons partS590k17h17_22 (ChainAt.cons partS590k17h17_23 (ChainAt.cons partS590k17h17_24 (ChainAt.cons partS590k17h17_25 (ChainAt.cons partS590k17h17_26 (chainS590k17h17_27)))))) (ChainAt.cons partS590k17h17_32 (ChainAt.cons partS590k17h17_33 (ChainAt.cons partS590k17h17_34 (ChainAt.cons partS590k17h17_35 (ChainAt.cons partS590k17h17_36 (chainS590k17h17_37))))))

private theorem chainS590k17h17_13 : ChainAt true policyS590k17h17 17 17 99668 0 112274 :=
  ChainAt.cons partS590k17h17_13 (ChainAt.cons partS590k17h17_14 (ChainAt.cons partS590k17h17_15 (ChainAt.cons partS590k17h17_16 (ChainAt.cons partS590k17h17_17 (ChainAt.cons partS590k17h17_18 (ChainAt.cons partS590k17h17_19 (ChainAt.cons partS590k17h17_20 (chainS590k17h17_21))))))))

private theorem partS590k17h17_54 : entry true policyS590k17h17 17 17 99668 94316 5 1092305 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_55 : entry true policyS590k17h17 17 17 94316 89610 5 1041255 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_56 : entry true policyS590k17h17 17 17 89610 85456 5 993559 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_57 : entry true policyS590k17h17 17 17 85456 81829 5 948841 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_58 : entry true policyS590k17h17 17 17 81829 78373 5 907393 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_59 : entry true policyS590k17h17 17 17 78373 75209 5 865397 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_60 : entry true policyS590k17h17 17 17 75209 72093 5 824361 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_61 : entry true policyS590k17h17 17 17 72093 69024 5 780977 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_62 : entry true policyS590k17h17 17 17 69024 65823 5 734631 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_63 : entry true policyS590k17h17 17 17 65823 61053 4 681268 112274 1000000 = true := by
  decide +kernel

private theorem partS590k17h17_64 : entry true policyS590k17h17 17 17 61053 51506 5 355444942776 112274 1000000 = true := by
  decide +kernel

private theorem chainS590k17h17_65 : ChainAt true policyS590k17h17 17 17 51506 112274 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 51506) < 112274)

private theorem chainS590k17h17_54 : ChainAt true policyS590k17h17 17 17 99668 112274 1000000 :=
  ChainAt.cons partS590k17h17_54 (ChainAt.cons partS590k17h17_55 (ChainAt.cons partS590k17h17_56 (ChainAt.cons partS590k17h17_57 (ChainAt.cons partS590k17h17_58 (ChainAt.cons partS590k17h17_59 (ChainAt.cons partS590k17h17_60 (ChainAt.cons partS590k17h17_61 (ChainAt.cons partS590k17h17_62 (ChainAt.cons partS590k17h17_63 (ChainAt.cons partS590k17h17_64 (chainS590k17h17_65)))))))))))

private theorem chainS590k17h17_12 : ChainAt true policyS590k17h17 17 17 99668 0 1000000 :=
  ChainAt.split (mid:=112274) (chainS590k17h17_13) (chainS590k17h17_54)

private theorem coverS590k17h17 : Covers true policyS590k17h17 17 17 :=
  ChainAt.cons partS590k17h17_0 (ChainAt.cons partS590k17h17_1 (ChainAt.cons partS590k17h17_2 (ChainAt.cons partS590k17h17_3 (ChainAt.cons partS590k17h17_4 (ChainAt.cons partS590k17h17_5 (ChainAt.cons partS590k17h17_6 (ChainAt.cons partS590k17h17_7 (ChainAt.cons partS590k17h17_8 (ChainAt.cons partS590k17h17_9 (ChainAt.cons partS590k17h17_10 (ChainAt.cons partS590k17h17_11 (chainS590k17h17_12))))))))))))

theorem rangeS590k17h17 : Section true 590 603 17 17 :=
  section_of (p:=10273) (u:=101373) (P:=42282) coverS590k17h17 tollS590k17h17 gainS590k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
