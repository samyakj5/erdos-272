module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 603, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k19h19 : Mid.Policy := ⟨575, 603, 8, 5, 11550, 103539, false⟩

private theorem gainS575k19h19 : WorstPoint.Gram.checkGain true 19 47506 575 29 = true := by
  decide +kernel

private theorem tollS575k19h19 : WorstPoint.crestToll policyS575k19h19 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k19h19_0 : entry true policyS575k19h19 19 19 254000 176525 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_1 : entry true policyS575k19h19 19 19 176525 166201 5 1684107 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_2 : entry true policyS575k19h19 19 19 166201 161101 5 1634223 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_3 : entry true policyS575k19h19 19 19 161101 158602 5 1609007 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_4 : entry true policyS575k19h19 19 19 158602 157063 5 1596507 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_5 : entry true policyS575k19h19 19 19 157063 156362 5 1588759 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_6 : entry true policyS575k19h19 19 19 156362 156011 5 1585217 0 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_8 : entry true policyS575k19h19 19 19 156011 145890 5 1583441 0 193424 = true := by
  decide +kernel

private theorem partS575k19h19_9 : entry true policyS575k19h19 19 19 145890 142143 5 1531333 0 193424 = true := by
  decide +kernel

private theorem partS575k19h19_10 : entry true policyS575k19h19 19 19 142143 140640 5 1511587 0 193424 = true := by
  decide +kernel

private theorem partS575k19h19_11 : entry true policyS575k19h19 19 19 140640 140157 5 1503591 0 193424 = true := by
  decide +kernel

private theorem partS575k19h19_13 : entry true policyS575k19h19 19 19 140157 133185 5 1501013 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_14 : entry true policyS575k19h19 19 19 133185 126504 5 468319931610 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_15 : entry true policyS575k19h19 19 19 126504 119500 5 492769918976 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_16 : entry true policyS575k19h19 19 19 119500 108932 5 518699904960 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_17 : entry true policyS575k19h19 19 19 108932 96352 5 558425882128 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_18 : entry true policyS575k19h19 19 19 96352 82196 5 606715851850 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_19 : entry true policyS575k19h19 19 19 82196 66706 5 662445812748 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_20 : entry true policyS575k19h19 19 19 66706 47524 5 1036612 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_21 : entry true policyS575k19h19 19 19 47524 21942 4 875512 0 96712 = true := by
  decide +kernel

private theorem partS575k19h19_22 : entry true policyS575k19h19 19 19 21942 0 2 596024 0 96712 = true := by
  decide +kernel

private theorem chainS575k19h19_13 : ChainAt true policyS575k19h19 19 19 140157 0 96712 :=
  ChainAt.cons partS575k19h19_13 (ChainAt.cons partS575k19h19_14 (ChainAt.cons partS575k19h19_15 (ChainAt.cons partS575k19h19_16 (ChainAt.cons partS575k19h19_17 (ChainAt.cons partS575k19h19_18 (ChainAt.cons partS575k19h19_19 (ChainAt.cons partS575k19h19_20 (ChainAt.cons partS575k19h19_21 (ChainAt.endAt partS575k19h19_22)))))))))

private theorem partS575k19h19_23 : entry true policyS575k19h19 19 19 140157 133069 5 1424221 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_24 : entry true policyS575k19h19 19 19 133069 129205 5 1377115 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_25 : entry true policyS575k19h19 19 19 129205 125912 5 133225483848 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_26 : entry true policyS575k19h19 19 19 125912 122142 5 144833472390 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_27 : entry true policyS575k19h19 19 19 122142 118286 5 158193458752 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_28 : entry true policyS575k19h19 19 19 118286 114258 5 171943444188 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_29 : entry true policyS575k19h19 19 19 114258 109606 5 186395428242 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_30 : entry true policyS575k19h19 19 19 109606 104614 5 203205408808 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_31 : entry true policyS575k19h19 19 19 104614 98387 5 1165202 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_32 : entry true policyS575k19h19 19 19 98387 90406 5 1112308 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_33 : entry true policyS575k19h19 19 19 90406 80420 5 1039676 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_34 : entry true policyS575k19h19 19 19 80420 66274 5 938850 96712 193424 = true := by
  decide +kernel

private theorem partS575k19h19_35 : entry true policyS575k19h19 19 19 66274 44583 5 766234 96712 193424 = true := by
  decide +kernel

private theorem chainS575k19h19_36 : ChainAt true policyS575k19h19 19 19 44583 96712 193424 :=
  ChainAt.close (by decide +kernel : min 193424 (Maple.exteriorCost 44583) < 96712)

private theorem chainS575k19h19_23 : ChainAt true policyS575k19h19 19 19 140157 96712 193424 :=
  ChainAt.cons partS575k19h19_23 (ChainAt.cons partS575k19h19_24 (ChainAt.cons partS575k19h19_25 (ChainAt.cons partS575k19h19_26 (ChainAt.cons partS575k19h19_27 (ChainAt.cons partS575k19h19_28 (ChainAt.cons partS575k19h19_29 (ChainAt.cons partS575k19h19_30 (ChainAt.cons partS575k19h19_31 (ChainAt.cons partS575k19h19_32 (ChainAt.cons partS575k19h19_33 (ChainAt.cons partS575k19h19_34 (ChainAt.cons partS575k19h19_35 (chainS575k19h19_36)))))))))))))

private theorem chainS575k19h19_12 : ChainAt true policyS575k19h19 19 19 140157 0 193424 :=
  ChainAt.split (mid:=96712) (chainS575k19h19_13) (chainS575k19h19_23)

private theorem partS575k19h19_37 : entry true policyS575k19h19 19 19 156011 147800 5 1438423 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_38 : entry true policyS575k19h19 19 19 147800 141958 5 1373751 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_39 : entry true policyS575k19h19 19 19 141958 137781 5 1325019 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_40 : entry true policyS575k19h19 19 19 137781 134778 5 1288555 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_41 : entry true policyS575k19h19 19 19 134778 132391 5 1261399 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_42 : entry true policyS575k19h19 19 19 132391 130733 5 1239191 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_43 : entry true policyS575k19h19 19 19 130733 129419 5 1223419 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_44 : entry true policyS575k19h19 19 19 129419 128447 5 1210703 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_45 : entry true policyS575k19h19 19 19 128447 127752 5 1201169 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_46 : entry true policyS575k19h19 19 19 127752 127230 5 1194283 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_47 : entry true policyS575k19h19 19 19 127230 126836 5 1189071 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_48 : entry true policyS575k19h19 19 19 126836 126200 5 1185115 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_49 : entry true policyS575k19h19 19 19 126200 125709 5 1178687 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_50 : entry true policyS575k19h19 19 19 125709 125343 5 1173689 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_51 : entry true policyS575k19h19 19 19 125343 125084 5 1169941 193424 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_53 : entry true policyS575k19h19 19 19 125084 119535 5 1167278 193424 243278 = true := by
  decide +kernel

private theorem partS575k19h19_54 : entry true policyS575k19h19 19 19 119535 113134 5 1107868 193424 243278 = true := by
  decide +kernel

private theorem partS575k19h19_55 : entry true policyS575k19h19 19 19 113134 105419 5 1032546 193424 243278 = true := by
  decide +kernel

private theorem partS575k19h19_56 : entry true policyS575k19h19 19 19 105419 94710 5 927912 193424 243278 = true := by
  decide +kernel

private theorem partS575k19h19_57 : entry true policyS575k19h19 19 19 94710 75342 5 733316 193424 243278 = true := by
  decide +kernel

private theorem chainS575k19h19_58 : ChainAt true policyS575k19h19 19 19 75342 193424 243278 :=
  ChainAt.close (by decide +kernel : min 243278 (Maple.exteriorCost 75342) < 193424)

private theorem chainS575k19h19_56 : ChainAt true policyS575k19h19 19 19 105419 193424 243278 :=
  ChainAt.cons partS575k19h19_56 (ChainAt.cons partS575k19h19_57 (chainS575k19h19_58))

private theorem partS575k19h19_59 : entry true policyS575k19h19 19 19 125084 119079 5 1030304 243278 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_60 : entry true policyS575k19h19 19 19 119079 108719 5 932534 243278 1000000 = true := by
  decide +kernel

private theorem partS575k19h19_61 : entry true policyS575k19h19 19 19 108719 86824 5 663320 243278 1000000 = true := by
  decide +kernel

private theorem chainS575k19h19_62 : ChainAt true policyS575k19h19 19 19 86824 243278 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 86824) < 243278)

private theorem chainS575k19h19_52 : ChainAt true policyS575k19h19 19 19 125084 193424 1000000 :=
  ChainAt.split (mid:=243278) (ChainAt.cons partS575k19h19_53 (ChainAt.cons partS575k19h19_54 (ChainAt.cons partS575k19h19_55 (chainS575k19h19_56)))) (ChainAt.cons partS575k19h19_59 (ChainAt.cons partS575k19h19_60 (ChainAt.cons partS575k19h19_61 (chainS575k19h19_62))))

private theorem chainS575k19h19_42 : ChainAt true policyS575k19h19 19 19 132391 193424 1000000 :=
  ChainAt.cons partS575k19h19_42 (ChainAt.cons partS575k19h19_43 (ChainAt.cons partS575k19h19_44 (ChainAt.cons partS575k19h19_45 (ChainAt.cons partS575k19h19_46 (ChainAt.cons partS575k19h19_47 (ChainAt.cons partS575k19h19_48 (ChainAt.cons partS575k19h19_49 (ChainAt.cons partS575k19h19_50 (ChainAt.cons partS575k19h19_51 (chainS575k19h19_52))))))))))

private theorem chainS575k19h19_7 : ChainAt true policyS575k19h19 19 19 156011 0 1000000 :=
  ChainAt.split (mid:=193424) (ChainAt.cons partS575k19h19_8 (ChainAt.cons partS575k19h19_9 (ChainAt.cons partS575k19h19_10 (ChainAt.cons partS575k19h19_11 (chainS575k19h19_12))))) (ChainAt.cons partS575k19h19_37 (ChainAt.cons partS575k19h19_38 (ChainAt.cons partS575k19h19_39 (ChainAt.cons partS575k19h19_40 (ChainAt.cons partS575k19h19_41 (chainS575k19h19_42))))))

private theorem coverS575k19h19 : Covers true policyS575k19h19 19 19 :=
  ChainAt.cons partS575k19h19_0 (ChainAt.cons partS575k19h19_1 (ChainAt.cons partS575k19h19_2 (ChainAt.cons partS575k19h19_3 (ChainAt.cons partS575k19h19_4 (ChainAt.cons partS575k19h19_5 (ChainAt.cons partS575k19h19_6 (chainS575k19h19_7)))))))

theorem rangeS575k19h19 : Section true 575 603 19 19 :=
  section_of (p:=11550) (u:=103539) (P:=47506) coverS575k19h19 tollS575k19h19 gainS575k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
