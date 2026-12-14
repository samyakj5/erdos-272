module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 660, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k16h16 : Mid.Policy := ⟨632, 660, 8, 5, 9855, 99280, false⟩

private theorem gainS632k16h16 : WorstPoint.Gram.checkGain true 16 40260 632 29 = true := by
  decide +kernel

private theorem tollS632k16h16 : WorstPoint.hitToll policyS632k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k16h16_0 : entry true policyS632k16h16 16 16 254000 147094 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_1 : entry true policyS632k16h16 16 16 147094 123482 4 1537315 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_2 : entry true policyS632k16h16 16 16 123482 105499 4 1408803 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_3 : entry true policyS632k16h16 16 16 105499 91422 4 1302427 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_4 : entry true policyS632k16h16 16 16 91422 81761 4 1212645 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_5 : entry true policyS632k16h16 16 16 81761 75178 4 1146957 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_6 : entry true policyS632k16h16 16 16 75178 70615 4 1099947 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_7 : entry true policyS632k16h16 16 16 70615 67636 4 1066141 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_8 : entry true policyS632k16h16 16 16 67636 65696 4 1043479 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_9 : entry true policyS632k16h16 16 16 65696 64377 4 1028451 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_10 : entry true policyS632k16h16 16 16 64377 63500 4 1018107 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_11 : entry true policyS632k16h16 16 16 63500 62896 4 1011171 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_12 : entry true policyS632k16h16 16 16 62896 62526 4 1006365 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_13 : entry true policyS632k16h16 16 16 62526 62268 4 1003409 0 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_15 : entry true policyS632k16h16 16 16 62268 58389 4 1001345 0 66720 = true := by
  decide +kernel

private theorem partS632k16h16_16 : entry true policyS632k16h16 16 16 58389 56341 4 969755 0 66720 = true := by
  decide +kernel

private theorem partS632k16h16_17 : entry true policyS632k16h16 16 16 56341 54993 4 952653 0 66720 = true := by
  decide +kernel

private theorem partS632k16h16_18 : entry true policyS632k16h16 16 16 54993 54345 4 941225 0 66720 = true := by
  decide +kernel

private theorem partS632k16h16_19 : entry true policyS632k16h16 16 16 54345 54010 4 935683 0 66720 = true := by
  decide +kernel

private theorem partS632k16h16_21 : entry true policyS632k16h16 16 16 54010 51847 4 932805 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_22 : entry true policyS632k16h16 16 16 51847 50647 4 913999 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_23 : entry true policyS632k16h16 16 16 50647 49978 4 903397 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_24 : entry true policyS632k16h16 16 16 49978 49433 5 897433 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_25 : entry true policyS632k16h16 16 16 49433 49008 5 892543 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_26 : entry true policyS632k16h16 16 16 49008 48707 5 888713 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_27 : entry true policyS632k16h16 16 16 48707 48466 5 885989 0 33360 = true := by
  decide +kernel

private theorem partS632k16h16_29 : entry true policyS632k16h16 16 16 48466 47022 5 883801 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_30 : entry true policyS632k16h16 16 16 47022 45942 5 870585 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_31 : entry true policyS632k16h16 16 16 45942 43974 4 860564 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_32 : entry true policyS632k16h16 16 16 43974 40164 4 842000 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_33 : entry true policyS632k16h16 16 16 40164 32609 4 804840 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_34 : entry true policyS632k16h16 16 16 32609 17319 4 725520 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_35 : entry true policyS632k16h16 16 16 17319 0 2 529608 0 16680 = true := by
  decide +kernel

private theorem partS632k16h16_36 : entry true policyS632k16h16 16 16 48466 46701 5 838515 16680 33360 = true := by
  decide +kernel

private theorem partS632k16h16_37 : entry true policyS632k16h16 16 16 46701 44717 4 820710 16680 33360 = true := by
  decide +kernel

private theorem partS632k16h16_38 : entry true policyS632k16h16 16 16 44717 40839 4 800200 16680 33360 = true := by
  decide +kernel

private theorem partS632k16h16_39 : entry true policyS632k16h16 16 16 40839 33212 4 758432 16680 33360 = true := by
  decide +kernel

private theorem partS632k16h16_40 : entry true policyS632k16h16 16 16 33212 17688 4 668276 16680 33360 = true := by
  decide +kernel

private theorem partS632k16h16_41 : entry true policyS632k16h16 16 16 17688 0 2 424738 16680 33360 = true := by
  decide +kernel

private theorem chainS632k16h16_28 : ChainAt true policyS632k16h16 16 16 48466 0 33360 :=
  ChainAt.split (mid:=16680) (ChainAt.cons partS632k16h16_29 (ChainAt.cons partS632k16h16_30 (ChainAt.cons partS632k16h16_31 (ChainAt.cons partS632k16h16_32 (ChainAt.cons partS632k16h16_33 (ChainAt.cons partS632k16h16_34 (ChainAt.endAt partS632k16h16_35))))))) (ChainAt.cons partS632k16h16_36 (ChainAt.cons partS632k16h16_37 (ChainAt.cons partS632k16h16_38 (ChainAt.cons partS632k16h16_39 (ChainAt.cons partS632k16h16_40 (ChainAt.endAt partS632k16h16_41))))))

private theorem chainS632k16h16_27 : ChainAt true policyS632k16h16 16 16 48707 0 33360 :=
  ChainAt.cons partS632k16h16_27 (chainS632k16h16_28)

private theorem partS632k16h16_42 : entry true policyS632k16h16 16 16 54010 51880 5 845635 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_43 : entry true policyS632k16h16 16 16 51880 50153 5 823349 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_44 : entry true policyS632k16h16 16 16 50153 48604 5 804783 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_45 : entry true policyS632k16h16 16 16 48604 47393 5 787721 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_46 : entry true policyS632k16h16 16 16 47393 46061 4 774094 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_47 : entry true policyS632k16h16 16 16 46061 43399 4 758796 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_48 : entry true policyS632k16h16 16 16 43399 38212 4 727154 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_49 : entry true policyS632k16h16 16 16 38212 27685 4 660652 33360 66720 = true := by
  decide +kernel

private theorem partS632k16h16_50 : entry true policyS632k16h16 16 16 27685 4840 4 494812 33360 66720 = true := by
  decide +kernel

private theorem chainS632k16h16_51 : ChainAt true policyS632k16h16 16 16 4840 33360 66720 :=
  ChainAt.close (by decide +kernel : min 66720 (Maple.exteriorCost 4840) < 33360)

private theorem chainS632k16h16_48 : ChainAt true policyS632k16h16 16 16 43399 33360 66720 :=
  ChainAt.cons partS632k16h16_48 (ChainAt.cons partS632k16h16_49 (ChainAt.cons partS632k16h16_50 (chainS632k16h16_51)))

private theorem chainS632k16h16_20 : ChainAt true policyS632k16h16 16 16 54010 0 66720 :=
  ChainAt.split (mid:=33360) (ChainAt.cons partS632k16h16_21 (ChainAt.cons partS632k16h16_22 (ChainAt.cons partS632k16h16_23 (ChainAt.cons partS632k16h16_24 (ChainAt.cons partS632k16h16_25 (ChainAt.cons partS632k16h16_26 (chainS632k16h16_27))))))) (ChainAt.cons partS632k16h16_42 (ChainAt.cons partS632k16h16_43 (ChainAt.cons partS632k16h16_44 (ChainAt.cons partS632k16h16_45 (ChainAt.cons partS632k16h16_46 (ChainAt.cons partS632k16h16_47 (chainS632k16h16_48)))))))

private theorem partS632k16h16_52 : entry true policyS632k16h16 16 16 62268 58135 4 829703 66720 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_53 : entry true policyS632k16h16 16 16 58135 54847 5 780231 66720 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_54 : entry true policyS632k16h16 16 16 54847 51346 5 737973 66720 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_55 : entry true policyS632k16h16 16 16 51346 47367 5 689437 66720 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_56 : entry true policyS632k16h16 16 16 47367 42730 5 628493 66720 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_57 : entry true policyS632k16h16 16 16 42730 32676 4 546184 66720 1000000 = true := by
  decide +kernel

private theorem partS632k16h16_58 : entry true policyS632k16h16 16 16 32676 8056 4 219480 66720 1000000 = true := by
  decide +kernel

private theorem chainS632k16h16_59 : ChainAt true policyS632k16h16 16 16 8056 66720 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 8056) < 66720)

private theorem chainS632k16h16_14 : ChainAt true policyS632k16h16 16 16 62268 0 1000000 :=
  ChainAt.split (mid:=66720) (ChainAt.cons partS632k16h16_15 (ChainAt.cons partS632k16h16_16 (ChainAt.cons partS632k16h16_17 (ChainAt.cons partS632k16h16_18 (ChainAt.cons partS632k16h16_19 (chainS632k16h16_20)))))) (ChainAt.cons partS632k16h16_52 (ChainAt.cons partS632k16h16_53 (ChainAt.cons partS632k16h16_54 (ChainAt.cons partS632k16h16_55 (ChainAt.cons partS632k16h16_56 (ChainAt.cons partS632k16h16_57 (ChainAt.cons partS632k16h16_58 (chainS632k16h16_59))))))))

private theorem chainS632k16h16_13 : ChainAt true policyS632k16h16 16 16 62526 0 1000000 :=
  ChainAt.cons partS632k16h16_13 (chainS632k16h16_14)

private theorem coverS632k16h16 : Covers true policyS632k16h16 16 16 :=
  ChainAt.cons partS632k16h16_0 (ChainAt.cons partS632k16h16_1 (ChainAt.cons partS632k16h16_2 (ChainAt.cons partS632k16h16_3 (ChainAt.cons partS632k16h16_4 (ChainAt.cons partS632k16h16_5 (ChainAt.cons partS632k16h16_6 (ChainAt.cons partS632k16h16_7 (ChainAt.cons partS632k16h16_8 (ChainAt.cons partS632k16h16_9 (ChainAt.cons partS632k16h16_10 (ChainAt.cons partS632k16h16_11 (ChainAt.cons partS632k16h16_12 (chainS632k16h16_13)))))))))))))

theorem rangeS632k16h16 : Section true 632 660 16 16 :=
  section_of (p:=9855) (u:=99280) (P:=40260) coverS632k16h16 tollS632k16h16 gainS632k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
