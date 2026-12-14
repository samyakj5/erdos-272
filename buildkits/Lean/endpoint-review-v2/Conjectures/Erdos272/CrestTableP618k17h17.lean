module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 618 to 631, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP618k17h17 : Mid.Policy := ⟨618, 631, 8, 5, 9622, 97963, false⟩

private theorem gainP618k17h17 : WorstPoint.Gram.checkGain false 17 35397 618 14 = true := by
  decide +kernel

private theorem tollP618k17h17 : WorstPoint.crestToll policyP618k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP618k17h17_0 : entry false policyP618k17h17 17 17 254000 157380 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_1 : entry false policyP618k17h17 17 17 157380 130426 4 1590357 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_2 : entry false policyP618k17h17 17 17 130426 115922 4 1448093 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_3 : entry false policyP618k17h17 17 17 115922 100800 4 1365405 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_4 : entry false policyP618k17h17 17 17 100800 90350 4 1273473 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_5 : entry false policyP618k17h17 17 17 90350 83579 4 1205843 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_6 : entry false policyP618k17h17 17 17 83579 79087 4 1159913 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_7 : entry false policyP618k17h17 17 17 79087 75938 4 1128409 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_8 : entry false policyP618k17h17 17 17 75938 74022 4 1105787 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_9 : entry false policyP618k17h17 17 17 74022 72761 4 1091791 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_10 : entry false policyP618k17h17 17 17 72761 71969 4 1082481 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_11 : entry false policyP618k17h17 17 17 71969 71462 4 1076593 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_12 : entry false policyP618k17h17 17 17 71462 71174 4 1072807 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_13 : entry false policyP618k17h17 17 17 71174 70950 4 1070651 0 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_15 : entry false policyP618k17h17 17 17 70950 66611 4 1068969 0 76857 = true := by
  decide +kernel

private theorem partP618k17h17_16 : entry false policyP618k17h17 17 17 66611 64378 4 1035877 0 76857 = true := by
  decide +kernel

private theorem partP618k17h17_17 : entry false policyP618k17h17 17 17 64378 63158 4 1018425 0 76857 = true := by
  decide +kernel

private theorem partP618k17h17_18 : entry false policyP618k17h17 17 17 63158 62536 4 1008763 0 76857 = true := by
  decide +kernel

private theorem partP618k17h17_19 : entry false policyP618k17h17 17 17 62536 62183 4 1003799 0 76857 = true := by
  decide +kernel

private theorem partP618k17h17_21 : entry false policyP618k17h17 17 17 62183 59802 4 1000973 0 38428 = true := by
  decide +kernel

private theorem partP618k17h17_22 : entry false policyP618k17h17 17 17 59802 58591 4 981689 0 38428 = true := by
  decide +kernel

private theorem partP618k17h17_23 : entry false policyP618k17h17 17 17 58591 57880 4 971735 0 38428 = true := by
  decide +kernel

private theorem partP618k17h17_24 : entry false policyP618k17h17 17 17 57880 57511 4 965843 0 38428 = true := by
  decide +kernel

private theorem partP618k17h17_26 : entry false policyP618k17h17 17 17 57511 53277 4 846295809064 0 19214 = true := by
  decide +kernel

private theorem partP618k17h17_27 : entry false policyP618k17h17 17 17 53277 46623 4 864997791780 0 19214 = true := by
  decide +kernel

private theorem partP618k17h17_28 : entry false policyP618k17h17 17 17 46623 36104 4 894791761996 0 19214 = true := by
  decide +kernel

private theorem partP618k17h17_29 : entry false policyP618k17h17 17 17 36104 19038 4 942937706490 0 19214 = true := by
  decide +kernel

private theorem partP618k17h17_30 : entry false policyP618k17h17 17 17 19038 0 3 555424 0 19214 = true := by
  decide +kernel

private theorem chainP618k17h17_27 : ChainAt false policyP618k17h17 17 17 53277 0 19214 :=
  ChainAt.cons partP618k17h17_27 (ChainAt.cons partP618k17h17_28 (ChainAt.cons partP618k17h17_29 (ChainAt.endAt partP618k17h17_30)))

private theorem partP618k17h17_31 : entry false policyP618k17h17 17 17 57511 54576 4 771975690236 19214 38428 = true := by
  decide +kernel

private theorem partP618k17h17_32 : entry false policyP618k17h17 17 17 54576 50054 4 784755675798 19214 38428 = true := by
  decide +kernel

private theorem partP618k17h17_33 : entry false policyP618k17h17 17 17 50054 42930 4 804625651938 19214 38428 = true := by
  decide +kernel

private theorem partP618k17h17_34 : entry false policyP618k17h17 17 17 42930 31642 4 836377609510 19214 38428 = true := by
  decide +kernel

private theorem partP618k17h17_35 : entry false policyP618k17h17 17 17 31642 13094 4 636948 19214 38428 = true := by
  decide +kernel

private theorem partP618k17h17_36 : entry false policyP618k17h17 17 17 13094 0 2 281248 19214 38428 = true := by
  decide +kernel

private theorem chainP618k17h17_32 : ChainAt false policyP618k17h17 17 17 54576 19214 38428 :=
  ChainAt.cons partP618k17h17_32 (ChainAt.cons partP618k17h17_33 (ChainAt.cons partP618k17h17_34 (ChainAt.cons partP618k17h17_35 (ChainAt.endAt partP618k17h17_36))))

private theorem chainP618k17h17_25 : ChainAt false policyP618k17h17 17 17 57511 0 38428 :=
  ChainAt.split (mid:=19214) (ChainAt.cons partP618k17h17_26 (chainP618k17h17_27)) (ChainAt.cons partP618k17h17_31 (chainP618k17h17_32))

private theorem partP618k17h17_37 : entry false policyP618k17h17 17 17 62183 60210 4 913081 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_38 : entry false policyP618k17h17 17 17 60210 59146 4 893905 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_39 : entry false policyP618k17h17 17 17 59146 58201 5 883375 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_40 : entry false policyP618k17h17 17 17 58201 57500 5 873903 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_41 : entry false policyP618k17h17 17 17 57500 56906 5 866805 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_42 : entry false policyP618k17h17 17 17 56906 56459 5 860739 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_43 : entry false policyP618k17h17 17 17 56459 56125 5 856143 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_44 : entry false policyP618k17h17 17 17 56125 55867 5 852691 38428 76857 = true := by
  decide +kernel

private theorem partP618k17h17_46 : entry false policyP618k17h17 17 17 55867 53301 4 705441555452 38428 57642 = true := by
  decide +kernel

private theorem partP618k17h17_47 : entry false policyP618k17h17 17 17 53301 49293 4 716519539380 38428 57642 = true := by
  decide +kernel

private theorem partP618k17h17_48 : entry false policyP618k17h17 17 17 49293 42967 4 733955512298 38428 57642 = true := by
  decide +kernel

private theorem partP618k17h17_49 : entry false policyP618k17h17 17 17 42967 32869 4 761817463436 38428 57642 = true := by
  decide +kernel

private theorem partP618k17h17_50 : entry false policyP618k17h17 17 17 32869 14645 4 554062 38428 57642 = true := by
  decide +kernel

private theorem chainP618k17h17_51 : ChainAt false policyP618k17h17 17 17 14645 38428 57642 :=
  ChainAt.close (by decide +kernel : min 57642 (Maple.exteriorCost 14645) < 38428)

private theorem partP618k17h17_52 : entry false policyP618k17h17 17 17 55867 53207 5 786649 57642 76857 = true := by
  decide +kernel

private theorem partP618k17h17_53 : entry false policyP618k17h17 17 17 53207 50089 4 643813397798 57642 76857 = true := by
  decide +kernel

private theorem partP618k17h17_54 : entry false policyP618k17h17 17 17 50089 45162 4 657207370626 57642 76857 = true := by
  decide +kernel

private theorem partP618k17h17_55 : entry false policyP618k17h17 17 17 45162 37114 4 678569321526 57642 76857 = true := by
  decide +kernel

private theorem partP618k17h17_56 : entry false policyP618k17h17 17 17 37114 21645 4 500866 57642 76857 = true := by
  decide +kernel

private theorem chainP618k17h17_57 : ChainAt false policyP618k17h17 17 17 21645 57642 76857 :=
  ChainAt.close (by decide +kernel : min 76857 (Maple.exteriorCost 21645) < 57642)

private theorem chainP618k17h17_45 : ChainAt false policyP618k17h17 17 17 55867 38428 76857 :=
  ChainAt.split (mid:=57642) (ChainAt.cons partP618k17h17_46 (ChainAt.cons partP618k17h17_47 (ChainAt.cons partP618k17h17_48 (ChainAt.cons partP618k17h17_49 (ChainAt.cons partP618k17h17_50 (chainP618k17h17_51)))))) (ChainAt.cons partP618k17h17_52 (ChainAt.cons partP618k17h17_53 (ChainAt.cons partP618k17h17_54 (ChainAt.cons partP618k17h17_55 (ChainAt.cons partP618k17h17_56 (chainP618k17h17_57))))))

private theorem chainP618k17h17_43 : ChainAt false policyP618k17h17 17 17 56459 38428 76857 :=
  ChainAt.cons partP618k17h17_43 (ChainAt.cons partP618k17h17_44 (chainP618k17h17_45))

private theorem chainP618k17h17_20 : ChainAt false policyP618k17h17 17 17 62183 0 76857 :=
  ChainAt.split (mid:=38428) (ChainAt.cons partP618k17h17_21 (ChainAt.cons partP618k17h17_22 (ChainAt.cons partP618k17h17_23 (ChainAt.cons partP618k17h17_24 (chainP618k17h17_25))))) (ChainAt.cons partP618k17h17_37 (ChainAt.cons partP618k17h17_38 (ChainAt.cons partP618k17h17_39 (ChainAt.cons partP618k17h17_40 (ChainAt.cons partP618k17h17_41 (ChainAt.cons partP618k17h17_42 (chainP618k17h17_43)))))))

private theorem partP618k17h17_58 : entry false policyP618k17h17 17 17 70950 66926 4 894771 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_59 : entry false policyP618k17h17 17 17 66926 64002 4 849749 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_60 : entry false policyP618k17h17 17 17 64002 61530 5 815105 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_61 : entry false policyP618k17h17 17 17 61530 59020 5 784325 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_62 : entry false policyP618k17h17 17 17 59020 56315 5 751441 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_63 : entry false policyP618k17h17 17 17 56315 53416 5 713833 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_64 : entry false policyP618k17h17 17 17 53416 50108 5 670479 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_65 : entry false policyP618k17h17 17 17 50108 46288 5 616029 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_66 : entry false policyP618k17h17 17 17 46288 38295 4 543722 76857 1000000 = true := by
  decide +kernel

private theorem partP618k17h17_67 : entry false policyP618k17h17 17 17 38295 18478 4 635582939408 76857 1000000 = true := by
  decide +kernel

private theorem chainP618k17h17_68 : ChainAt false policyP618k17h17 17 17 18478 76857 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18478) < 76857)

private theorem chainP618k17h17_14 : ChainAt false policyP618k17h17 17 17 70950 0 1000000 :=
  ChainAt.split (mid:=76857) (ChainAt.cons partP618k17h17_15 (ChainAt.cons partP618k17h17_16 (ChainAt.cons partP618k17h17_17 (ChainAt.cons partP618k17h17_18 (ChainAt.cons partP618k17h17_19 (chainP618k17h17_20)))))) (ChainAt.cons partP618k17h17_58 (ChainAt.cons partP618k17h17_59 (ChainAt.cons partP618k17h17_60 (ChainAt.cons partP618k17h17_61 (ChainAt.cons partP618k17h17_62 (ChainAt.cons partP618k17h17_63 (ChainAt.cons partP618k17h17_64 (ChainAt.cons partP618k17h17_65 (ChainAt.cons partP618k17h17_66 (ChainAt.cons partP618k17h17_67 (chainP618k17h17_68)))))))))))

private theorem chainP618k17h17_13 : ChainAt false policyP618k17h17 17 17 71174 0 1000000 :=
  ChainAt.cons partP618k17h17_13 (chainP618k17h17_14)

private theorem coverP618k17h17 : Covers false policyP618k17h17 17 17 :=
  ChainAt.cons partP618k17h17_0 (ChainAt.cons partP618k17h17_1 (ChainAt.cons partP618k17h17_2 (ChainAt.cons partP618k17h17_3 (ChainAt.cons partP618k17h17_4 (ChainAt.cons partP618k17h17_5 (ChainAt.cons partP618k17h17_6 (ChainAt.cons partP618k17h17_7 (ChainAt.cons partP618k17h17_8 (ChainAt.cons partP618k17h17_9 (ChainAt.cons partP618k17h17_10 (ChainAt.cons partP618k17h17_11 (ChainAt.cons partP618k17h17_12 (chainP618k17h17_13)))))))))))))

theorem rangeP618k17h17 : Section false 618 631 17 17 :=
  section_of (p:=9622) (u:=97963) (P:=35397) coverP618k17h17 tollP618k17h17 gainP618k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
