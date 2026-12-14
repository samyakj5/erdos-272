module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 590 to 603, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP590k16h16 : Mid.Policy := ⟨590, 603, 29, 16, 9591, 97487, false⟩

private theorem gainextraP590k16h16 : WorstPoint.Gram.checkGain false 16 32909 590 14 = true := by
  decide +kernel

private theorem tollextraP590k16h16 : WorstPoint.crestToll policyextraP590k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP590k16h16_0 : entry false policyextraP590k16h16 16 16 254000 162386 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_1 : entry false policyextraP590k16h16 16 16 162386 135571 3 1615887 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_2 : entry false policyextraP590k16h16 16 16 135571 121850 4 1476801 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_3 : entry false policyextraP590k16h16 16 16 121850 106494 4 1400283 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_4 : entry false policyextraP590k16h16 16 16 106494 93248 4 1309339 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_5 : entry false policyextraP590k16h16 16 16 93248 83550 4 1225463 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_6 : entry false policyextraP590k16h16 16 16 83550 76810 4 1160203 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_7 : entry false policyextraP590k16h16 16 16 76810 72161 4 1112587 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_8 : entry false policyextraP590k16h16 16 16 72161 69040 4 1078513 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_9 : entry false policyextraP590k16h16 16 16 69040 66862 4 1055021 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_10 : entry false policyextraP590k16h16 16 16 66862 65411 4 1038309 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_11 : entry false policyextraP590k16h16 16 16 65411 64426 4 1027025 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_12 : entry false policyextraP590k16h16 16 16 64426 63682 4 1019293 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_13 : entry false policyextraP590k16h16 16 16 63682 63219 4 1013413 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_14 : entry false policyextraP590k16h16 16 16 63219 62933 4 1009737 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_16 : entry false policyextraP590k16h16 16 16 62933 58770 4 1007461 0 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_17 : entry false policyextraP590k16h16 16 16 58770 56397 4 973703 0 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_18 : entry false policyextraP590k16h16 16 16 56397 55182 4 953925 0 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_19 : entry false policyextraP590k16h16 16 16 55182 54445 4 943635 0 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_20 : entry false policyextraP590k16h16 16 16 54445 53936 4 937341 0 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_21 : entry false policyextraP590k16h16 16 16 53936 53646 4 932967 0 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_23 : entry false policyextraP590k16h16 16 16 53646 51423 4 930467 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_24 : entry false policyextraP590k16h16 16 16 51423 49958 5 911067 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_25 : entry false policyextraP590k16h16 16 16 49958 48656 5 898053 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_26 : entry false policyextraP590k16h16 16 16 48656 47681 5 886327 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_27 : entry false policyextraP590k16h16 16 16 47681 46992 5 877441 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_28 : entry false policyextraP590k16h16 16 16 46992 46400 5 871107 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_29 : entry false policyextraP590k16h16 16 16 46400 46004 5 865629 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_30 : entry false policyextraP590k16h16 16 16 46004 45664 5 861943 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_31 : entry false policyextraP590k16h16 16 16 45664 45339 5 858767 0 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_33 : entry false policyextraP590k16h16 16 16 45339 41694 4 901159756878 0 16872 = true := by
  decide +kernel

private theorem partextraP590k16h16_34 : entry false policyextraP590k16h16 16 16 41694 35430 4 917753738518 0 16872 = true := by
  decide +kernel

private theorem partextraP590k16h16_35 : entry false policyextraP590k16h16 16 16 35430 24489 4 946645703560 0 16872 = true := by
  decide +kernel

private theorem partextraP590k16h16_36 : entry false policyextraP590k16h16 16 16 24489 4857 4 998309628268 0 16872 = true := by
  decide +kernel

private theorem partextraP590k16h16_37 : entry false policyextraP590k16h16 16 16 4857 0 2 282770 0 16872 = true := by
  decide +kernel

private theorem partextraP590k16h16_38 : entry false policyextraP590k16h16 16 16 45339 42459 4 835235642126 16872 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_39 : entry false policyextraP590k16h16 16 16 42459 37491 4 848179624508 16872 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_40 : entry false policyextraP590k16h16 16 16 37491 28850 4 870733591132 16872 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_41 : entry false policyextraP590k16h16 16 16 28850 13418 4 910669520918 16872 33744 = true := by
  decide +kernel

private theorem partextraP590k16h16_42 : entry false policyextraP590k16h16 16 16 13418 0 2 322088 16872 33744 = true := by
  decide +kernel

private theorem chainextraP590k16h16_32 : ChainAt false policyextraP590k16h16 16 16 45339 0 33744 :=
  ChainAt.split (mid:=16872) (ChainAt.cons partextraP590k16h16_33 (ChainAt.cons partextraP590k16h16_34 (ChainAt.cons partextraP590k16h16_35 (ChainAt.cons partextraP590k16h16_36 (ChainAt.endAt partextraP590k16h16_37))))) (ChainAt.cons partextraP590k16h16_38 (ChainAt.cons partextraP590k16h16_39 (ChainAt.cons partextraP590k16h16_40 (ChainAt.cons partextraP590k16h16_41 (ChainAt.endAt partextraP590k16h16_42)))))

private theorem chainextraP590k16h16_27 : ChainAt false policyextraP590k16h16 16 16 47681 0 33744 :=
  ChainAt.cons partextraP590k16h16_27 (ChainAt.cons partextraP590k16h16_28 (ChainAt.cons partextraP590k16h16_29 (ChainAt.cons partextraP590k16h16_30 (ChainAt.cons partextraP590k16h16_31 (chainextraP590k16h16_32)))))

private theorem partextraP590k16h16_43 : entry false policyextraP590k16h16 16 16 53646 51267 5 841515 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_44 : entry false policyextraP590k16h16 16 16 51267 49368 5 816389 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_45 : entry false policyextraP590k16h16 16 16 49368 47737 5 795707 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_46 : entry false policyextraP590k16h16 16 16 47737 46517 5 777461 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_47 : entry false policyextraP590k16h16 16 16 46517 45447 5 763497 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_48 : entry false policyextraP590k16h16 16 16 45447 44543 5 751015 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_49 : entry false policyextraP590k16h16 16 16 44543 43866 5 740287 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_50 : entry false policyextraP590k16h16 16 16 43866 43273 5 732141 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_51 : entry false policyextraP590k16h16 16 16 43273 42598 5 724919 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_52 : entry false policyextraP590k16h16 16 16 42598 42060 5 716603 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_53 : entry false policyextraP590k16h16 16 16 42060 41636 5 709897 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_54 : entry false policyextraP590k16h16 16 16 41636 41159 4 704560 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_55 : entry false policyextraP590k16h16 16 16 41159 40134 4 698504 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_56 : entry false policyextraP590k16h16 16 16 40134 38038 4 685286 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_57 : entry false policyextraP590k16h16 16 16 38038 33597 4 657330 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_58 : entry false policyextraP590k16h16 16 16 33597 23945 4 593174 33744 67488 = true := by
  decide +kernel

private theorem partextraP590k16h16_59 : entry false policyextraP590k16h16 16 16 23945 1509 4 414596 33744 67488 = true := by
  decide +kernel

private theorem chainextraP590k16h16_60 : ChainAt false policyextraP590k16h16 16 16 1509 33744 67488 :=
  ChainAt.close (by decide +kernel : min 67488 (Maple.exteriorCost 1509) < 33744)

private theorem chainextraP590k16h16_47 : ChainAt false policyextraP590k16h16 16 16 46517 33744 67488 :=
  ChainAt.cons partextraP590k16h16_47 (ChainAt.cons partextraP590k16h16_48 (ChainAt.cons partextraP590k16h16_49 (ChainAt.cons partextraP590k16h16_50 (ChainAt.cons partextraP590k16h16_51 (ChainAt.cons partextraP590k16h16_52 (ChainAt.cons partextraP590k16h16_53 (ChainAt.cons partextraP590k16h16_54 (ChainAt.cons partextraP590k16h16_55 (ChainAt.cons partextraP590k16h16_56 (ChainAt.cons partextraP590k16h16_57 (ChainAt.cons partextraP590k16h16_58 (ChainAt.cons partextraP590k16h16_59 (chainextraP590k16h16_60)))))))))))))

private theorem chainextraP590k16h16_22 : ChainAt false policyextraP590k16h16 16 16 53646 0 67488 :=
  ChainAt.split (mid:=33744) (ChainAt.cons partextraP590k16h16_23 (ChainAt.cons partextraP590k16h16_24 (ChainAt.cons partextraP590k16h16_25 (ChainAt.cons partextraP590k16h16_26 (chainextraP590k16h16_27))))) (ChainAt.cons partextraP590k16h16_43 (ChainAt.cons partextraP590k16h16_44 (ChainAt.cons partextraP590k16h16_45 (ChainAt.cons partextraP590k16h16_46 (chainextraP590k16h16_47)))))

private theorem partextraP590k16h16_61 : entry false policyextraP590k16h16 16 16 62933 59153 4 835571 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_62 : entry false policyextraP590k16h16 16 16 59153 56157 4 790717 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_63 : entry false policyextraP590k16h16 16 16 56157 53144 5 752839 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_64 : entry false policyextraP590k16h16 16 16 53144 49902 5 712231 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_65 : entry false policyextraP590k16h16 16 16 49902 46397 5 665045 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_66 : entry false policyextraP590k16h16 16 16 46397 42404 5 608729 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_67 : entry false policyextraP590k16h16 16 16 42404 37518 5 534931 67488 1000000 = true := by
  decide +kernel

private theorem partextraP590k16h16_68 : entry false policyextraP590k16h16 16 16 37518 26507 4 675151094488 67488 1000000 = true := by
  decide +kernel

private theorem chainextraP590k16h16_69 : ChainAt false policyextraP590k16h16 16 16 26507 67488 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 26507) < 67488)

private theorem chainextraP590k16h16_15 : ChainAt false policyextraP590k16h16 16 16 62933 0 1000000 :=
  ChainAt.split (mid:=67488) (ChainAt.cons partextraP590k16h16_16 (ChainAt.cons partextraP590k16h16_17 (ChainAt.cons partextraP590k16h16_18 (ChainAt.cons partextraP590k16h16_19 (ChainAt.cons partextraP590k16h16_20 (ChainAt.cons partextraP590k16h16_21 (chainextraP590k16h16_22))))))) (ChainAt.cons partextraP590k16h16_61 (ChainAt.cons partextraP590k16h16_62 (ChainAt.cons partextraP590k16h16_63 (ChainAt.cons partextraP590k16h16_64 (ChainAt.cons partextraP590k16h16_65 (ChainAt.cons partextraP590k16h16_66 (ChainAt.cons partextraP590k16h16_67 (ChainAt.cons partextraP590k16h16_68 (chainextraP590k16h16_69)))))))))

private theorem chainextraP590k16h16_13 : ChainAt false policyextraP590k16h16 16 16 63682 0 1000000 :=
  ChainAt.cons partextraP590k16h16_13 (ChainAt.cons partextraP590k16h16_14 (chainextraP590k16h16_15))

private theorem coverextraP590k16h16 : Covers false policyextraP590k16h16 16 16 :=
  ChainAt.cons partextraP590k16h16_0 (ChainAt.cons partextraP590k16h16_1 (ChainAt.cons partextraP590k16h16_2 (ChainAt.cons partextraP590k16h16_3 (ChainAt.cons partextraP590k16h16_4 (ChainAt.cons partextraP590k16h16_5 (ChainAt.cons partextraP590k16h16_6 (ChainAt.cons partextraP590k16h16_7 (ChainAt.cons partextraP590k16h16_8 (ChainAt.cons partextraP590k16h16_9 (ChainAt.cons partextraP590k16h16_10 (ChainAt.cons partextraP590k16h16_11 (ChainAt.cons partextraP590k16h16_12 (chainextraP590k16h16_13)))))))))))))

theorem rangeextraP590k16h16 : Section false 590 603 16 16 :=
  section_of (k:=16) (H:=16) (N:=590) (M:=603) (p:=9591) (u:=97487) (P:=32909) coverextraP590k16h16 tollextraP590k16h16 gainextraP590k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
