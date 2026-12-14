module

public import Conjectures.Erdos272.RiseExtraForceChain

/-! Refined column bounds for boards 647 to 660, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
open Conjectures.Erdos272.ShortBound.RiseForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP647k17h17 : Mid.Policy := ⟨647, 660, 7, 4, 9540, 97692, false⟩

private theorem gainextraP647k17h17 : WorstPoint.Gram.checkGain false 17 36069 647 14 = true := by
  decide +kernel

private theorem tollextraP647k17h17 : WorstPoint.hitToll policyextraP647k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraP647k17h17_0 : entry false policyextraP647k17h17 17 17 254000 151246 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_1 : entry false policyextraP647k17h17 17 17 151246 124745 4 1558817 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_2 : entry false policyextraP647k17h17 17 17 124745 106344 4 1415973 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_3 : entry false policyextraP647k17h17 17 17 106344 91577 4 1307619 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_4 : entry false policyextraP647k17h17 17 17 91577 81705 4 1213669 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_5 : entry false policyextraP647k17h17 17 17 81705 75155 4 1146565 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_6 : entry false policyextraP647k17h17 17 17 75155 70695 4 1099779 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_7 : entry false policyextraP647k17h17 17 17 70695 67844 4 1066743 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_8 : entry false policyextraP647k17h17 17 17 67844 66038 4 1045077 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_9 : entry false policyextraP647k17h17 17 17 66038 64817 4 1031117 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_10 : entry false policyextraP647k17h17 17 17 64817 64053 4 1021569 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_11 : entry false policyextraP647k17h17 17 17 64053 63566 4 1015549 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_12 : entry false policyextraP647k17h17 17 17 63566 63248 4 1011693 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_13 : entry false policyextraP647k17h17 17 17 63248 63017 4 1009169 0 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_15 : entry false policyextraP647k17h17 17 17 63017 59187 4 1007329 0 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_16 : entry false policyextraP647k17h17 17 17 59187 57133 4 976337 0 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_17 : entry false policyextraP647k17h17 17 17 57133 56041 4 959303 0 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_18 : entry false policyextraP647k17h17 17 17 56041 55321 4 950121 0 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_19 : entry false policyextraP647k17h17 17 17 55321 54974 4 944019 0 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_21 : entry false policyextraP647k17h17 17 17 54974 52888 4 941063 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_22 : entry false policyextraP647k17h17 17 17 52888 51765 4 923097 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_23 : entry false policyextraP647k17h17 17 17 51765 50986 5 913279 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_24 : entry false policyextraP647k17h17 17 17 50986 50376 5 906405 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_25 : entry false policyextraP647k17h17 17 17 50376 49923 5 900985 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_26 : entry false policyextraP647k17h17 17 17 49923 49541 5 896941 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_27 : entry false policyextraP647k17h17 17 17 49541 49242 5 893515 0 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_29 : entry false policyextraP647k17h17 17 17 49242 47819 5 890823 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_30 : entry false policyextraP647k17h17 17 17 47819 46788 5 877905 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_31 : entry false policyextraP647k17h17 17 17 46788 45505 4 868422 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_32 : entry false policyextraP647k17h17 17 17 45505 42997 4 856478 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_33 : entry false policyextraP647k17h17 17 17 42997 38153 4 832630 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_34 : entry false policyextraP647k17h17 17 17 38153 28609 4 784512 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_35 : entry false policyextraP647k17h17 17 17 28609 9135 4 679768 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_36 : entry false policyextraP647k17h17 17 17 9135 0 2 385510 0 16896 = true := by
  decide +kernel

private theorem partextraP647k17h17_37 : entry false policyextraP647k17h17 17 17 49242 47528 5 845601 16896 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_38 : entry false policyextraP647k17h17 17 17 47528 46199 5 828463 16896 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_39 : entry false policyextraP647k17h17 17 17 46199 43727 4 814912 16896 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_40 : entry false policyextraP647k17h17 17 17 43727 38954 4 789060 16896 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_41 : entry false policyextraP647k17h17 17 17 38954 29529 4 736448 16896 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_42 : entry false policyextraP647k17h17 17 17 29529 10275 4 618748 16896 33792 = true := by
  decide +kernel

private theorem partextraP647k17h17_43 : entry false policyextraP647k17h17 17 17 10275 0 2 211274 16896 33792 = true := by
  decide +kernel

private theorem chainextraP647k17h17_28 : ChainAt false policyextraP647k17h17 17 17 49242 0 33792 :=
  ChainAt.split (mid:=16896) (ChainAt.cons partextraP647k17h17_29 (ChainAt.cons partextraP647k17h17_30 (ChainAt.cons partextraP647k17h17_31 (ChainAt.cons partextraP647k17h17_32 (ChainAt.cons partextraP647k17h17_33 (ChainAt.cons partextraP647k17h17_34 (ChainAt.cons partextraP647k17h17_35 (ChainAt.endAt partextraP647k17h17_36)))))))) (ChainAt.cons partextraP647k17h17_37 (ChainAt.cons partextraP647k17h17_38 (ChainAt.cons partextraP647k17h17_39 (ChainAt.cons partextraP647k17h17_40 (ChainAt.cons partextraP647k17h17_41 (ChainAt.cons partextraP647k17h17_42 (ChainAt.endAt partextraP647k17h17_43)))))))

private theorem chainextraP647k17h17_27 : ChainAt false policyextraP647k17h17 17 17 49541 0 33792 :=
  ChainAt.cons partextraP647k17h17_27 (chainextraP647k17h17_28)

private theorem partextraP647k17h17_44 : entry false policyextraP647k17h17 17 17 54974 52746 5 854249 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_45 : entry false policyextraP647k17h17 17 17 52746 51006 5 831159 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_46 : entry false policyextraP647k17h17 17 17 51006 49511 5 812627 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_47 : entry false policyextraP647k17h17 17 17 49511 48299 5 796325 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_48 : entry false policyextraP647k17h17 17 17 48299 47319 5 782837 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_49 : entry false policyextraP647k17h17 17 17 47319 46016 4 771738 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_50 : entry false policyextraP647k17h17 17 17 46016 43418 4 756706 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_51 : entry false policyextraP647k17h17 17 17 43418 38411 4 725704 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_52 : entry false policyextraP647k17h17 17 17 38411 28339 4 661384 33792 67585 = true := by
  decide +kernel

private theorem partextraP647k17h17_53 : entry false policyextraP647k17h17 17 17 28339 6795 4 503978 33792 67585 = true := by
  decide +kernel

private theorem chainextraP647k17h17_54 : ChainAt false policyextraP647k17h17 17 17 6795 33792 67585 :=
  ChainAt.close (by decide +kernel : min 67585 (Maple.exteriorCost 6795) < 33792)

private theorem chainextraP647k17h17_50 : ChainAt false policyextraP647k17h17 17 17 46016 33792 67585 :=
  ChainAt.cons partextraP647k17h17_50 (ChainAt.cons partextraP647k17h17_51 (ChainAt.cons partextraP647k17h17_52 (ChainAt.cons partextraP647k17h17_53 (chainextraP647k17h17_54))))

private theorem chainextraP647k17h17_20 : ChainAt false policyextraP647k17h17 17 17 54974 0 67585 :=
  ChainAt.split (mid:=33792) (ChainAt.cons partextraP647k17h17_21 (ChainAt.cons partextraP647k17h17_22 (ChainAt.cons partextraP647k17h17_23 (ChainAt.cons partextraP647k17h17_24 (ChainAt.cons partextraP647k17h17_25 (ChainAt.cons partextraP647k17h17_26 (chainextraP647k17h17_27))))))) (ChainAt.cons partextraP647k17h17_44 (ChainAt.cons partextraP647k17h17_45 (ChainAt.cons partextraP647k17h17_46 (ChainAt.cons partextraP647k17h17_47 (ChainAt.cons partextraP647k17h17_48 (ChainAt.cons partextraP647k17h17_49 (chainextraP647k17h17_50)))))))

private theorem partextraP647k17h17_55 : entry false policyextraP647k17h17 17 17 63017 59015 4 835411 67585 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_56 : entry false policyextraP647k17h17 17 17 59015 55717 5 787857 67585 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_57 : entry false policyextraP647k17h17 17 17 55717 52236 5 745877 67585 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_58 : entry false policyextraP647k17h17 17 17 52236 48581 5 698163 67585 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_59 : entry false policyextraP647k17h17 17 17 48581 44390 5 643235 67585 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_60 : entry false policyextraP647k17h17 17 17 44390 36798 4 571766 67585 1000000 = true := by
  decide +kernel

private theorem partextraP647k17h17_61 : entry false policyextraP647k17h17 17 17 36798 19245 4 395974 67585 1000000 = true := by
  decide +kernel

private theorem chainextraP647k17h17_62 : ChainAt false policyextraP647k17h17 17 17 19245 67585 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 19245) < 67585)

private theorem chainextraP647k17h17_14 : ChainAt false policyextraP647k17h17 17 17 63017 0 1000000 :=
  ChainAt.split (mid:=67585) (ChainAt.cons partextraP647k17h17_15 (ChainAt.cons partextraP647k17h17_16 (ChainAt.cons partextraP647k17h17_17 (ChainAt.cons partextraP647k17h17_18 (ChainAt.cons partextraP647k17h17_19 (chainextraP647k17h17_20)))))) (ChainAt.cons partextraP647k17h17_55 (ChainAt.cons partextraP647k17h17_56 (ChainAt.cons partextraP647k17h17_57 (ChainAt.cons partextraP647k17h17_58 (ChainAt.cons partextraP647k17h17_59 (ChainAt.cons partextraP647k17h17_60 (ChainAt.cons partextraP647k17h17_61 (chainextraP647k17h17_62))))))))

private theorem chainextraP647k17h17_13 : ChainAt false policyextraP647k17h17 17 17 63248 0 1000000 :=
  ChainAt.cons partextraP647k17h17_13 (chainextraP647k17h17_14)

private theorem coverextraP647k17h17 : Covers false policyextraP647k17h17 17 17 :=
  ChainAt.cons partextraP647k17h17_0 (ChainAt.cons partextraP647k17h17_1 (ChainAt.cons partextraP647k17h17_2 (ChainAt.cons partextraP647k17h17_3 (ChainAt.cons partextraP647k17h17_4 (ChainAt.cons partextraP647k17h17_5 (ChainAt.cons partextraP647k17h17_6 (ChainAt.cons partextraP647k17h17_7 (ChainAt.cons partextraP647k17h17_8 (ChainAt.cons partextraP647k17h17_9 (ChainAt.cons partextraP647k17h17_10 (ChainAt.cons partextraP647k17h17_11 (ChainAt.cons partextraP647k17h17_12 (chainextraP647k17h17_13)))))))))))))

theorem rangeextraP647k17h17 : Section false 647 660 17 17 :=
  section_of (p:=9540) (u:=97692) (P:=36069) coverextraP647k17h17 tollextraP647k17h17 gainextraP647k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
