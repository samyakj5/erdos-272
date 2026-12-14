module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 703 to 714, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP703k18h18 : Mid.Policy := ⟨703, 714, 8, 5, 8986, 97871, false⟩

private theorem gainP703k18h18 : WorstPoint.Gram.checkGain false 18 39105 703 12 = true := by
  decide +kernel

private theorem tollP703k18h18 : WorstPoint.hitToll policyP703k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP703k18h18_0 : entry false policyP703k18h18 18 18 254000 142594 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_1 : entry false policyP703k18h18 18 18 142594 115798 4 1513667 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_2 : entry false policyP703k18h18 18 18 115798 96500 4 1364367 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_3 : entry false policyP703k18h18 18 18 96500 84578 4 1245779 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_4 : entry false policyP703k18h18 18 18 84578 77725 4 1166493 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_5 : entry false policyP703k18h18 18 18 77725 73405 4 1118371 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_6 : entry false policyP703k18h18 18 18 73405 70789 4 1086937 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_7 : entry false policyP703k18h18 18 18 70789 68917 4 1067451 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_8 : entry false policyP703k18h18 18 18 68917 67768 4 1053283 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_9 : entry false policyP703k18h18 18 18 67768 67015 4 1044493 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_10 : entry false policyP703k18h18 18 18 67015 66566 4 1038693 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_11 : entry false policyP703k18h18 18 18 66566 66304 4 1035217 0 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_13 : entry false policyP703k18h18 18 18 66304 62254 5 1033185 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_14 : entry false policyP703k18h18 18 18 62254 59567 5 1001233 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_15 : entry false policyP703k18h18 18 18 59567 57937 5 979457 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_16 : entry false policyP703k18h18 18 18 57937 56936 5 966007 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_17 : entry false policyP703k18h18 18 18 56936 56153 5 957653 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_18 : entry false policyP703k18h18 18 18 56153 55639 5 951067 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_19 : entry false policyP703k18h18 18 18 55639 55343 5 946719 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_20 : entry false policyP703k18h18 18 18 55343 55096 5 944205 0 71403 = true := by
  decide +kernel

private theorem partP703k18h18_22 : entry false policyP703k18h18 18 18 55096 52883 5 942103 0 35701 = true := by
  decide +kernel

private theorem partP703k18h18_23 : entry false policyP703k18h18 18 18 52883 51301 5 923055 0 35701 = true := by
  decide +kernel

private theorem partP703k18h18_24 : entry false policyP703k18h18 18 18 51301 48557 4 909190 0 35701 = true := by
  decide +kernel

private theorem partP703k18h18_25 : entry false policyP703k18h18 18 18 48557 43434 4 884628 0 35701 = true := by
  decide +kernel

private theorem partP703k18h18_26 : entry false policyP703k18h18 18 18 43434 33837 4 836834 0 35701 = true := by
  decide +kernel

private theorem partP703k18h18_27 : entry false policyP703k18h18 18 18 33837 15179 4 738994 0 35701 = true := by
  decide +kernel

private theorem partP703k18h18_28 : entry false policyP703k18h18 18 18 15179 0 2 496014 0 35701 = true := by
  decide +kernel

private theorem chainP703k18h18_27 : ChainAt false policyP703k18h18 18 18 33837 0 35701 :=
  ChainAt.cons partP703k18h18_27 (ChainAt.endAt partP703k18h18_28)

private theorem partP703k18h18_29 : entry false policyP703k18h18 18 18 55096 54199 5 942103 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_30 : entry false policyP703k18h18 18 18 54199 53560 5 934429 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_31 : entry false policyP703k18h18 18 18 53560 52937 4 928922 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_32 : entry false policyP703k18h18 18 18 52937 51763 4 923522 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_33 : entry false policyP703k18h18 18 18 51763 49658 4 913260 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_34 : entry false policyP703k18h18 18 18 49658 45740 4 894564 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_35 : entry false policyP703k18h18 18 18 45740 38481 4 858678 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_36 : entry false policyP703k18h18 18 18 38481 24757 4 787864 35701 71403 = true := by
  decide +kernel

private theorem partP703k18h18_37 : entry false policyP703k18h18 18 18 24757 0 3 632576 35701 71403 = true := by
  decide +kernel

private theorem chainP703k18h18_34 : ChainAt false policyP703k18h18 18 18 49658 35701 71403 :=
  ChainAt.cons partP703k18h18_34 (ChainAt.cons partP703k18h18_35 (ChainAt.cons partP703k18h18_36 (ChainAt.endAt partP703k18h18_37)))

private theorem chainP703k18h18_21 : ChainAt false policyP703k18h18 18 18 55096 0 71403 :=
  ChainAt.split (mid:=35701) (ChainAt.cons partP703k18h18_22 (ChainAt.cons partP703k18h18_23 (ChainAt.cons partP703k18h18_24 (ChainAt.cons partP703k18h18_25 (ChainAt.cons partP703k18h18_26 (chainP703k18h18_27)))))) (ChainAt.cons partP703k18h18_29 (ChainAt.cons partP703k18h18_30 (ChainAt.cons partP703k18h18_31 (ChainAt.cons partP703k18h18_32 (ChainAt.cons partP703k18h18_33 (chainP703k18h18_34))))))

private theorem chainP703k18h18_13 : ChainAt false policyP703k18h18 18 18 66304 0 71403 :=
  ChainAt.cons partP703k18h18_13 (ChainAt.cons partP703k18h18_14 (ChainAt.cons partP703k18h18_15 (ChainAt.cons partP703k18h18_16 (ChainAt.cons partP703k18h18_17 (ChainAt.cons partP703k18h18_18 (ChainAt.cons partP703k18h18_19 (ChainAt.cons partP703k18h18_20 (chainP703k18h18_21))))))))

private theorem partP703k18h18_38 : entry false policyP703k18h18 18 18 66304 64685 5 1033185 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_39 : entry false policyP703k18h18 18 18 64685 63481 5 1020531 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_40 : entry false policyP703k18h18 18 18 63481 62168 5 1011019 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_41 : entry false policyP703k18h18 18 18 62168 61131 5 1000543 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_42 : entry false policyP703k18h18 18 18 61131 60320 5 992189 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_43 : entry false policyP703k18h18 18 18 60320 59692 5 985607 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_44 : entry false policyP703k18h18 18 18 59692 59220 5 980479 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_45 : entry false policyP703k18h18 18 18 59220 58786 5 976609 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_46 : entry false policyP703k18h18 18 18 58786 58332 5 973035 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_47 : entry false policyP703k18h18 18 18 58332 57987 5 969283 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_48 : entry false policyP703k18h18 18 18 57987 57716 5 966421 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_49 : entry false policyP703k18h18 18 18 57716 57236 5 964169 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_50 : entry false policyP703k18h18 18 18 57236 56871 5 960163 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_51 : entry false policyP703k18h18 18 18 56871 56548 5 957107 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_52 : entry false policyP703k18h18 18 18 56548 56262 5 954395 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_53 : entry false policyP703k18h18 18 18 56262 56042 5 951987 71403 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_55 : entry false policyP703k18h18 18 18 56042 54395 5 950129 71403 95295 = true := by
  decide +kernel

private theorem partP703k18h18_56 : entry false policyP703k18h18 18 18 54395 53181 5 936111 71403 95295 = true := by
  decide +kernel

private theorem partP703k18h18_57 : entry false policyP703k18h18 18 18 53181 51172 4 925642 71403 95295 = true := by
  decide +kernel

private theorem partP703k18h18_58 : entry false policyP703k18h18 18 18 51172 47478 4 908050 71403 95295 = true := by
  decide +kernel

private theorem partP703k18h18_59 : entry false policyP703k18h18 18 18 47478 40447 4 874778 71403 95295 = true := by
  decide +kernel

private theorem partP703k18h18_60 : entry false policyP703k18h18 18 18 40447 25982 4 807658 71403 95295 = true := by
  decide +kernel

private theorem chainP703k18h18_61 : ChainAt false policyP703k18h18 18 18 25982 71403 95295 :=
  ChainAt.close (by decide +kernel : min 95295 (Maple.exteriorCost 25982) < 71403)

private theorem partP703k18h18_62 : entry false policyP703k18h18 18 18 56042 53483 5 950129 95295 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_63 : entry false policyP703k18h18 18 18 53483 50184 4 928256 95295 1000000 = true := by
  decide +kernel

private theorem partP703k18h18_64 : entry false policyP703k18h18 18 18 50184 43218 4 899272 95295 1000000 = true := by
  decide +kernel

private theorem chainP703k18h18_65 : ChainAt false policyP703k18h18 18 18 43218 95295 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 43218) < 95295)

private theorem chainP703k18h18_54 : ChainAt false policyP703k18h18 18 18 56042 71403 1000000 :=
  ChainAt.split (mid:=95295) (ChainAt.cons partP703k18h18_55 (ChainAt.cons partP703k18h18_56 (ChainAt.cons partP703k18h18_57 (ChainAt.cons partP703k18h18_58 (ChainAt.cons partP703k18h18_59 (ChainAt.cons partP703k18h18_60 (chainP703k18h18_61))))))) (ChainAt.cons partP703k18h18_62 (ChainAt.cons partP703k18h18_63 (ChainAt.cons partP703k18h18_64 (chainP703k18h18_65))))

private theorem chainP703k18h18_52 : ChainAt false policyP703k18h18 18 18 56548 71403 1000000 :=
  ChainAt.cons partP703k18h18_52 (ChainAt.cons partP703k18h18_53 (chainP703k18h18_54))

private theorem chainP703k18h18_38 : ChainAt false policyP703k18h18 18 18 66304 71403 1000000 :=
  ChainAt.cons partP703k18h18_38 (ChainAt.cons partP703k18h18_39 (ChainAt.cons partP703k18h18_40 (ChainAt.cons partP703k18h18_41 (ChainAt.cons partP703k18h18_42 (ChainAt.cons partP703k18h18_43 (ChainAt.cons partP703k18h18_44 (ChainAt.cons partP703k18h18_45 (ChainAt.cons partP703k18h18_46 (ChainAt.cons partP703k18h18_47 (ChainAt.cons partP703k18h18_48 (ChainAt.cons partP703k18h18_49 (ChainAt.cons partP703k18h18_50 (ChainAt.cons partP703k18h18_51 (chainP703k18h18_52))))))))))))))

private theorem chainP703k18h18_12 : ChainAt false policyP703k18h18 18 18 66304 0 1000000 :=
  ChainAt.split (mid:=71403) (chainP703k18h18_13) (chainP703k18h18_38)

private theorem coverP703k18h18 : Covers false policyP703k18h18 18 18 :=
  ChainAt.cons partP703k18h18_0 (ChainAt.cons partP703k18h18_1 (ChainAt.cons partP703k18h18_2 (ChainAt.cons partP703k18h18_3 (ChainAt.cons partP703k18h18_4 (ChainAt.cons partP703k18h18_5 (ChainAt.cons partP703k18h18_6 (ChainAt.cons partP703k18h18_7 (ChainAt.cons partP703k18h18_8 (ChainAt.cons partP703k18h18_9 (ChainAt.cons partP703k18h18_10 (ChainAt.cons partP703k18h18_11 (chainP703k18h18_12))))))))))))

theorem rangeP703k18h18 : Section false 703 714 18 18 :=
  section_of (p:=8986) (u:=97871) (P:=39105) coverP703k18h18 tollP703k18h18 gainP703k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
