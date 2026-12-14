module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 748 to 754, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW748k18h18 : Mid.Policy := ⟨748, 754, 8, 5, 8432, 97446, false⟩

private theorem gainW748k18h18 : WorstPoint.Gram.checkGain false 18 39723 748 7 = true := by
  decide +kernel

private theorem tollW748k18h18 : WorstPoint.hitToll policyW748k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW748k18h18_0 : entry false policyW748k18h18 18 18 254000 133524 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_1 : entry false policyW748k18h18 18 18 133524 111435 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_2 : entry false policyW748k18h18 18 18 111435 93831 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_3 : entry false policyW748k18h18 18 18 93831 84010 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_4 : entry false policyW748k18h18 18 18 84010 78510 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_5 : entry false policyW748k18h18 18 18 78510 72683 4 1182215 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_6 : entry false policyW748k18h18 18 18 72683 68678 5 1100153 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_7 : entry false policyW748k18h18 18 18 68678 65536 5 1057705 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_8 : entry false policyW748k18h18 18 18 65536 63085 5 1028553 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_9 : entry false policyW748k18h18 18 18 63085 61298 5 1007633 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_10 : entry false policyW748k18h18 18 18 61298 59774 5 993139 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_11 : entry false policyW748k18h18 18 18 59774 58654 5 980751 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_12 : entry false policyW748k18h18 18 18 58654 57875 5 971545 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_13 : entry false policyW748k18h18 18 18 57875 57323 5 965091 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_14 : entry false policyW748k18h18 18 18 57323 56961 5 960491 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_15 : entry false policyW748k18h18 18 18 56961 56702 5 957463 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_16 : entry false policyW748k18h18 18 18 56702 56442 5 955289 0 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_18 : entry false policyW748k18h18 18 18 56442 52931 5 953103 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_19 : entry false policyW748k18h18 18 18 52931 50534 5 923071 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_20 : entry false policyW748k18h18 18 18 50534 48763 5 901993 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_21 : entry false policyW748k18h18 18 18 48763 47511 5 886095 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_22 : entry false policyW748k18h18 18 18 47511 46520 5 874683 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_23 : entry false policyW748k18h18 18 18 46520 45823 5 865541 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_24 : entry false policyW748k18h18 18 18 45823 45309 5 859055 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_25 : entry false policyW748k18h18 18 18 45309 44843 5 854239 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_26 : entry false policyW748k18h18 18 18 44843 44547 5 849849 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_27 : entry false policyW748k18h18 18 18 44547 44315 5 847049 0 60048 = true := by
  decide +kernel

private theorem partW748k18h18_29 : entry false policyW748k18h18 18 18 44315 42386 5 844847 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_30 : entry false policyW748k18h18 18 18 42386 40975 5 826317 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_31 : entry false policyW748k18h18 18 18 40975 38993 4 812492 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_32 : entry false policyW748k18h18 18 18 38993 35115 4 792666 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_33 : entry false policyW748k18h18 18 18 35115 27248 4 752360 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_34 : entry false policyW748k18h18 18 18 27248 10753 4 663080 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_35 : entry false policyW748k18h18 18 18 10753 0 2 417588 0 30024 = true := by
  decide +kernel

private theorem partW748k18h18_36 : entry false policyW748k18h18 18 18 44315 43329 5 844847 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_37 : entry false policyW748k18h18 18 18 43329 42544 5 835427 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_38 : entry false policyW748k18h18 18 18 42544 41976 5 827849 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_39 : entry false policyW748k18h18 18 18 41976 41535 5 822323 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_40 : entry false policyW748k18h18 18 18 41535 41010 4 818006 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_41 : entry false policyW748k18h18 18 18 41010 39928 4 812838 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_42 : entry false policyW748k18h18 18 18 39928 37756 4 802080 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_43 : entry false policyW748k18h18 18 18 37756 33446 4 780038 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_44 : entry false policyW748k18h18 18 18 33446 24547 4 734330 30024 60048 = true := by
  decide +kernel

private theorem partW748k18h18_45 : entry false policyW748k18h18 18 18 24547 4685 4 629500 30024 60048 = true := by
  decide +kernel

private theorem chainW748k18h18_46 : ChainAt false policyW748k18h18 18 18 4685 30024 60048 :=
  ChainAt.close (by decide +kernel : min 60048 (Maple.exteriorCost 4685) < 30024)

private theorem chainW748k18h18_28 : ChainAt false policyW748k18h18 18 18 44315 0 60048 :=
  ChainAt.split (mid:=30024) (ChainAt.cons partW748k18h18_29 (ChainAt.cons partW748k18h18_30 (ChainAt.cons partW748k18h18_31 (ChainAt.cons partW748k18h18_32 (ChainAt.cons partW748k18h18_33 (ChainAt.cons partW748k18h18_34 (ChainAt.endAt partW748k18h18_35))))))) (ChainAt.cons partW748k18h18_36 (ChainAt.cons partW748k18h18_37 (ChainAt.cons partW748k18h18_38 (ChainAt.cons partW748k18h18_39 (ChainAt.cons partW748k18h18_40 (ChainAt.cons partW748k18h18_41 (ChainAt.cons partW748k18h18_42 (ChainAt.cons partW748k18h18_43 (ChainAt.cons partW748k18h18_44 (ChainAt.cons partW748k18h18_45 (chainW748k18h18_46)))))))))))

private theorem chainW748k18h18_27 : ChainAt false policyW748k18h18 18 18 44547 0 60048 :=
  ChainAt.cons partW748k18h18_27 (chainW748k18h18_28)

private theorem partW748k18h18_47 : entry false policyW748k18h18 18 18 56442 54725 5 953103 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_48 : entry false policyW748k18h18 18 18 54725 53142 5 938537 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_49 : entry false policyW748k18h18 18 18 53142 51767 5 924903 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_50 : entry false policyW748k18h18 18 18 51767 50487 5 912897 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_51 : entry false policyW748k18h18 18 18 50487 49272 5 901575 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_52 : entry false policyW748k18h18 18 18 49272 48166 5 890693 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_53 : entry false policyW748k18h18 18 18 48166 47017 5 880673 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_54 : entry false policyW748k18h18 18 18 47017 45987 5 870139 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_55 : entry false policyW748k18h18 18 18 45987 44993 5 860585 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_56 : entry false policyW748k18h18 18 18 44993 43990 5 851265 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_57 : entry false policyW748k18h18 18 18 43990 42933 5 841753 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_58 : entry false policyW748k18h18 18 18 42933 41901 5 831613 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_59 : entry false policyW748k18h18 18 18 41901 40830 5 821591 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_60 : entry false policyW748k18h18 18 18 40830 39389 4 811058 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_61 : entry false policyW748k18h18 18 18 39389 36233 4 796668 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_62 : entry false policyW748k18h18 18 18 36233 29234 4 764200 60048 1000000 = true := by
  decide +kernel

private theorem partW748k18h18_63 : entry false policyW748k18h18 18 18 29234 12763 4 686720 60048 1000000 = true := by
  decide +kernel

private theorem chainW748k18h18_64 : ChainAt false policyW748k18h18 18 18 12763 60048 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 12763) < 60048)

private theorem chainW748k18h18_56 : ChainAt false policyW748k18h18 18 18 44993 60048 1000000 :=
  ChainAt.cons partW748k18h18_56 (ChainAt.cons partW748k18h18_57 (ChainAt.cons partW748k18h18_58 (ChainAt.cons partW748k18h18_59 (ChainAt.cons partW748k18h18_60 (ChainAt.cons partW748k18h18_61 (ChainAt.cons partW748k18h18_62 (ChainAt.cons partW748k18h18_63 (chainW748k18h18_64))))))))

private theorem chainW748k18h18_17 : ChainAt false policyW748k18h18 18 18 56442 0 1000000 :=
  ChainAt.split (mid:=60048) (ChainAt.cons partW748k18h18_18 (ChainAt.cons partW748k18h18_19 (ChainAt.cons partW748k18h18_20 (ChainAt.cons partW748k18h18_21 (ChainAt.cons partW748k18h18_22 (ChainAt.cons partW748k18h18_23 (ChainAt.cons partW748k18h18_24 (ChainAt.cons partW748k18h18_25 (ChainAt.cons partW748k18h18_26 (chainW748k18h18_27)))))))))) (ChainAt.cons partW748k18h18_47 (ChainAt.cons partW748k18h18_48 (ChainAt.cons partW748k18h18_49 (ChainAt.cons partW748k18h18_50 (ChainAt.cons partW748k18h18_51 (ChainAt.cons partW748k18h18_52 (ChainAt.cons partW748k18h18_53 (ChainAt.cons partW748k18h18_54 (ChainAt.cons partW748k18h18_55 (chainW748k18h18_56))))))))))

private theorem chainW748k18h18_13 : ChainAt false policyW748k18h18 18 18 57875 0 1000000 :=
  ChainAt.cons partW748k18h18_13 (ChainAt.cons partW748k18h18_14 (ChainAt.cons partW748k18h18_15 (ChainAt.cons partW748k18h18_16 (chainW748k18h18_17))))

private theorem coverW748k18h18 : Covers false policyW748k18h18 18 18 :=
  ChainAt.cons partW748k18h18_0 (ChainAt.cons partW748k18h18_1 (ChainAt.cons partW748k18h18_2 (ChainAt.cons partW748k18h18_3 (ChainAt.cons partW748k18h18_4 (ChainAt.cons partW748k18h18_5 (ChainAt.cons partW748k18h18_6 (ChainAt.cons partW748k18h18_7 (ChainAt.cons partW748k18h18_8 (ChainAt.cons partW748k18h18_9 (ChainAt.cons partW748k18h18_10 (ChainAt.cons partW748k18h18_11 (ChainAt.cons partW748k18h18_12 (chainW748k18h18_13)))))))))))))

theorem rangeW748k18h18 : Section false 748 754 18 18 :=
  section_of (p:=8432) (u:=97446) (P:=39723) coverW748k18h18 tollW748k18h18 gainW748k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
