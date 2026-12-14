module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 755 to 769, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW755k18h18 : Mid.Policy := ⟨755, 769, 8, 5, 8393, 97082, false⟩

private theorem gainW755k18h18 : WorstPoint.Gram.checkGain false 18 39289 755 15 = true := by
  decide +kernel

private theorem tollW755k18h18 : WorstPoint.hitToll policyW755k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW755k18h18_0 : entry false policyW755k18h18 18 18 254000 133779 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_1 : entry false policyW755k18h18 18 18 133779 111403 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_2 : entry false policyW755k18h18 18 18 111403 93571 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_3 : entry false policyW755k18h18 18 18 93571 83692 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_4 : entry false policyW755k18h18 18 18 83692 78036 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_5 : entry false policyW755k18h18 18 18 78036 72141 4 1173925 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_6 : entry false policyW755k18h18 18 18 72141 67940 4 1093961 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_7 : entry false policyW755k18h18 18 18 67940 64990 5 1050585 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_8 : entry false policyW755k18h18 18 18 64990 62516 5 1023769 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_9 : entry false policyW755k18h18 18 18 62516 60681 5 1002969 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_10 : entry false policyW755k18h18 18 18 60681 59405 5 988143 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_11 : entry false policyW755k18h18 18 18 59405 58154 5 977727 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_12 : entry false policyW755k18h18 18 18 58154 57272 5 967407 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_13 : entry false policyW755k18h18 18 18 57272 56684 5 960065 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_14 : entry false policyW755k18h18 18 18 56684 56237 5 955139 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_15 : entry false policyW755k18h18 18 18 56237 55929 5 951375 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_16 : entry false policyW755k18h18 18 18 55929 55709 5 948775 0 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_18 : entry false policyW755k18h18 18 18 55709 52243 5 946913 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_19 : entry false policyW755k18h18 18 18 52243 49759 5 917071 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_20 : entry false policyW755k18h18 18 18 49759 47915 5 895071 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_21 : entry false policyW755k18h18 18 18 47915 46600 5 878381 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_22 : entry false policyW755k18h18 18 18 46600 45548 5 866283 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_23 : entry false policyW755k18h18 18 18 45548 44773 5 856481 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_24 : entry false policyW755k18h18 18 18 44773 44246 5 849187 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_25 : entry false policyW755k18h18 18 18 44246 43777 5 844191 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_26 : entry false policyW755k18h18 18 18 43777 43413 5 839721 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_27 : entry false policyW755k18h18 18 18 43413 43095 5 836233 0 59216 = true := by
  decide +kernel

private theorem partW755k18h18_29 : entry false policyW755k18h18 18 18 43095 41156 5 833175 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_30 : entry false policyW755k18h18 18 18 41156 39723 5 814279 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_31 : entry false policyW755k18h18 18 18 39723 38112 4 800026 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_32 : entry false policyW755k18h18 18 18 38112 34886 4 783692 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_33 : entry false policyW755k18h18 18 18 34886 28302 4 749912 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_34 : entry false policyW755k18h18 18 18 28302 14342 4 675728 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_35 : entry false policyW755k18h18 18 18 14342 0 3 481834 0 29608 = true := by
  decide +kernel

private theorem partW755k18h18_36 : entry false policyW755k18h18 18 18 43095 42033 5 833175 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_37 : entry false policyW755k18h18 18 18 42033 41274 5 822881 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_38 : entry false policyW755k18h18 18 18 41274 40656 5 815443 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_39 : entry false policyW755k18h18 18 18 40656 40149 5 809335 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_40 : entry false policyW755k18h18 18 18 40149 39739 5 804291 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_41 : entry false policyW755k18h18 18 18 39739 38983 4 800186 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_42 : entry false policyW755k18h18 18 18 38983 37412 4 792566 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_43 : entry false policyW755k18h18 18 18 37412 34253 4 776488 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_44 : entry false policyW755k18h18 18 18 34253 27729 4 743104 29608 59216 = true := by
  decide +kernel

private theorem partW755k18h18_45 : entry false policyW755k18h18 18 18 27729 13545 4 668882 29608 59216 = true := by
  decide +kernel

private theorem chainW755k18h18_46 : ChainAt false policyW755k18h18 18 18 13545 29608 59216 :=
  ChainAt.close (by decide +kernel : min 59216 (Maple.exteriorCost 13545) < 29608)

private theorem chainW755k18h18_28 : ChainAt false policyW755k18h18 18 18 43095 0 59216 :=
  ChainAt.split (mid:=29608) (ChainAt.cons partW755k18h18_29 (ChainAt.cons partW755k18h18_30 (ChainAt.cons partW755k18h18_31 (ChainAt.cons partW755k18h18_32 (ChainAt.cons partW755k18h18_33 (ChainAt.cons partW755k18h18_34 (ChainAt.endAt partW755k18h18_35))))))) (ChainAt.cons partW755k18h18_36 (ChainAt.cons partW755k18h18_37 (ChainAt.cons partW755k18h18_38 (ChainAt.cons partW755k18h18_39 (ChainAt.cons partW755k18h18_40 (ChainAt.cons partW755k18h18_41 (ChainAt.cons partW755k18h18_42 (ChainAt.cons partW755k18h18_43 (ChainAt.cons partW755k18h18_44 (ChainAt.cons partW755k18h18_45 (chainW755k18h18_46)))))))))))

private theorem chainW755k18h18_27 : ChainAt false policyW755k18h18 18 18 43413 0 59216 :=
  ChainAt.cons partW755k18h18_27 (chainW755k18h18_28)

private theorem partW755k18h18_47 : entry false policyW755k18h18 18 18 55709 54022 5 946913 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_48 : entry false policyW755k18h18 18 18 54022 52545 5 932507 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_49 : entry false policyW755k18h18 18 18 52545 51042 5 919709 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_50 : entry false policyW755k18h18 18 18 51042 49655 5 906501 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_51 : entry false policyW755k18h18 18 18 49655 48311 5 894139 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_52 : entry false policyW755k18h18 18 18 48311 47094 5 881993 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_53 : entry false policyW755k18h18 18 18 47094 45825 5 870849 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_54 : entry false policyW755k18h18 18 18 45825 44638 5 859073 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_55 : entry false policyW755k18h18 18 18 44638 43491 5 847911 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_56 : entry false policyW755k18h18 18 18 43491 42315 5 836981 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_57 : entry false policyW755k18h18 18 18 42315 41099 5 825627 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_58 : entry false policyW755k18h18 18 18 41099 39807 5 813717 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_59 : entry false policyW755k18h18 18 18 39807 38370 5 800869 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_60 : entry false policyW755k18h18 18 18 38370 35583 4 786332 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_61 : entry false policyW755k18h18 18 18 35583 29306 4 757340 59216 1000000 = true := by
  decide +kernel

private theorem partW755k18h18_62 : entry false policyW755k18h18 18 18 29306 14339 4 687560 59216 1000000 = true := by
  decide +kernel

private theorem chainW755k18h18_63 : ChainAt false policyW755k18h18 18 18 14339 59216 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 14339) < 59216)

private theorem chainW755k18h18_56 : ChainAt false policyW755k18h18 18 18 43491 59216 1000000 :=
  ChainAt.cons partW755k18h18_56 (ChainAt.cons partW755k18h18_57 (ChainAt.cons partW755k18h18_58 (ChainAt.cons partW755k18h18_59 (ChainAt.cons partW755k18h18_60 (ChainAt.cons partW755k18h18_61 (ChainAt.cons partW755k18h18_62 (chainW755k18h18_63)))))))

private theorem chainW755k18h18_17 : ChainAt false policyW755k18h18 18 18 55709 0 1000000 :=
  ChainAt.split (mid:=59216) (ChainAt.cons partW755k18h18_18 (ChainAt.cons partW755k18h18_19 (ChainAt.cons partW755k18h18_20 (ChainAt.cons partW755k18h18_21 (ChainAt.cons partW755k18h18_22 (ChainAt.cons partW755k18h18_23 (ChainAt.cons partW755k18h18_24 (ChainAt.cons partW755k18h18_25 (ChainAt.cons partW755k18h18_26 (chainW755k18h18_27)))))))))) (ChainAt.cons partW755k18h18_47 (ChainAt.cons partW755k18h18_48 (ChainAt.cons partW755k18h18_49 (ChainAt.cons partW755k18h18_50 (ChainAt.cons partW755k18h18_51 (ChainAt.cons partW755k18h18_52 (ChainAt.cons partW755k18h18_53 (ChainAt.cons partW755k18h18_54 (ChainAt.cons partW755k18h18_55 (chainW755k18h18_56))))))))))

private theorem chainW755k18h18_13 : ChainAt false policyW755k18h18 18 18 57272 0 1000000 :=
  ChainAt.cons partW755k18h18_13 (ChainAt.cons partW755k18h18_14 (ChainAt.cons partW755k18h18_15 (ChainAt.cons partW755k18h18_16 (chainW755k18h18_17))))

private theorem coverW755k18h18 : Covers false policyW755k18h18 18 18 :=
  ChainAt.cons partW755k18h18_0 (ChainAt.cons partW755k18h18_1 (ChainAt.cons partW755k18h18_2 (ChainAt.cons partW755k18h18_3 (ChainAt.cons partW755k18h18_4 (ChainAt.cons partW755k18h18_5 (ChainAt.cons partW755k18h18_6 (ChainAt.cons partW755k18h18_7 (ChainAt.cons partW755k18h18_8 (ChainAt.cons partW755k18h18_9 (ChainAt.cons partW755k18h18_10 (ChainAt.cons partW755k18h18_11 (ChainAt.cons partW755k18h18_12 (chainW755k18h18_13)))))))))))))

theorem rangeW755k18h18 : Section false 755 769 18 18 :=
  section_of (p:=8393) (u:=97082) (P:=39289) coverW755k18h18 tollW755k18h18 gainW755k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
