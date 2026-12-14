module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 660, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k17h17 : Mid.Policy := ⟨632, 660, 8, 5, 10083, 100344, false⟩

private theorem gainS632k17h17 : WorstPoint.Gram.checkGain true 17 43070 632 29 = true := by
  decide +kernel

private theorem tollS632k17h17 : WorstPoint.hitToll policyS632k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k17h17_0 : entry true policyS632k17h17 17 17 254000 152240 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_1 : entry true policyS632k17h17 17 17 152240 131571 4 1563919 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_2 : entry true policyS632k17h17 17 17 131571 120881 4 1454111 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_3 : entry true policyS632k17h17 17 17 120881 109620 4 1393919 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_4 : entry true policyS632k17h17 17 17 109620 100937 4 1327559 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_5 : entry true policyS632k17h17 17 17 100937 95375 4 1274025 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_6 : entry true policyS632k17h17 17 17 95375 91706 4 1238515 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_7 : entry true policyS632k17h17 17 17 91706 89464 4 1214521 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_8 : entry true policyS632k17h17 17 17 89464 88164 4 1199623 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_9 : entry true policyS632k17h17 17 17 88164 87331 5 1190899 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_10 : entry true policyS632k17h17 17 17 87331 86629 5 1185275 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_11 : entry true policyS632k17h17 17 17 86629 86081 5 1180515 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_12 : entry true policyS632k17h17 17 17 86081 85578 5 1176785 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_13 : entry true policyS632k17h17 17 17 85578 85229 5 1173351 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_14 : entry true policyS632k17h17 17 17 85229 84960 5 1170963 0 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_16 : entry true policyS632k17h17 17 17 84960 79384 5 1169117 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_17 : entry true policyS632k17h17 17 17 79384 75803 5 1130209 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_18 : entry true policyS632k17h17 17 17 75803 73391 5 1104495 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_19 : entry true policyS632k17h17 17 17 73391 71921 5 1086833 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_20 : entry true policyS632k17h17 17 17 71921 70893 5 1075925 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_21 : entry true policyS632k17h17 17 17 70893 70288 5 1068231 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_22 : entry true policyS632k17h17 17 17 70288 69945 5 1063677 0 93749 = true := by
  decide +kernel

private theorem partS632k17h17_24 : entry true policyS632k17h17 17 17 69945 66822 5 1061087 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_25 : entry true policyS632k17h17 17 17 66822 64716 5 1037201 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_26 : entry true policyS632k17h17 17 17 64716 63376 5 1020775 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_27 : entry true policyS632k17h17 17 17 63376 62468 5 1010185 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_28 : entry true policyS632k17h17 17 17 62468 61908 5 1002945 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_29 : entry true policyS632k17h17 17 17 61908 61519 5 998455 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_30 : entry true policyS632k17h17 17 17 61519 61291 5 995323 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_31 : entry true policyS632k17h17 17 17 61291 60950 4 993482 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_32 : entry true policyS632k17h17 17 17 60950 60385 4 990724 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_33 : entry true policyS632k17h17 17 17 60385 59409 4 986136 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_34 : entry true policyS632k17h17 17 17 59409 57785 4 978160 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_35 : entry true policyS632k17h17 17 17 57785 55080 4 964742 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_36 : entry true policyS632k17h17 17 17 55080 50464 4 941966 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_37 : entry true policyS632k17h17 17 17 50464 42557 4 901768 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_38 : entry true policyS632k17h17 17 17 42557 28674 4 828374 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_39 : entry true policyS632k17h17 17 17 28674 3534 4 680536 0 46874 = true := by
  decide +kernel

private theorem partS632k17h17_40 : entry true policyS632k17h17 17 17 3534 0 2 240990 0 46874 = true := by
  decide +kernel

private theorem chainS632k17h17_27 : ChainAt true policyS632k17h17 17 17 63376 0 46874 :=
  ChainAt.cons partS632k17h17_27 (ChainAt.cons partS632k17h17_28 (ChainAt.cons partS632k17h17_29 (ChainAt.cons partS632k17h17_30 (ChainAt.cons partS632k17h17_31 (ChainAt.cons partS632k17h17_32 (ChainAt.cons partS632k17h17_33 (ChainAt.cons partS632k17h17_34 (ChainAt.cons partS632k17h17_35 (ChainAt.cons partS632k17h17_36 (ChainAt.cons partS632k17h17_37 (ChainAt.cons partS632k17h17_38 (ChainAt.cons partS632k17h17_39 (ChainAt.endAt partS632k17h17_40)))))))))))))

private theorem partS632k17h17_41 : entry true policyS632k17h17 17 17 69945 66866 5 964657 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_42 : entry true policyS632k17h17 17 17 66866 64532 5 935791 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_43 : entry true policyS632k17h17 17 17 64532 62965 5 913227 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_44 : entry true policyS632k17h17 17 17 62965 61769 5 897723 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_45 : entry true policyS632k17h17 17 17 61769 60887 5 885683 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_46 : entry true policyS632k17h17 17 17 60887 60298 5 876687 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_47 : entry true policyS632k17h17 17 17 60298 59635 4 870618 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_48 : entry true policyS632k17h17 17 17 59635 58538 4 863732 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_49 : entry true policyS632k17h17 17 17 58538 56736 4 852200 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_50 : entry true policyS632k17h17 17 17 56736 53641 4 832866 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_51 : entry true policyS632k17h17 17 17 53641 48336 4 798414 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_52 : entry true policyS632k17h17 17 17 48336 39271 4 735050 46874 93749 = true := by
  decide +kernel

private theorem partS632k17h17_53 : entry true policyS632k17h17 17 17 39271 22260 4 608938 46874 93749 = true := by
  decide +kernel

private theorem chainS632k17h17_54 : ChainAt true policyS632k17h17 17 17 22260 46874 93749 :=
  ChainAt.close (by decide +kernel : min 93749 (Maple.exteriorCost 22260) < 46874)

private theorem chainS632k17h17_44 : ChainAt true policyS632k17h17 17 17 62965 46874 93749 :=
  ChainAt.cons partS632k17h17_44 (ChainAt.cons partS632k17h17_45 (ChainAt.cons partS632k17h17_46 (ChainAt.cons partS632k17h17_47 (ChainAt.cons partS632k17h17_48 (ChainAt.cons partS632k17h17_49 (ChainAt.cons partS632k17h17_50 (ChainAt.cons partS632k17h17_51 (ChainAt.cons partS632k17h17_52 (ChainAt.cons partS632k17h17_53 (chainS632k17h17_54))))))))))

private theorem chainS632k17h17_23 : ChainAt true policyS632k17h17 17 17 69945 0 93749 :=
  ChainAt.split (mid:=46874) (ChainAt.cons partS632k17h17_24 (ChainAt.cons partS632k17h17_25 (ChainAt.cons partS632k17h17_26 (chainS632k17h17_27)))) (ChainAt.cons partS632k17h17_41 (ChainAt.cons partS632k17h17_42 (ChainAt.cons partS632k17h17_43 (chainS632k17h17_44))))

private theorem partS632k17h17_55 : entry true policyS632k17h17 17 17 84960 79250 5 993523 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_56 : entry true policyS632k17h17 17 17 79250 74103 5 934449 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_57 : entry true policyS632k17h17 17 17 74103 69304 5 876857 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_58 : entry true policyS632k17h17 17 17 69304 64764 5 818417 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_59 : entry true policyS632k17h17 17 17 64764 60379 5 757611 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_60 : entry true policyS632k17h17 17 17 60379 55798 5 691925 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_61 : entry true policyS632k17h17 17 17 55798 48958 4 612518 93749 1000000 = true := by
  decide +kernel

private theorem partS632k17h17_62 : entry true policyS632k17h17 17 17 48958 34317 5 452408 93749 1000000 = true := by
  decide +kernel

private theorem chainS632k17h17_63 : ChainAt true policyS632k17h17 17 17 34317 93749 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34317) < 93749)

private theorem chainS632k17h17_15 : ChainAt true policyS632k17h17 17 17 84960 0 1000000 :=
  ChainAt.split (mid:=93749) (ChainAt.cons partS632k17h17_16 (ChainAt.cons partS632k17h17_17 (ChainAt.cons partS632k17h17_18 (ChainAt.cons partS632k17h17_19 (ChainAt.cons partS632k17h17_20 (ChainAt.cons partS632k17h17_21 (ChainAt.cons partS632k17h17_22 (chainS632k17h17_23)))))))) (ChainAt.cons partS632k17h17_55 (ChainAt.cons partS632k17h17_56 (ChainAt.cons partS632k17h17_57 (ChainAt.cons partS632k17h17_58 (ChainAt.cons partS632k17h17_59 (ChainAt.cons partS632k17h17_60 (ChainAt.cons partS632k17h17_61 (ChainAt.cons partS632k17h17_62 (chainS632k17h17_63)))))))))

private theorem chainS632k17h17_13 : ChainAt true policyS632k17h17 17 17 85578 0 1000000 :=
  ChainAt.cons partS632k17h17_13 (ChainAt.cons partS632k17h17_14 (chainS632k17h17_15))

private theorem coverS632k17h17 : Covers true policyS632k17h17 17 17 :=
  ChainAt.cons partS632k17h17_0 (ChainAt.cons partS632k17h17_1 (ChainAt.cons partS632k17h17_2 (ChainAt.cons partS632k17h17_3 (ChainAt.cons partS632k17h17_4 (ChainAt.cons partS632k17h17_5 (ChainAt.cons partS632k17h17_6 (ChainAt.cons partS632k17h17_7 (ChainAt.cons partS632k17h17_8 (ChainAt.cons partS632k17h17_9 (ChainAt.cons partS632k17h17_10 (ChainAt.cons partS632k17h17_11 (ChainAt.cons partS632k17h17_12 (chainS632k17h17_13)))))))))))))

theorem rangeS632k17h17 : Section true 632 660 17 17 :=
  section_of (p:=10083) (u:=100344) (P:=43070) coverS632k17h17 tollS632k17h17 gainS632k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
