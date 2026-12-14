module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 763 to 769, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW763k20h20 : Mid.Policy := ⟨763, 769, 8, 5, 8879, 98596, false⟩

private theorem gainW763k20h20 : WorstPoint.Gram.checkGain false 20 43946 763 7 = true := by
  decide +kernel

private theorem tollW763k20h20 : WorstPoint.hitToll policyW763k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW763k20h20_0 : entry false policyW763k20h20 20 20 254000 138685 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_1 : entry false policyW763k20h20 20 20 138685 119507 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_2 : entry false policyW763k20h20 20 20 119507 105131 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_3 : entry false policyW763k20h20 20 20 105131 96236 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_4 : entry false policyW763k20h20 20 20 96236 91115 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_5 : entry false policyW763k20h20 20 20 91115 88188 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_6 : entry false policyW763k20h20 20 20 88188 86737 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_7 : entry false policyW763k20h20 20 20 86737 85561 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_8 : entry false policyW763k20h20 20 20 85561 84964 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_9 : entry false policyW763k20h20 20 20 84964 84689 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_11 : entry false policyW763k20h20 20 20 84689 79981 5 1999 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_12 : entry false policyW763k20h20 20 20 79981 75729 5 1211567 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_13 : entry false policyW763k20h20 20 20 75729 73692 5 1138621 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_14 : entry false policyW763k20h20 20 20 73692 72629 5 1112143 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_15 : entry false policyW763k20h20 20 20 72629 72080 5 1099529 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_16 : entry false policyW763k20h20 20 20 72080 71783 5 1093275 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_17 : entry false policyW763k20h20 20 20 71783 71101 5 1089960 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_18 : entry false policyW763k20h20 20 20 71101 70121 5 1082514 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_19 : entry false policyW763k20h20 20 20 70121 68607 5 1072192 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_20 : entry false policyW763k20h20 20 20 68607 66433 5 1057012 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_21 : entry false policyW763k20h20 20 20 66433 63264 5 1036580 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_22 : entry false policyW763k20h20 20 20 63264 58497 5 1009114 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_23 : entry false policyW763k20h20 20 20 58497 51337 5 970248 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_24 : entry false policyW763k20h20 20 20 51337 40266 5 909108 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_25 : entry false policyW763k20h20 20 20 40266 21631 5 805456 0 93416 = true := by
  decide +kernel

private theorem partW763k20h20_26 : entry false policyW763k20h20 20 20 21631 0 3 591100 0 93416 = true := by
  decide +kernel

private theorem chainW763k20h20_13 : ChainAt false policyW763k20h20 20 20 75729 0 93416 :=
  ChainAt.cons partW763k20h20_13 (ChainAt.cons partW763k20h20_14 (ChainAt.cons partW763k20h20_15 (ChainAt.cons partW763k20h20_16 (ChainAt.cons partW763k20h20_17 (ChainAt.cons partW763k20h20_18 (ChainAt.cons partW763k20h20_19 (ChainAt.cons partW763k20h20_20 (ChainAt.cons partW763k20h20_21 (ChainAt.cons partW763k20h20_22 (ChainAt.cons partW763k20h20_23 (ChainAt.cons partW763k20h20_24 (ChainAt.cons partW763k20h20_25 (ChainAt.endAt partW763k20h20_26)))))))))))))

private theorem partW763k20h20_27 : entry false policyW763k20h20 20 20 84689 83442 5 1999 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_28 : entry false policyW763k20h20 20 20 83442 82703 5 1999 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_29 : entry false policyW763k20h20 20 20 82703 82133 5 1999 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_30 : entry false policyW763k20h20 20 20 82133 80265 5 1278803 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_31 : entry false policyW763k20h20 20 20 80265 78887 5 1218113 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_32 : entry false policyW763k20h20 20 20 78887 77822 5 1189155 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_33 : entry false policyW763k20h20 20 20 77822 77074 5 1170323 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_34 : entry false policyW763k20h20 20 20 77074 76562 5 1158321 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_35 : entry false policyW763k20h20 20 20 76562 76250 5 1150567 93416 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_37 : entry false policyW763k20h20 20 20 76250 74259 5 1146003 93416 129875 = true := by
  decide +kernel

private theorem partW763k20h20_38 : entry false policyW763k20h20 20 20 74259 73176 5 1119181 93416 129875 = true := by
  decide +kernel

private theorem partW763k20h20_39 : entry false policyW763k20h20 20 20 73176 72591 5 1105931 93416 129875 = true := by
  decide +kernel

private theorem partW763k20h20_40 : entry false policyW763k20h20 20 20 72591 72225 5 1099089 93416 129875 = true := by
  decide +kernel

private theorem partW763k20h20_41 : entry false policyW763k20h20 20 20 72225 71998 5 1094911 93416 129875 = true := by
  decide +kernel

private theorem partW763k20h20_43 : entry false policyW763k20h20 20 20 71998 70483 5 1092355 93416 111645 = true := by
  decide +kernel

private theorem partW763k20h20_44 : entry false policyW763k20h20 20 20 70483 68191 5 1075958 93416 111645 = true := by
  decide +kernel

private theorem partW763k20h20_45 : entry false policyW763k20h20 20 20 68191 64688 5 1052986 93416 111645 = true := by
  decide +kernel

private theorem partW763k20h20_46 : entry false policyW763k20h20 20 20 64688 59289 5 1021154 93416 111645 = true := by
  decide +kernel

private theorem partW763k20h20_47 : entry false policyW763k20h20 20 20 59289 50595 5 976774 93416 111645 = true := by
  decide +kernel

private theorem partW763k20h20_48 : entry false policyW763k20h20 20 20 50595 35366 5 902534 93416 111645 = true := by
  decide +kernel

private theorem chainW763k20h20_49 : ChainAt false policyW763k20h20 20 20 35366 93416 111645 :=
  ChainAt.close (by decide +kernel : min 111645 (Maple.exteriorCost 35366) < 93416)

private theorem chainW763k20h20_43 : ChainAt false policyW763k20h20 20 20 71998 93416 111645 :=
  ChainAt.cons partW763k20h20_43 (ChainAt.cons partW763k20h20_44 (ChainAt.cons partW763k20h20_45 (ChainAt.cons partW763k20h20_46 (ChainAt.cons partW763k20h20_47 (ChainAt.cons partW763k20h20_48 (chainW763k20h20_49))))))

private theorem partW763k20h20_50 : entry false policyW763k20h20 20 20 71998 70650 5 1092355 111645 129875 = true := by
  decide +kernel

private theorem partW763k20h20_51 : entry false policyW763k20h20 20 20 70650 68472 5 1077712 111645 129875 = true := by
  decide +kernel

private theorem partW763k20h20_52 : entry false policyW763k20h20 20 20 68472 64998 5 1055698 111645 129875 = true := by
  decide +kernel

private theorem partW763k20h20_53 : entry false policyW763k20h20 20 20 64998 59483 5 1023838 111645 129875 = true := by
  decide +kernel

private theorem partW763k20h20_54 : entry false policyW763k20h20 20 20 59483 49895 5 978366 111645 129875 = true := by
  decide +kernel

private theorem chainW763k20h20_55 : ChainAt false policyW763k20h20 20 20 49895 111645 129875 :=
  ChainAt.close (by decide +kernel : min 129875 (Maple.exteriorCost 49895) < 111645)

private theorem chainW763k20h20_50 : ChainAt false policyW763k20h20 20 20 71998 111645 129875 :=
  ChainAt.cons partW763k20h20_50 (ChainAt.cons partW763k20h20_51 (ChainAt.cons partW763k20h20_52 (ChainAt.cons partW763k20h20_53 (ChainAt.cons partW763k20h20_54 (chainW763k20h20_55)))))

private theorem chainW763k20h20_42 : ChainAt false policyW763k20h20 20 20 71998 93416 129875 :=
  ChainAt.split (mid:=111645) (chainW763k20h20_43) (chainW763k20h20_50)

private theorem partW763k20h20_56 : entry false policyW763k20h20 20 20 76250 74309 5 1146003 129875 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_57 : entry false policyW763k20h20 20 20 74309 72744 5 1119813 129875 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_58 : entry false policyW763k20h20 20 20 72744 71535 5 1100859 129875 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_59 : entry false policyW763k20h20 20 20 71535 69827 5 1087226 129875 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_60 : entry false policyW763k20h20 20 20 69827 66752 5 1069176 129875 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_61 : entry false policyW763k20h20 20 20 66752 61200 5 1039488 129875 1000000 = true := by
  decide +kernel

private theorem partW763k20h20_62 : entry false policyW763k20h20 20 20 61200 49996 5 992346 129875 1000000 = true := by
  decide +kernel

private theorem chainW763k20h20_63 : ChainAt false policyW763k20h20 20 20 49996 129875 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 49996) < 129875)

private theorem chainW763k20h20_62 : ChainAt false policyW763k20h20 20 20 61200 129875 1000000 :=
  ChainAt.cons partW763k20h20_62 (chainW763k20h20_63)

private theorem chainW763k20h20_36 : ChainAt false policyW763k20h20 20 20 76250 93416 1000000 :=
  ChainAt.split (mid:=129875) (ChainAt.cons partW763k20h20_37 (ChainAt.cons partW763k20h20_38 (ChainAt.cons partW763k20h20_39 (ChainAt.cons partW763k20h20_40 (ChainAt.cons partW763k20h20_41 (chainW763k20h20_42)))))) (ChainAt.cons partW763k20h20_56 (ChainAt.cons partW763k20h20_57 (ChainAt.cons partW763k20h20_58 (ChainAt.cons partW763k20h20_59 (ChainAt.cons partW763k20h20_60 (ChainAt.cons partW763k20h20_61 (chainW763k20h20_62)))))))

private theorem chainW763k20h20_29 : ChainAt false policyW763k20h20 20 20 82703 93416 1000000 :=
  ChainAt.cons partW763k20h20_29 (ChainAt.cons partW763k20h20_30 (ChainAt.cons partW763k20h20_31 (ChainAt.cons partW763k20h20_32 (ChainAt.cons partW763k20h20_33 (ChainAt.cons partW763k20h20_34 (ChainAt.cons partW763k20h20_35 (chainW763k20h20_36)))))))

private theorem chainW763k20h20_10 : ChainAt false policyW763k20h20 20 20 84689 0 1000000 :=
  ChainAt.split (mid:=93416) (ChainAt.cons partW763k20h20_11 (ChainAt.cons partW763k20h20_12 (chainW763k20h20_13))) (ChainAt.cons partW763k20h20_27 (ChainAt.cons partW763k20h20_28 (chainW763k20h20_29)))

private theorem coverW763k20h20 : Covers false policyW763k20h20 20 20 :=
  ChainAt.cons partW763k20h20_0 (ChainAt.cons partW763k20h20_1 (ChainAt.cons partW763k20h20_2 (ChainAt.cons partW763k20h20_3 (ChainAt.cons partW763k20h20_4 (ChainAt.cons partW763k20h20_5 (ChainAt.cons partW763k20h20_6 (ChainAt.cons partW763k20h20_7 (ChainAt.cons partW763k20h20_8 (ChainAt.cons partW763k20h20_9 (chainW763k20h20_10))))))))))

theorem rangeW763k20h20 : Section false 763 769 20 20 :=
  section_of (p:=8879) (u:=98596) (P:=43946) coverW763k20h20 tollW763k20h20 gainW763k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
