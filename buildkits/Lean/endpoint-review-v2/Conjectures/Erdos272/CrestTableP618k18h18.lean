module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 618 to 631, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP618k18h18 : Mid.Policy := ⟨618, 631, 8, 5, 9842, 98738, false⟩

private theorem gainP618k18h18 : WorstPoint.Gram.checkGain false 18 37351 618 14 = true := by
  decide +kernel

private theorem tollP618k18h18 : WorstPoint.crestToll policyP618k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP618k18h18_0 : entry false policyP618k18h18 18 18 254000 162447 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_1 : entry false policyP618k18h18 18 18 162447 137650 4 1615701 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_2 : entry false policyP618k18h18 18 18 137650 125198 4 1487561 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_3 : entry false policyP618k18h18 18 18 125198 118994 4 1418845 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_4 : entry false policyP618k18h18 18 18 118994 109277 4 1383333 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_5 : entry false policyP618k18h18 18 18 109277 102527 4 1325795 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_6 : entry false policyP618k18h18 18 18 102527 98344 4 1284305 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_7 : entry false policyP618k18h18 18 18 98344 95673 4 1257905 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_8 : entry false policyP618k18h18 18 18 95673 94179 4 1240755 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_9 : entry false policyP618k18h18 18 18 94179 93240 5 1231055 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_10 : entry false policyP618k18h18 18 18 93240 92390 5 1224921 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_11 : entry false policyP618k18h18 18 18 92390 91777 5 1219341 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_12 : entry false policyP618k18h18 18 18 91777 91356 5 1215301 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_13 : entry false policyP618k18h18 18 18 91356 91053 5 1212519 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_14 : entry false policyP618k18h18 18 18 91053 90733 5 1210511 0 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_16 : entry false policyP618k18h18 18 18 90733 84848 5 1208389 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_17 : entry false policyP618k18h18 18 18 84848 81193 5 1168659 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_18 : entry false policyP618k18h18 18 18 81193 79137 5 1143287 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_19 : entry false policyP618k18h18 18 18 79137 77551 5 1128763 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_20 : entry false policyP618k18h18 18 18 77551 76584 5 1117431 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_21 : entry false policyP618k18h18 18 18 76584 76068 5 1110465 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_22 : entry false policyP618k18h18 18 18 76068 75727 5 1106729 0 100918 = true := by
  decide +kernel

private theorem partP618k18h18_24 : entry false policyP618k18h18 18 18 75727 72529 5 1104253 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_25 : entry false policyP618k18h18 18 18 72529 70655 5 1080761 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_26 : entry false policyP618k18h18 18 18 70655 68943 4 785673852424 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_27 : entry false policyP618k18h18 18 18 68943 66674 4 792969846758 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_28 : entry false policyP618k18h18 18 18 66674 63630 4 802681839044 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_29 : entry false policyP618k18h18 18 18 63630 59487 4 815791828300 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_30 : entry false policyP618k18h18 18 18 59487 53934 4 833787812896 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_31 : entry false policyP618k18h18 18 18 53934 46487 4 858185790642 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_32 : entry false policyP618k18h18 18 18 46487 34839 4 865944 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_33 : entry false policyP618k18h18 18 18 34839 15005 4 750120 0 50459 = true := by
  decide +kernel

private theorem partP618k18h18_34 : entry false policyP618k18h18 18 18 15005 0 2 493490 0 50459 = true := by
  decide +kernel

private theorem chainP618k18h18_27 : ChainAt false policyP618k18h18 18 18 68943 0 50459 :=
  ChainAt.cons partP618k18h18_27 (ChainAt.cons partP618k18h18_28 (ChainAt.cons partP618k18h18_29 (ChainAt.cons partP618k18h18_30 (ChainAt.cons partP618k18h18_31 (ChainAt.cons partP618k18h18_32 (ChainAt.cons partP618k18h18_33 (ChainAt.endAt partP618k18h18_34)))))))

private theorem partP618k18h18_35 : entry false policyP618k18h18 18 18 75727 72815 5 1008943 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_36 : entry false policyP618k18h18 18 18 72815 70979 5 982811 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_37 : entry false policyP618k18h18 18 18 70979 69485 5 965927 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_38 : entry false policyP618k18h18 18 18 69485 68545 5 951939 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_39 : entry false policyP618k18h18 18 18 68545 67916 5 943019 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_40 : entry false policyP618k18h18 18 18 67916 67516 5 936997 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_41 : entry false policyP618k18h18 18 18 67516 67234 5 933145 50459 100918 = true := by
  decide +kernel

private theorem partP618k18h18_43 : entry false policyP618k18h18 18 18 67234 63421 4 608051538468 50459 75688 = true := by
  decide +kernel

private theorem partP618k18h18_44 : entry false policyP618k18h18 18 18 63421 58122 4 623971516592 50459 75688 = true := by
  decide +kernel

private theorem partP618k18h18_45 : entry false policyP618k18h18 18 18 58122 50801 4 646319483184 50459 75688 = true := by
  decide +kernel

private theorem partP618k18h18_46 : entry false policyP618k18h18 18 18 50801 40592 4 677637429620 50459 75688 = true := by
  decide +kernel

private theorem partP618k18h18_47 : entry false policyP618k18h18 18 18 40592 24152 4 610378 50459 75688 = true := by
  decide +kernel

private theorem chainP618k18h18_48 : ChainAt false policyP618k18h18 18 18 24152 50459 75688 :=
  ChainAt.close (by decide +kernel : min 75688 (Maple.exteriorCost 24152) < 50459)

private theorem partP618k18h18_49 : entry false policyP618k18h18 18 18 67234 64652 5 857137 75688 100918 = true := by
  decide +kernel

private theorem partP618k18h18_50 : entry false policyP618k18h18 18 18 64652 62211 4 524279351358 75688 100918 = true := by
  decide +kernel

private theorem partP618k18h18_51 : entry false policyP618k18h18 18 18 62211 58841 4 534369331740 75688 100918 = true := by
  decide +kernel

private theorem partP618k18h18_52 : entry false policyP618k18h18 18 18 58841 54111 4 548385302326 75688 100918 = true := by
  decide +kernel

private theorem partP618k18h18_53 : entry false policyP618k18h18 18 18 54111 47275 4 687040 75688 100918 = true := by
  decide +kernel

private theorem partP618k18h18_54 : entry false policyP618k18h18 18 18 47275 35200 4 571794 75688 100918 = true := by
  decide +kernel

private theorem chainP618k18h18_55 : ChainAt false policyP618k18h18 18 18 35200 75688 100918 :=
  ChainAt.close (by decide +kernel : min 100918 (Maple.exteriorCost 35200) < 75688)

private theorem chainP618k18h18_42 : ChainAt false policyP618k18h18 18 18 67234 50459 100918 :=
  ChainAt.split (mid:=75688) (ChainAt.cons partP618k18h18_43 (ChainAt.cons partP618k18h18_44 (ChainAt.cons partP618k18h18_45 (ChainAt.cons partP618k18h18_46 (ChainAt.cons partP618k18h18_47 (chainP618k18h18_48)))))) (ChainAt.cons partP618k18h18_49 (ChainAt.cons partP618k18h18_50 (ChainAt.cons partP618k18h18_51 (ChainAt.cons partP618k18h18_52 (ChainAt.cons partP618k18h18_53 (ChainAt.cons partP618k18h18_54 (chainP618k18h18_55)))))))

private theorem chainP618k18h18_38 : ChainAt false policyP618k18h18 18 18 69485 50459 100918 :=
  ChainAt.cons partP618k18h18_38 (ChainAt.cons partP618k18h18_39 (ChainAt.cons partP618k18h18_40 (ChainAt.cons partP618k18h18_41 (chainP618k18h18_42))))

private theorem chainP618k18h18_23 : ChainAt false policyP618k18h18 18 18 75727 0 100918 :=
  ChainAt.split (mid:=50459) (ChainAt.cons partP618k18h18_24 (ChainAt.cons partP618k18h18_25 (ChainAt.cons partP618k18h18_26 (chainP618k18h18_27)))) (ChainAt.cons partP618k18h18_35 (ChainAt.cons partP618k18h18_36 (ChainAt.cons partP618k18h18_37 (chainP618k18h18_38))))

private theorem partP618k18h18_56 : entry false policyP618k18h18 18 18 90733 85230 5 1033069 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_57 : entry false policyP618k18h18 18 18 85230 80414 5 978053 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_58 : entry false policyP618k18h18 18 18 80414 76330 5 926471 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_59 : entry false policyP618k18h18 18 18 76330 72552 5 879643 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_60 : entry false policyP618k18h18 18 18 72552 69173 5 833223 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_61 : entry false policyP618k18h18 18 18 69173 65820 5 788581 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_62 : entry false policyP618k18h18 18 18 65820 62535 5 740617 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_63 : entry false policyP618k18h18 18 18 62535 59218 5 689035 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_64 : entry false policyP618k18h18 18 18 59218 54633 5 630648 100918 1000000 = true := by
  decide +kernel

private theorem partP618k18h18_65 : entry false policyP618k18h18 18 18 54633 44942 5 431554964806 100918 1000000 = true := by
  decide +kernel

private theorem chainP618k18h18_66 : ChainAt false policyP618k18h18 18 18 44942 100918 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44942) < 100918)

private theorem chainP618k18h18_15 : ChainAt false policyP618k18h18 18 18 90733 0 1000000 :=
  ChainAt.split (mid:=100918) (ChainAt.cons partP618k18h18_16 (ChainAt.cons partP618k18h18_17 (ChainAt.cons partP618k18h18_18 (ChainAt.cons partP618k18h18_19 (ChainAt.cons partP618k18h18_20 (ChainAt.cons partP618k18h18_21 (ChainAt.cons partP618k18h18_22 (chainP618k18h18_23)))))))) (ChainAt.cons partP618k18h18_56 (ChainAt.cons partP618k18h18_57 (ChainAt.cons partP618k18h18_58 (ChainAt.cons partP618k18h18_59 (ChainAt.cons partP618k18h18_60 (ChainAt.cons partP618k18h18_61 (ChainAt.cons partP618k18h18_62 (ChainAt.cons partP618k18h18_63 (ChainAt.cons partP618k18h18_64 (ChainAt.cons partP618k18h18_65 (chainP618k18h18_66)))))))))))

private theorem chainP618k18h18_13 : ChainAt false policyP618k18h18 18 18 91356 0 1000000 :=
  ChainAt.cons partP618k18h18_13 (ChainAt.cons partP618k18h18_14 (chainP618k18h18_15))

private theorem coverP618k18h18 : Covers false policyP618k18h18 18 18 :=
  ChainAt.cons partP618k18h18_0 (ChainAt.cons partP618k18h18_1 (ChainAt.cons partP618k18h18_2 (ChainAt.cons partP618k18h18_3 (ChainAt.cons partP618k18h18_4 (ChainAt.cons partP618k18h18_5 (ChainAt.cons partP618k18h18_6 (ChainAt.cons partP618k18h18_7 (ChainAt.cons partP618k18h18_8 (ChainAt.cons partP618k18h18_9 (ChainAt.cons partP618k18h18_10 (ChainAt.cons partP618k18h18_11 (ChainAt.cons partP618k18h18_12 (chainP618k18h18_13)))))))))))))

theorem rangeP618k18h18 : Section false 618 631 18 18 :=
  section_of (p:=9842) (u:=98738) (P:=37351) coverP618k18h18 tollP618k18h18 gainP618k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
