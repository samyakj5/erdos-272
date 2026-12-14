module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP661k20h20 : Mid.Policy := ⟨661, 689, 8, 5, 10359, 99153, false⟩

private theorem gainP661k20h20 : WorstPoint.Gram.checkGain false 20 41452 661 29 = true := by
  decide +kernel

private theorem tollP661k20h20 : WorstPoint.hitToll policyP661k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP661k20h20_0 : entry false policyP661k20h20 20 20 254000 164404 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_1 : entry false policyP661k20h20 20 20 164404 146099 5 1625073 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_2 : entry false policyP661k20h20 20 20 146099 137059 5 1532117 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_3 : entry false policyP661k20h20 20 20 137059 132430 5 1484061 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_4 : entry false policyP661k20h20 20 20 132430 129879 5 1458839 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_5 : entry false policyP661k20h20 20 20 129879 128612 5 1444751 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_6 : entry false policyP661k20h20 20 20 128612 127796 5 1437703 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_7 : entry false policyP661k20h20 20 20 127796 127384 5 1433145 0 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_9 : entry false policyP661k20h20 20 20 127384 118613 5 1430837 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_10 : entry false policyP661k20h20 20 20 118613 109546 5 1380811 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_11 : entry false policyP661k20h20 20 20 109546 103961 5 1327111 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_12 : entry false policyP661k20h20 20 20 103961 101000 5 1292921 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_13 : entry false policyP661k20h20 20 20 101000 99399 5 1274421 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_14 : entry false policyP661k20h20 20 20 99399 98620 5 1264307 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_15 : entry false policyP661k20h20 20 20 98620 98177 5 1259355 0 149835 = true := by
  decide +kernel

private theorem partP661k20h20_17 : entry false policyP661k20h20 20 20 98177 94113 5 1256531 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_18 : entry false policyP661k20h20 20 20 94113 91414 5 1230314 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_19 : entry false policyP661k20h20 20 20 91414 87742 5 1212590 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_20 : entry false policyP661k20h20 20 20 87742 82686 5 1188052 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_21 : entry false policyP661k20h20 20 20 82686 75933 5 1153408 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_22 : entry false policyP661k20h20 20 20 75933 66698 5 1105438 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_23 : entry false policyP661k20h20 20 20 66698 54183 5 1036240 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_24 : entry false policyP661k20h20 20 20 54183 36707 5 934290 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_25 : entry false policyP661k20h20 20 20 36707 11712 5 769564 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_26 : entry false policyP661k20h20 20 20 11712 0 2 436088 0 74917 = true := by
  decide +kernel

private theorem partP661k20h20_27 : entry false policyP661k20h20 20 20 98177 95270 5 1150005 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_28 : entry false policyP661k20h20 20 20 95270 93525 5 1126399 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_29 : entry false policyP661k20h20 20 20 93525 92498 5 1111949 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_30 : entry false policyP661k20h20 20 20 92498 91188 5 1103342 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_31 : entry false policyP661k20h20 20 20 91188 89437 5 1092248 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_32 : entry false policyP661k20h20 20 20 89437 87134 5 1077214 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_33 : entry false policyP661k20h20 20 20 87134 83957 5 1057058 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_34 : entry false policyP661k20h20 20 20 83957 79754 5 1028492 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_35 : entry false policyP661k20h20 20 20 79754 74179 5 989204 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_36 : entry false policyP661k20h20 20 20 74179 66643 5 934046 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_37 : entry false policyP661k20h20 20 20 66643 55748 5 852608 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_38 : entry false policyP661k20h20 20 20 55748 38039 5 714356 74917 149835 = true := by
  decide +kernel

private theorem partP661k20h20_39 : entry false policyP661k20h20 20 20 38039 4575 5 331188 74917 149835 = true := by
  decide +kernel

private theorem chainP661k20h20_40 : ChainAt false policyP661k20h20 20 20 4575 74917 149835 :=
  ChainAt.close (by decide +kernel : min 149835 (Maple.exteriorCost 4575) < 74917)

private theorem chainP661k20h20_37 : ChainAt false policyP661k20h20 20 20 66643 74917 149835 :=
  ChainAt.cons partP661k20h20_37 (ChainAt.cons partP661k20h20_38 (ChainAt.cons partP661k20h20_39 (chainP661k20h20_40)))

private theorem chainP661k20h20_16 : ChainAt false policyP661k20h20 20 20 98177 0 149835 :=
  ChainAt.split (mid:=74917) (ChainAt.cons partP661k20h20_17 (ChainAt.cons partP661k20h20_18 (ChainAt.cons partP661k20h20_19 (ChainAt.cons partP661k20h20_20 (ChainAt.cons partP661k20h20_21 (ChainAt.cons partP661k20h20_22 (ChainAt.cons partP661k20h20_23 (ChainAt.cons partP661k20h20_24 (ChainAt.cons partP661k20h20_25 (ChainAt.endAt partP661k20h20_26)))))))))) (ChainAt.cons partP661k20h20_27 (ChainAt.cons partP661k20h20_28 (ChainAt.cons partP661k20h20_29 (ChainAt.cons partP661k20h20_30 (ChainAt.cons partP661k20h20_31 (ChainAt.cons partP661k20h20_32 (ChainAt.cons partP661k20h20_33 (ChainAt.cons partP661k20h20_34 (ChainAt.cons partP661k20h20_35 (ChainAt.cons partP661k20h20_36 (chainP661k20h20_37)))))))))))

private theorem chainP661k20h20_13 : ChainAt false policyP661k20h20 20 20 101000 0 149835 :=
  ChainAt.cons partP661k20h20_13 (ChainAt.cons partP661k20h20_14 (ChainAt.cons partP661k20h20_15 (chainP661k20h20_16)))

private theorem partP661k20h20_41 : entry false policyP661k20h20 20 20 127384 116195 5 1266857 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_42 : entry false policyP661k20h20 20 20 116195 108148 5 1169037 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_43 : entry false policyP661k20h20 20 20 108148 101839 5 1091219 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_44 : entry false policyP661k20h20 20 20 101839 96745 5 1024361 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_45 : entry false policyP661k20h20 20 20 96745 92484 5 965475 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_46 : entry false policyP661k20h20 20 20 92484 88910 5 911859 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_47 : entry false policyP661k20h20 20 20 88910 84003 5 862944 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_48 : entry false policyP661k20h20 20 20 84003 75794 5 787814 149835 1000000 = true := by
  decide +kernel

private theorem partP661k20h20_49 : entry false policyP661k20h20 20 20 75794 61030 5 625092 149835 1000000 = true := by
  decide +kernel

private theorem chainP661k20h20_50 : ChainAt false policyP661k20h20 20 20 61030 149835 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 61030) < 149835)

private theorem chainP661k20h20_45 : ChainAt false policyP661k20h20 20 20 96745 149835 1000000 :=
  ChainAt.cons partP661k20h20_45 (ChainAt.cons partP661k20h20_46 (ChainAt.cons partP661k20h20_47 (ChainAt.cons partP661k20h20_48 (ChainAt.cons partP661k20h20_49 (chainP661k20h20_50)))))

private theorem chainP661k20h20_8 : ChainAt false policyP661k20h20 20 20 127384 0 1000000 :=
  ChainAt.split (mid:=149835) (ChainAt.cons partP661k20h20_9 (ChainAt.cons partP661k20h20_10 (ChainAt.cons partP661k20h20_11 (ChainAt.cons partP661k20h20_12 (chainP661k20h20_13))))) (ChainAt.cons partP661k20h20_41 (ChainAt.cons partP661k20h20_42 (ChainAt.cons partP661k20h20_43 (ChainAt.cons partP661k20h20_44 (chainP661k20h20_45)))))

private theorem coverP661k20h20 : Covers false policyP661k20h20 20 20 :=
  ChainAt.cons partP661k20h20_0 (ChainAt.cons partP661k20h20_1 (ChainAt.cons partP661k20h20_2 (ChainAt.cons partP661k20h20_3 (ChainAt.cons partP661k20h20_4 (ChainAt.cons partP661k20h20_5 (ChainAt.cons partP661k20h20_6 (ChainAt.cons partP661k20h20_7 (chainP661k20h20_8))))))))

theorem rangeP661k20h20 : Section false 661 689 20 20 :=
  section_of (p:=10359) (u:=99153) (P:=41452) coverP661k20h20 tollP661k20h20 gainP661k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
