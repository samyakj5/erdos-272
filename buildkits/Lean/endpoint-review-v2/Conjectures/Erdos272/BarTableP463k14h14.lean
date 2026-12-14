module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 463 to 474, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP463k14h14 : Mid.Policy := ⟨463, 474, 36, 14, 11059, 97644, false⟩

private theorem gainP463k14h14 : WorstPoint.Gram.checkGain false 14 27278 463 12 = true := by
  decide +kernel

private theorem tollP463k14h14 : WorstPoint.crestToll policyP463k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP463k14h14_1 : entry false policyP463k14h14 14 14 254000 235562 2 1999 0 500000 = true := by
  decide +kernel

private theorem partP463k14h14_2 : entry false policyP463k14h14 14 14 235562 227965 3 1946391 0 500000 = true := by
  decide +kernel

private theorem partP463k14h14_3 : entry false policyP463k14h14 14 14 227965 224911 3 1914829 0 500000 = true := by
  decide +kernel

private theorem partP463k14h14_4 : entry false policyP463k14h14 14 14 224911 223693 3 1901993 0 500000 = true := by
  decide +kernel

private theorem partP463k14h14_6 : entry false policyP463k14h14 14 14 223693 208719 3 1896849 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_7 : entry false policyP463k14h14 14 14 208719 192888 3 5251837683 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_8 : entry false policyP463k14h14 14 14 192888 184105 3 5049766811 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_9 : entry false policyP463k14h14 14 14 184105 174081 3 4849726149 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_10 : entry false policyP463k14h14 14 14 174081 167710 3 4849678771 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_11 : entry false policyP463k14h14 14 14 167710 162875 3 4649647747 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_12 : entry false policyP463k14h14 14 14 162875 158421 3 4649623961 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_13 : entry false policyP463k14h14 14 14 158421 155358 3 4651601737 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_14 : entry false policyP463k14h14 14 14 155358 153098 3 4649586269 0 250000 = true := by
  decide +kernel

private theorem partP463k14h14_16 : entry false policyP463k14h14 14 14 153098 139201 3 4449574559 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_17 : entry false policyP463k14h14 14 14 139201 127225 3 4249501637 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_18 : entry false policyP463k14h14 14 14 127225 118467 3 4251435997 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_19 : entry false policyP463k14h14 14 14 118467 105620 3 4251386013 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_20 : entry false policyP463k14h14 14 14 105620 92836 4 4251309221 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_21 : entry false policyP463k14h14 14 14 92836 82820 4 4451228213 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_22 : entry false policyP463k14h14 14 14 82820 75103 4 4471160611 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_23 : entry false policyP463k14h14 14 14 75103 69432 4 4471105669 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_24 : entry false policyP463k14h14 14 14 69432 65597 4 4473063473 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_25 : entry false policyP463k14h14 14 14 65597 63066 4 4473033951 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_26 : entry false policyP463k14h14 14 14 63066 61418 4 4473013991 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_27 : entry false policyP463k14h14 14 14 61418 60195 4 4473000781 0 125000 = true := by
  decide +kernel

private theorem partP463k14h14_29 : entry false policyP463k14h14 14 14 60195 52143 4 4272990661 0 62500 = true := by
  decide +kernel

private theorem partP463k14h14_30 : entry false policyP463k14h14 14 14 52143 46868 4 4292922687 0 62500 = true := by
  decide +kernel

private theorem partP463k14h14_31 : entry false policyP463k14h14 14 14 46868 43722 4 4292875255 0 62500 = true := by
  decide +kernel

private theorem partP463k14h14_32 : entry false policyP463k14h14 14 14 43722 41508 4 4292845687 0 62500 = true := by
  decide +kernel

private theorem partP463k14h14_33 : entry false policyP463k14h14 14 14 41508 39842 4 4092824035 0 62500 = true := by
  decide +kernel

private theorem partP463k14h14_35 : entry false policyP463k14h14 14 14 39842 36079 4 3892807313 0 31250 = true := by
  decide +kernel

private theorem partP463k14h14_36 : entry false policyP463k14h14 14 14 36079 33576 4 3892768673 0 31250 = true := by
  decide +kernel

private theorem partP463k14h14_37 : entry false policyP463k14h14 14 14 33576 32071 4 3892741845 0 31250 = true := by
  decide +kernel

private theorem partP463k14h14_39 : entry false policyP463k14h14 14 14 32071 25896 4 934997656332 0 15625 = true := by
  decide +kernel

private theorem partP463k14h14_40 : entry false policyP463k14h14 14 14 25896 14212 4 963763612452 0 15625 = true := by
  decide +kernel

private theorem partP463k14h14_41 : entry false policyP463k14h14 14 14 14212 0 3 481858 0 15625 = true := by
  decide +kernel

private theorem partP463k14h14_42 : entry false policyP463k14h14 14 14 32071 26054 4 873549533588 15625 31250 = true := by
  decide +kernel

private theorem partP463k14h14_43 : entry false policyP463k14h14 14 14 26054 14624 4 901253478650 15625 31250 = true := by
  decide +kernel

private theorem partP463k14h14_44 : entry false policyP463k14h14 14 14 14624 0 2 367854 15625 31250 = true := by
  decide +kernel

private theorem chainP463k14h14_38 : ChainAt false policyP463k14h14 14 14 32071 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP463k14h14_39 (ChainAt.cons partP463k14h14_40 (ChainAt.endAt partP463k14h14_41))) (ChainAt.cons partP463k14h14_42 (ChainAt.cons partP463k14h14_43 (ChainAt.endAt partP463k14h14_44)))

private theorem partP463k14h14_45 : entry false policyP463k14h14 14 14 39842 34835 4 4294697399 31250 62500 = true := by
  decide +kernel

private theorem partP463k14h14_46 : entry false policyP463k14h14 14 14 34835 31396 4 4092629507 31250 62500 = true := by
  decide +kernel

private theorem partP463k14h14_47 : entry false policyP463k14h14 14 14 31396 25686 4 573704 31250 62500 = true := by
  decide +kernel

private theorem partP463k14h14_48 : entry false policyP463k14h14 14 14 25686 11790 4 473558 31250 62500 = true := by
  decide +kernel

private theorem chainP463k14h14_49 : ChainAt false policyP463k14h14 14 14 11790 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 11790) < 31250)

private theorem chainP463k14h14_34 : ChainAt false policyP463k14h14 14 14 39842 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP463k14h14_35 (ChainAt.cons partP463k14h14_36 (ChainAt.cons partP463k14h14_37 (chainP463k14h14_38)))) (ChainAt.cons partP463k14h14_45 (ChainAt.cons partP463k14h14_46 (ChainAt.cons partP463k14h14_47 (ChainAt.cons partP463k14h14_48 (chainP463k14h14_49)))))

private theorem partP463k14h14_50 : entry false policyP463k14h14 14 14 60195 50613 4 4672826589 62500 125000 = true := by
  decide +kernel

private theorem partP463k14h14_51 : entry false policyP463k14h14 14 14 50613 42159 4 4492704961 62500 125000 = true := by
  decide +kernel

private theorem partP463k14h14_52 : entry false policyP463k14h14 14 14 42159 33617 4 4294570379 62500 125000 = true := by
  decide +kernel

private theorem partP463k14h14_53 : entry false policyP463k14h14 14 14 33617 22245 4 685473046768 62500 125000 = true := by
  decide +kernel

private theorem chainP463k14h14_54 : ChainAt false policyP463k14h14 14 14 22245 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 22245) < 62500)

private theorem chainP463k14h14_28 : ChainAt false policyP463k14h14 14 14 60195 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP463k14h14_29 (ChainAt.cons partP463k14h14_30 (ChainAt.cons partP463k14h14_31 (ChainAt.cons partP463k14h14_32 (ChainAt.cons partP463k14h14_33 (chainP463k14h14_34)))))) (ChainAt.cons partP463k14h14_50 (ChainAt.cons partP463k14h14_51 (ChainAt.cons partP463k14h14_52 (ChainAt.cons partP463k14h14_53 (chainP463k14h14_54)))))

private theorem chainP463k14h14_27 : ChainAt false policyP463k14h14 14 14 61418 0 125000 :=
  ChainAt.cons partP463k14h14_27 (chainP463k14h14_28)

private theorem partP463k14h14_55 : entry false policyP463k14h14 14 14 153098 132051 3 4449489111 125000 250000 = true := by
  decide +kernel

private theorem partP463k14h14_56 : entry false policyP463k14h14 14 14 132051 110075 3 4451343571 125000 250000 = true := by
  decide +kernel

private theorem partP463k14h14_57 : entry false policyP463k14h14 14 14 110075 93051 4 4651167231 125000 250000 = true := by
  decide +kernel

private theorem partP463k14h14_58 : entry false policyP463k14h14 14 14 93051 75254 4 4853002361 125000 250000 = true := by
  decide +kernel

private theorem partP463k14h14_59 : entry false policyP463k14h14 14 14 75254 55958 4 4874776175 125000 250000 = true := by
  decide +kernel

private theorem chainP463k14h14_60 : ChainAt false policyP463k14h14 14 14 55958 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55958) < 125000)

private theorem chainP463k14h14_15 : ChainAt false policyP463k14h14 14 14 153098 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP463k14h14_16 (ChainAt.cons partP463k14h14_17 (ChainAt.cons partP463k14h14_18 (ChainAt.cons partP463k14h14_19 (ChainAt.cons partP463k14h14_20 (ChainAt.cons partP463k14h14_21 (ChainAt.cons partP463k14h14_22 (ChainAt.cons partP463k14h14_23 (ChainAt.cons partP463k14h14_24 (ChainAt.cons partP463k14h14_25 (ChainAt.cons partP463k14h14_26 (chainP463k14h14_27)))))))))))) (ChainAt.cons partP463k14h14_55 (ChainAt.cons partP463k14h14_56 (ChainAt.cons partP463k14h14_57 (ChainAt.cons partP463k14h14_58 (ChainAt.cons partP463k14h14_59 (chainP463k14h14_60))))))

private theorem chainP463k14h14_13 : ChainAt false policyP463k14h14 14 14 158421 0 250000 :=
  ChainAt.cons partP463k14h14_13 (ChainAt.cons partP463k14h14_14 (chainP463k14h14_15))

private theorem partP463k14h14_61 : entry false policyP463k14h14 14 14 223693 197073 3 1857439 250000 500000 = true := by
  decide +kernel

private theorem partP463k14h14_62 : entry false policyP463k14h14 14 14 197073 177266 3 5251694805 250000 500000 = true := by
  decide +kernel

private theorem partP463k14h14_63 : entry false policyP463k14h14 14 14 177266 160404 3 1547239 250000 500000 = true := by
  decide +kernel

private theorem partP463k14h14_64 : entry false policyP463k14h14 14 14 160404 139254 3 1408585 250000 500000 = true := by
  decide +kernel

private theorem partP463k14h14_65 : entry false policyP463k14h14 14 14 139254 117548 3 1196423 250000 500000 = true := by
  decide +kernel

private theorem partP463k14h14_66 : entry false policyP463k14h14 14 14 117548 86021 4 866621 250000 500000 = true := by
  decide +kernel

private theorem chainP463k14h14_67 : ChainAt false policyP463k14h14 14 14 86021 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 86021) < 250000)

private theorem chainP463k14h14_5 : ChainAt false policyP463k14h14 14 14 223693 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP463k14h14_6 (ChainAt.cons partP463k14h14_7 (ChainAt.cons partP463k14h14_8 (ChainAt.cons partP463k14h14_9 (ChainAt.cons partP463k14h14_10 (ChainAt.cons partP463k14h14_11 (ChainAt.cons partP463k14h14_12 (chainP463k14h14_13)))))))) (ChainAt.cons partP463k14h14_61 (ChainAt.cons partP463k14h14_62 (ChainAt.cons partP463k14h14_63 (ChainAt.cons partP463k14h14_64 (ChainAt.cons partP463k14h14_65 (ChainAt.cons partP463k14h14_66 (chainP463k14h14_67)))))))

private theorem partP463k14h14_68 : entry false policyP463k14h14 14 14 254000 211774 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP463k14h14_69 : entry false policyP463k14h14 14 14 211774 166353 3 1628207 500000 1000000 = true := by
  decide +kernel

private theorem chainP463k14h14_70 : ChainAt false policyP463k14h14 14 14 166353 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166353) < 500000)

private theorem chainP463k14h14_0 : ChainAt false policyP463k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP463k14h14_1 (ChainAt.cons partP463k14h14_2 (ChainAt.cons partP463k14h14_3 (ChainAt.cons partP463k14h14_4 (chainP463k14h14_5))))) (ChainAt.cons partP463k14h14_68 (ChainAt.cons partP463k14h14_69 (chainP463k14h14_70)))

private theorem coverP463k14h14 : Covers false policyP463k14h14 14 14 :=
  chainP463k14h14_0

theorem rangeP463k14h14 : Section false 463 474 14 14 :=
  section_of (N:=463) (M:=474) (k:=14) (H:=14) (p:=11059) (u:=97644) (P:=27278) coverP463k14h14 tollP463k14h14 gainP463k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
