module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 463 to 474, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP463k15h15 : Mid.Policy := ⟨463, 474, 36, 15, 11822, 98725, false⟩

private theorem gainP463k15h15 : WorstPoint.Gram.checkGain false 15 29328 463 12 = true := by
  decide +kernel

private theorem tollP463k15h15 : WorstPoint.crestToll policyP463k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP463k15h15_1 : entry false policyP463k15h15 15 15 254000 238572 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP463k15h15_2 : entry false policyP463k15h15 15 15 238572 234241 3 1958755 0 500000 = true := by
  decide +kernel

private theorem partP463k15h15_3 : entry false policyP463k15h15 15 15 234241 230953 3 1940941 0 500000 = true := by
  decide +kernel

private theorem partP463k15h15_4 : entry false policyP463k15h15 15 15 230953 229665 3 1927305 0 500000 = true := by
  decide +kernel

private theorem partP463k15h15_5 : entry false policyP463k15h15 15 15 229665 228437 3 1921937 0 500000 = true := by
  decide +kernel

private theorem partP463k15h15_7 : entry false policyP463k15h15 15 15 228437 208730 3 5651922455 0 250000 = true := by
  decide +kernel

private theorem partP463k15h15_8 : entry false policyP463k15h15 15 15 208730 197625 3 5251837731 0 250000 = true := by
  decide +kernel

private theorem partP463k15h15_9 : entry false policyP463k15h15 15 15 197625 191742 3 5051788253 0 250000 = true := by
  decide +kernel

private theorem partP463k15h15_10 : entry false policyP463k15h15 15 15 191742 188051 3 5051761587 0 250000 = true := by
  decide +kernel

private theorem partP463k15h15_11 : entry false policyP463k15h15 15 15 188051 185924 3 5051744645 0 250000 = true := by
  decide +kernel

private theorem partP463k15h15_13 : entry false policyP463k15h15 15 15 185924 171544 3 4651734409 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_14 : entry false policyP463k15h15 15 15 171544 159042 3 4651666367 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_15 : entry false policyP463k15h15 15 15 159042 149362 3 4451604655 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_16 : entry false policyP463k15h15 15 15 149362 141772 4 4451555347 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_17 : entry false policyP463k15h15 15 15 141772 135275 4 4451515557 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_18 : entry false policyP463k15h15 15 15 135275 129428 4 4451480641 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_19 : entry false policyP463k15h15 15 15 129428 124984 4 4451448497 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_20 : entry false policyP463k15h15 15 15 124984 121915 4 4451423575 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_21 : entry false policyP463k15h15 15 15 121915 112798 4 4451406105 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_22 : entry false policyP463k15h15 15 15 112798 102945 4 4451352869 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_23 : entry false policyP463k15h15 15 15 102945 95412 4 4671293073 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_24 : entry false policyP463k15h15 15 15 95412 90246 4 4673245227 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_25 : entry false policyP463k15h15 15 15 90246 86456 4 4673211313 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_26 : entry false policyP463k15h15 15 15 86456 83883 4 4673185811 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_27 : entry false policyP463k15h15 15 15 83883 81756 4 4673168177 0 125000 = true := by
  decide +kernel

private theorem partP463k15h15_29 : entry false policyP463k15h15 15 15 81756 74502 4 4473153195 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_30 : entry false policyP463k15h15 15 15 74502 69521 5 4473101277 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_31 : entry false policyP463k15h15 15 15 69521 65380 5 4493064167 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_32 : entry false policyP463k15h15 15 15 65380 62035 5 4493032275 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_33 : entry false policyP463k15h15 15 15 62035 59269 5 4493005767 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_34 : entry false policyP463k15h15 15 15 59269 57309 5 4492983303 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_35 : entry false policyP463k15h15 15 15 57309 55638 5 4492967065 0 62500 = true := by
  decide +kernel

private theorem partP463k15h15_37 : entry false policyP463k15h15 15 15 55638 51160 5 4292952803 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_38 : entry false policyP463k15h15 15 15 51160 47993 5 4294914039 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_39 : entry false policyP463k15h15 15 15 47993 45768 5 4294885589 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_40 : entry false policyP463k15h15 15 15 45768 43127 4 859275720014 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_41 : entry false policyP463k15h15 15 15 43127 38876 4 871003706684 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_42 : entry false policyP463k15h15 15 15 38876 32109 4 890043683722 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_43 : entry false policyP463k15h15 15 15 32109 19655 4 721760 0 31250 = true := by
  decide +kernel

private theorem partP463k15h15_44 : entry false policyP463k15h15 15 15 19655 0 3 565786 0 31250 = true := by
  decide +kernel

private theorem chainP463k15h15_41 : ChainAt false policyP463k15h15 15 15 43127 0 31250 :=
  ChainAt.cons partP463k15h15_41 (ChainAt.cons partP463k15h15_42 (ChainAt.cons partP463k15h15_43 (ChainAt.endAt partP463k15h15_44)))

private theorem partP463k15h15_45 : entry false policyP463k15h15 15 15 55638 49304 5 4494874563 31250 62500 = true := by
  decide +kernel

private theorem partP463k15h15_46 : entry false policyP463k15h15 15 15 49304 44475 5 4494808725 31250 62500 = true := by
  decide +kernel

private theorem partP463k15h15_47 : entry false policyP463k15h15 15 15 44475 40991 5 4494754277 31250 62500 = true := by
  decide +kernel

private theorem partP463k15h15_48 : entry false policyP463k15h15 15 15 40991 35494 4 707628 31250 62500 = true := by
  decide +kernel

private theorem partP463k15h15_49 : entry false policyP463k15h15 15 15 35494 24731 4 634784 31250 62500 = true := by
  decide +kernel

private theorem partP463k15h15_50 : entry false policyP463k15h15 15 15 24731 2166 4 454286 31250 62500 = true := by
  decide +kernel

private theorem chainP463k15h15_51 : ChainAt false policyP463k15h15 15 15 2166 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 2166) < 31250)

private theorem chainP463k15h15_49 : ChainAt false policyP463k15h15 15 15 35494 31250 62500 :=
  ChainAt.cons partP463k15h15_49 (ChainAt.cons partP463k15h15_50 (chainP463k15h15_51))

private theorem chainP463k15h15_36 : ChainAt false policyP463k15h15 15 15 55638 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP463k15h15_37 (ChainAt.cons partP463k15h15_38 (ChainAt.cons partP463k15h15_39 (ChainAt.cons partP463k15h15_40 (chainP463k15h15_41))))) (ChainAt.cons partP463k15h15_45 (ChainAt.cons partP463k15h15_46 (ChainAt.cons partP463k15h15_47 (ChainAt.cons partP463k15h15_48 (chainP463k15h15_49)))))

private theorem partP463k15h15_52 : entry false policyP463k15h15 15 15 81756 72537 4 4673042265 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_53 : entry false policyP463k15h15 15 15 72537 65611 5 4672956999 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_54 : entry false policyP463k15h15 15 15 65611 60164 5 4694886627 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_55 : entry false policyP463k15h15 15 15 60164 55776 5 4894826451 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_56 : entry false policyP463k15h15 15 15 55776 51650 5 4694773477 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_57 : entry false policyP463k15h15 15 15 51650 46850 5 4694719525 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_58 : entry false policyP463k15h15 15 15 46850 41509 5 4694649697 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_59 : entry false policyP463k15h15 15 15 41509 34115 4 553992 62500 125000 = true := by
  decide +kernel

private theorem partP463k15h15_60 : entry false policyP463k15h15 15 15 34115 17291 4 377922 62500 125000 = true := by
  decide +kernel

private theorem chainP463k15h15_61 : ChainAt false policyP463k15h15 15 15 17291 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17291) < 62500)

private theorem chainP463k15h15_28 : ChainAt false policyP463k15h15 15 15 81756 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP463k15h15_29 (ChainAt.cons partP463k15h15_30 (ChainAt.cons partP463k15h15_31 (ChainAt.cons partP463k15h15_32 (ChainAt.cons partP463k15h15_33 (ChainAt.cons partP463k15h15_34 (ChainAt.cons partP463k15h15_35 (chainP463k15h15_36)))))))) (ChainAt.cons partP463k15h15_52 (ChainAt.cons partP463k15h15_53 (ChainAt.cons partP463k15h15_54 (ChainAt.cons partP463k15h15_55 (ChainAt.cons partP463k15h15_56 (ChainAt.cons partP463k15h15_57 (ChainAt.cons partP463k15h15_58 (ChainAt.cons partP463k15h15_59 (ChainAt.cons partP463k15h15_60 (chainP463k15h15_61))))))))))

private theorem chainP463k15h15_27 : ChainAt false policyP463k15h15 15 15 83883 0 125000 :=
  ChainAt.cons partP463k15h15_27 (chainP463k15h15_28)

private theorem chainP463k15h15_13 : ChainAt false policyP463k15h15 15 15 185924 0 125000 :=
  ChainAt.cons partP463k15h15_13 (ChainAt.cons partP463k15h15_14 (ChainAt.cons partP463k15h15_15 (ChainAt.cons partP463k15h15_16 (ChainAt.cons partP463k15h15_17 (ChainAt.cons partP463k15h15_18 (ChainAt.cons partP463k15h15_19 (ChainAt.cons partP463k15h15_20 (ChainAt.cons partP463k15h15_21 (ChainAt.cons partP463k15h15_22 (ChainAt.cons partP463k15h15_23 (ChainAt.cons partP463k15h15_24 (ChainAt.cons partP463k15h15_25 (ChainAt.cons partP463k15h15_26 (chainP463k15h15_27))))))))))))))

private theorem partP463k15h15_62 : entry false policyP463k15h15 15 15 185924 167713 3 4851687187 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_63 : entry false policyP463k15h15 15 15 167713 151288 4 4651580981 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_64 : entry false policyP463k15h15 15 15 151288 133847 4 4651477481 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_65 : entry false policyP463k15h15 15 15 133847 115710 4 4651356945 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_66 : entry false policyP463k15h15 15 15 115710 101697 4 4853215815 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_67 : entry false policyP463k15h15 15 15 101697 89191 4 5055090509 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_68 : entry false policyP463k15h15 15 15 89191 76931 4 4874959559 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_69 : entry false policyP463k15h15 15 15 76931 63330 5 4874801537 125000 250000 = true := by
  decide +kernel

private theorem partP463k15h15_70 : entry false policyP463k15h15 15 15 63330 44778 5 4894535177 125000 250000 = true := by
  decide +kernel

private theorem chainP463k15h15_71 : ChainAt false policyP463k15h15 15 15 44778 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44778) < 125000)

private theorem chainP463k15h15_62 : ChainAt false policyP463k15h15 15 15 185924 125000 250000 :=
  ChainAt.cons partP463k15h15_62 (ChainAt.cons partP463k15h15_63 (ChainAt.cons partP463k15h15_64 (ChainAt.cons partP463k15h15_65 (ChainAt.cons partP463k15h15_66 (ChainAt.cons partP463k15h15_67 (ChainAt.cons partP463k15h15_68 (ChainAt.cons partP463k15h15_69 (ChainAt.cons partP463k15h15_70 (chainP463k15h15_71)))))))))

private theorem chainP463k15h15_12 : ChainAt false policyP463k15h15 15 15 185924 0 250000 :=
  ChainAt.split (mid:=125000) (chainP463k15h15_13) (chainP463k15h15_62)

private theorem partP463k15h15_72 : entry false policyP463k15h15 15 15 228437 204082 3 1885217 250000 500000 = true := by
  decide +kernel

private theorem partP463k15h15_73 : entry false policyP463k15h15 15 15 204082 185050 4 5451741433 250000 500000 = true := by
  decide +kernel

private theorem partP463k15h15_74 : entry false policyP463k15h15 15 15 185050 174334 4 5051610415 250000 500000 = true := by
  decide +kernel

private theorem partP463k15h15_75 : entry false policyP463k15h15 15 15 174334 159151 4 1524485 250000 500000 = true := by
  decide +kernel

private theorem partP463k15h15_76 : entry false policyP463k15h15 15 15 159151 140041 4 1397423 250000 500000 = true := by
  decide +kernel

private theorem partP463k15h15_77 : entry false policyP463k15h15 15 15 140041 119096 4 1205471 250000 500000 = true := by
  decide +kernel

private theorem partP463k15h15_78 : entry false policyP463k15h15 15 15 119096 93315 4 899383 250000 500000 = true := by
  decide +kernel

private theorem chainP463k15h15_79 : ChainAt false policyP463k15h15 15 15 93315 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 93315) < 250000)

private theorem chainP463k15h15_78 : ChainAt false policyP463k15h15 15 15 119096 250000 500000 :=
  ChainAt.cons partP463k15h15_78 (chainP463k15h15_79)

private theorem chainP463k15h15_6 : ChainAt false policyP463k15h15 15 15 228437 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP463k15h15_7 (ChainAt.cons partP463k15h15_8 (ChainAt.cons partP463k15h15_9 (ChainAt.cons partP463k15h15_10 (ChainAt.cons partP463k15h15_11 (chainP463k15h15_12)))))) (ChainAt.cons partP463k15h15_72 (ChainAt.cons partP463k15h15_73 (ChainAt.cons partP463k15h15_74 (ChainAt.cons partP463k15h15_75 (ChainAt.cons partP463k15h15_76 (ChainAt.cons partP463k15h15_77 (chainP463k15h15_78)))))))

private theorem partP463k15h15_80 : entry false policyP463k15h15 15 15 254000 216914 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP463k15h15_81 : entry false policyP463k15h15 15 15 216914 173098 4 1691023 500000 1000000 = true := by
  decide +kernel

private theorem chainP463k15h15_82 : ChainAt false policyP463k15h15 15 15 173098 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 173098) < 500000)

private theorem chainP463k15h15_0 : ChainAt false policyP463k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP463k15h15_1 (ChainAt.cons partP463k15h15_2 (ChainAt.cons partP463k15h15_3 (ChainAt.cons partP463k15h15_4 (ChainAt.cons partP463k15h15_5 (chainP463k15h15_6)))))) (ChainAt.cons partP463k15h15_80 (ChainAt.cons partP463k15h15_81 (chainP463k15h15_82)))

private theorem coverP463k15h15 : Covers false policyP463k15h15 15 15 :=
  chainP463k15h15_0

theorem rangeP463k15h15 : Section false 463 474 15 15 :=
  section_of (N:=463) (M:=474) (k:=15) (H:=15) (p:=11822) (u:=98725) (P:=29328) coverP463k15h15 tollP463k15h15 gainP463k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
