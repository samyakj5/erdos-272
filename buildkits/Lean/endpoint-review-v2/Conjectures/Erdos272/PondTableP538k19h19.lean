module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k19h19 : Mid.Policy := ⟨538, 574, 37, 19, 12195, 99972, false⟩

private theorem gainP538k19h19 : WorstPoint.Gram.checkGain false 19 37282 538 37 = true := by
  decide +kernel

private theorem tollP538k19h19 : WorstPoint.crestToll policyP538k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k19h19_1 : entry false policyP538k19h19 19 19 254000 233662 5 1999 0 500000 = true := by
  decide +kernel

private theorem partP538k19h19_2 : entry false policyP538k19h19 19 19 233662 226149 4 1938545 0 500000 = true := by
  decide +kernel

private theorem partP538k19h19_3 : entry false policyP538k19h19 19 19 226149 220629 5 1907207 0 500000 = true := by
  decide +kernel

private theorem partP538k19h19_4 : entry false policyP538k19h19 19 19 220629 218739 5 1883849 0 500000 = true := by
  decide +kernel

private theorem partP538k19h19_6 : entry false policyP538k19h19 19 19 218739 204066 5 1875783 0 250000 = true := by
  decide +kernel

private theorem partP538k19h19_7 : entry false policyP538k19h19 19 19 204066 197657 5 1811949 0 250000 = true := by
  decide +kernel

private theorem partP538k19h19_8 : entry false policyP538k19h19 19 19 197657 195092 5 1783347 0 250000 = true := by
  decide +kernel

private theorem partP538k19h19_9 : entry false policyP538k19h19 19 19 195092 190810 5 1771771 0 250000 = true := by
  decide +kernel

private theorem partP538k19h19_10 : entry false policyP538k19h19 19 19 190810 188892 5 1752275 0 250000 = true := by
  decide +kernel

private theorem partP538k19h19_12 : entry false policyP538k19h19 19 19 188892 177212 5 1743471 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_13 : entry false policyP538k19h19 19 19 177212 167906 5 1688865 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_14 : entry false policyP538k19h19 19 19 167906 161540 5 1644055 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_15 : entry false policyP538k19h19 19 19 161540 155789 5 1612683 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_16 : entry false policyP538k19h19 19 19 155789 152117 5 1583807 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_17 : entry false policyP538k19h19 19 19 152117 149295 5 1565089 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_18 : entry false policyP538k19h19 19 19 149295 146759 5 1550551 0 125000 = true := by
  decide +kernel

private theorem partP538k19h19_20 : entry false policyP538k19h19 19 19 146759 136755 5 1537367 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_21 : entry false policyP538k19h19 19 19 136755 129959 5 1484219 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_22 : entry false policyP538k19h19 19 19 129959 125049 5 468323915316 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_23 : entry false policyP538k19h19 19 19 125049 118463 5 486265905756 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_24 : entry false policyP538k19h19 19 19 118463 107327 5 510565892304 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_25 : entry false policyP538k19h19 19 19 107327 91653 5 552287867718 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_26 : entry false policyP538k19h19 19 19 91653 71719 5 612447828416 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_27 : entry false policyP538k19h19 19 19 71719 48432 5 691603767820 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_28 : entry false policyP538k19h19 19 19 48432 20224 5 885292 0 62500 = true := by
  decide +kernel

private theorem partP538k19h19_29 : entry false policyP538k19h19 19 19 20224 0 3 573846 0 62500 = true := by
  decide +kernel

private theorem chainP538k19h19_27 : ChainAt false policyP538k19h19 19 19 71719 0 62500 :=
  ChainAt.cons partP538k19h19_27 (ChainAt.cons partP538k19h19_28 (ChainAt.endAt partP538k19h19_29))

private theorem partP538k19h19_30 : entry false policyP538k19h19 19 19 146759 133895 5 1495201 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_31 : entry false policyP538k19h19 19 19 133895 121739 5 1417615 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_32 : entry false policyP538k19h19 19 19 121739 111660 5 270587610318 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_33 : entry false policyP538k19h19 19 19 111660 98816 5 307053578186 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_34 : entry false policyP538k19h19 19 19 98816 83026 5 354419531644 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_35 : entry false policyP538k19h19 19 19 83026 64827 5 414125462842 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_36 : entry false policyP538k19h19 19 19 64827 42597 5 873544 62500 125000 = true := by
  decide +kernel

private theorem partP538k19h19_37 : entry false policyP538k19h19 19 19 42597 8775 5 574048 62500 125000 = true := by
  decide +kernel

private theorem chainP538k19h19_38 : ChainAt false policyP538k19h19 19 19 8775 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 8775) < 62500)

private theorem chainP538k19h19_37 : ChainAt false policyP538k19h19 19 19 42597 62500 125000 :=
  ChainAt.cons partP538k19h19_37 (chainP538k19h19_38)

private theorem chainP538k19h19_19 : ChainAt false policyP538k19h19 19 19 146759 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP538k19h19_20 (ChainAt.cons partP538k19h19_21 (ChainAt.cons partP538k19h19_22 (ChainAt.cons partP538k19h19_23 (ChainAt.cons partP538k19h19_24 (ChainAt.cons partP538k19h19_25 (ChainAt.cons partP538k19h19_26 (chainP538k19h19_27)))))))) (ChainAt.cons partP538k19h19_30 (ChainAt.cons partP538k19h19_31 (ChainAt.cons partP538k19h19_32 (ChainAt.cons partP538k19h19_33 (ChainAt.cons partP538k19h19_34 (ChainAt.cons partP538k19h19_35 (ChainAt.cons partP538k19h19_36 (chainP538k19h19_37))))))))

private theorem chainP538k19h19_13 : ChainAt false policyP538k19h19 19 19 177212 0 125000 :=
  ChainAt.cons partP538k19h19_13 (ChainAt.cons partP538k19h19_14 (ChainAt.cons partP538k19h19_15 (ChainAt.cons partP538k19h19_16 (ChainAt.cons partP538k19h19_17 (ChainAt.cons partP538k19h19_18 (chainP538k19h19_19))))))

private theorem partP538k19h19_39 : entry false policyP538k19h19 19 19 188892 171743 5 1698875 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_40 : entry false policyP538k19h19 19 19 171743 158929 5 1600509 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_41 : entry false policyP538k19h19 19 19 158929 149230 5 1522031 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_42 : entry false policyP538k19h19 19 19 149230 137677 5 1459237 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_43 : entry false policyP538k19h19 19 19 137677 128122 5 1379871 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_44 : entry false policyP538k19h19 19 19 128122 120959 5 1309731 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_45 : entry false policyP538k19h19 19 19 120959 115671 5 1253923 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_46 : entry false policyP538k19h19 19 19 115671 112020 5 1210635 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_47 : entry false policyP538k19h19 19 19 112020 108708 5 1179566 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_48 : entry false policyP538k19h19 19 19 108708 104008 5 1150450 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_49 : entry false policyP538k19h19 19 19 104008 97184 5 1107426 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_50 : entry false policyP538k19h19 19 19 97184 86889 5 1040778 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_51 : entry false policyP538k19h19 19 19 86889 71621 5 927848 125000 250000 = true := by
  decide +kernel

private theorem partP538k19h19_52 : entry false policyP538k19h19 19 19 71621 47842 5 711548 125000 250000 = true := by
  decide +kernel

private theorem chainP538k19h19_53 : ChainAt false policyP538k19h19 19 19 47842 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 47842) < 125000)

private theorem chainP538k19h19_40 : ChainAt false policyP538k19h19 19 19 171743 125000 250000 :=
  ChainAt.cons partP538k19h19_40 (ChainAt.cons partP538k19h19_41 (ChainAt.cons partP538k19h19_42 (ChainAt.cons partP538k19h19_43 (ChainAt.cons partP538k19h19_44 (ChainAt.cons partP538k19h19_45 (ChainAt.cons partP538k19h19_46 (ChainAt.cons partP538k19h19_47 (ChainAt.cons partP538k19h19_48 (ChainAt.cons partP538k19h19_49 (ChainAt.cons partP538k19h19_50 (ChainAt.cons partP538k19h19_51 (ChainAt.cons partP538k19h19_52 (chainP538k19h19_53)))))))))))))

private theorem chainP538k19h19_11 : ChainAt false policyP538k19h19 19 19 188892 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP538k19h19_12 (chainP538k19h19_13)) (ChainAt.cons partP538k19h19_39 (chainP538k19h19_40))

private theorem partP538k19h19_54 : entry false policyP538k19h19 19 19 218739 195567 5 1827811 250000 500000 = true := by
  decide +kernel

private theorem partP538k19h19_55 : entry false policyP538k19h19 19 19 195567 180784 5 1679341 250000 500000 = true := by
  decide +kernel

private theorem partP538k19h19_56 : entry false policyP538k19h19 19 19 180784 167012 5 1573901 250000 500000 = true := by
  decide +kernel

private theorem partP538k19h19_57 : entry false policyP538k19h19 19 19 167012 147719 5 1465311 250000 500000 = true := by
  decide +kernel

private theorem partP538k19h19_58 : entry false policyP538k19h19 19 19 147719 128688 5 1288267 250000 500000 = true := by
  decide +kernel

private theorem partP538k19h19_59 : entry false policyP538k19h19 19 19 128688 108924 5 1060887 250000 500000 = true := by
  decide +kernel

private theorem chainP538k19h19_60 : ChainAt false policyP538k19h19 19 19 108924 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108924) < 250000)

private theorem chainP538k19h19_5 : ChainAt false policyP538k19h19 19 19 218739 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP538k19h19_6 (ChainAt.cons partP538k19h19_7 (ChainAt.cons partP538k19h19_8 (ChainAt.cons partP538k19h19_9 (ChainAt.cons partP538k19h19_10 (chainP538k19h19_11)))))) (ChainAt.cons partP538k19h19_54 (ChainAt.cons partP538k19h19_55 (ChainAt.cons partP538k19h19_56 (ChainAt.cons partP538k19h19_57 (ChainAt.cons partP538k19h19_58 (ChainAt.cons partP538k19h19_59 (chainP538k19h19_60)))))))

private theorem partP538k19h19_61 : entry false policyP538k19h19 19 19 254000 213341 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP538k19h19_62 : entry false policyP538k19h19 19 19 213341 166589 5 1648007 500000 1000000 = true := by
  decide +kernel

private theorem chainP538k19h19_63 : ChainAt false policyP538k19h19 19 19 166589 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166589) < 500000)

private theorem chainP538k19h19_0 : ChainAt false policyP538k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP538k19h19_1 (ChainAt.cons partP538k19h19_2 (ChainAt.cons partP538k19h19_3 (ChainAt.cons partP538k19h19_4 (chainP538k19h19_5))))) (ChainAt.cons partP538k19h19_61 (ChainAt.cons partP538k19h19_62 (chainP538k19h19_63)))

private theorem coverP538k19h19 : Covers false policyP538k19h19 19 19 :=
  chainP538k19h19_0

theorem rangeP538k19h19 : Section false 538 574 19 19 :=
  section_of (N:=538) (M:=574) (k:=19) (H:=19) (p:=12195) (u:=99972) (P:=37282) coverP538k19h19 tollP538k19h19 gainP538k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
