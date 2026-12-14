module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 519 to 537, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP519k16h16 : Mid.Policy := ⟨519, 537, 37, 16, 10938, 98551, false⟩

private theorem gainP519k16h16 : WorstPoint.Gram.checkGain false 16 32161 519 19 = true := by
  decide +kernel

private theorem tollP519k16h16 : WorstPoint.crestToll policyP519k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP519k16h16_1 : entry false policyP519k16h16 16 16 254000 227482 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP519k16h16_2 : entry false policyP519k16h16 16 16 227482 216797 4 1912805 0 500000 = true := by
  decide +kernel

private theorem partP519k16h16_3 : entry false policyP519k16h16 16 16 216797 211317 4 1867461 0 500000 = true := by
  decide +kernel

private theorem partP519k16h16_4 : entry false policyP519k16h16 16 16 211317 208442 4 1843771 0 500000 = true := by
  decide +kernel

private theorem partP519k16h16_6 : entry false policyP519k16h16 16 16 208442 192577 4 1831219 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_7 : entry false policyP519k16h16 16 16 192577 182981 4 1760345 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_8 : entry false policyP519k16h16 16 16 182981 173027 4 1716053 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_9 : entry false policyP519k16h16 16 16 173027 166500 4 1668863 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_10 : entry false policyP519k16h16 16 16 166500 162445 4 1637179 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_11 : entry false policyP519k16h16 16 16 162445 159430 4 1617181 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_12 : entry false policyP519k16h16 16 16 159430 157336 4 1602149 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_13 : entry false policyP519k16h16 16 16 157336 155781 4 1591627 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_14 : entry false policyP519k16h16 16 16 155781 154191 4 1583767 0 250000 = true := by
  decide +kernel

private theorem partP519k16h16_16 : entry false policyP519k16h16 16 16 154191 141457 4 1575689 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_17 : entry false policyP519k16h16 16 16 141457 131812 4 1509433 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_18 : entry false policyP519k16h16 16 16 131812 124138 4 1457239 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_19 : entry false policyP519k16h16 16 16 124138 114353 4 1414331 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_20 : entry false policyP519k16h16 16 16 114353 103783 4 1357647 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_21 : entry false policyP519k16h16 16 16 103783 96225 4 1293617 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_22 : entry false policyP519k16h16 16 16 96225 91239 4 1245809 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_23 : entry false policyP519k16h16 16 16 91239 87765 4 1213233 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_24 : entry false policyP519k16h16 16 16 87765 84835 5 1190009 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_25 : entry false policyP519k16h16 16 16 84835 83127 5 1170059 0 125000 = true := by
  decide +kernel

private theorem partP519k16h16_27 : entry false policyP519k16h16 16 16 83127 74519 5 1158273 0 62500 = true := by
  decide +kernel

private theorem partP519k16h16_28 : entry false policyP519k16h16 16 16 74519 68088 5 1096929 0 62500 = true := by
  decide +kernel

private theorem partP519k16h16_29 : entry false policyP519k16h16 16 16 68088 63669 5 1048749 0 62500 = true := by
  decide +kernel

private theorem partP519k16h16_30 : entry false policyP519k16h16 16 16 63669 60726 5 1014311 0 62500 = true := by
  decide +kernel

private theorem partP519k16h16_31 : entry false policyP519k16h16 16 16 60726 58473 5 990707 0 62500 = true := by
  decide +kernel

private theorem partP519k16h16_33 : entry false policyP519k16h16 16 16 58473 54583 4 819135791382 0 31250 = true := by
  decide +kernel

private theorem partP519k16h16_34 : entry false policyP519k16h16 16 16 54583 48739 4 836057775578 0 31250 = true := by
  decide +kernel

private theorem partP519k16h16_35 : entry false policyP519k16h16 16 16 48739 40053 4 861777749854 0 31250 = true := by
  decide +kernel

private theorem partP519k16h16_36 : entry false policyP519k16h16 16 16 40053 26979 4 900697706226 0 31250 = true := by
  decide +kernel

private theorem partP519k16h16_37 : entry false policyP519k16h16 16 16 26979 3374 4 662012 0 31250 = true := by
  decide +kernel

private theorem partP519k16h16_38 : entry false policyP519k16h16 16 16 3374 0 2 237346 0 31250 = true := by
  decide +kernel

private theorem partP519k16h16_39 : entry false policyP519k16h16 16 16 58473 52684 5 897847 31250 62500 = true := by
  decide +kernel

private theorem partP519k16h16_40 : entry false policyP519k16h16 16 16 52684 47632 5 677431517492 31250 62500 = true := by
  decide +kernel

private theorem partP519k16h16_41 : entry false policyP519k16h16 16 16 47632 40190 5 698755484600 31250 62500 = true := by
  decide +kernel

private theorem partP519k16h16_42 : entry false policyP519k16h16 16 16 40190 27648 4 697538 31250 62500 = true := by
  decide +kernel

private theorem partP519k16h16_43 : entry false policyP519k16h16 16 16 27648 3779 4 510530 31250 62500 = true := by
  decide +kernel

private theorem chainP519k16h16_44 : ChainAt false policyP519k16h16 16 16 3779 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 3779) < 31250)

private theorem chainP519k16h16_32 : ChainAt false policyP519k16h16 16 16 58473 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP519k16h16_33 (ChainAt.cons partP519k16h16_34 (ChainAt.cons partP519k16h16_35 (ChainAt.cons partP519k16h16_36 (ChainAt.cons partP519k16h16_37 (ChainAt.endAt partP519k16h16_38)))))) (ChainAt.cons partP519k16h16_39 (ChainAt.cons partP519k16h16_40 (ChainAt.cons partP519k16h16_41 (ChainAt.cons partP519k16h16_42 (ChainAt.cons partP519k16h16_43 (chainP519k16h16_44))))))

private theorem chainP519k16h16_27 : ChainAt false policyP519k16h16 16 16 83127 0 62500 :=
  ChainAt.cons partP519k16h16_27 (ChainAt.cons partP519k16h16_28 (ChainAt.cons partP519k16h16_29 (ChainAt.cons partP519k16h16_30 (ChainAt.cons partP519k16h16_31 (chainP519k16h16_32)))))

private theorem partP519k16h16_45 : entry false policyP519k16h16 16 16 83127 72485 5 1049599 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_46 : entry false policyP519k16h16 16 16 72485 64538 5 951821 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_47 : entry false policyP519k16h16 16 16 64538 58783 5 870429 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_48 : entry false policyP519k16h16 16 16 58783 54785 5 805393 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_49 : entry false policyP519k16h16 16 16 54785 51006 5 756249 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_50 : entry false policyP519k16h16 16 16 51006 47254 5 705954 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_51 : entry false policyP519k16h16 16 16 47254 39746 5 651238 62500 125000 = true := by
  decide +kernel

private theorem partP519k16h16_52 : entry false policyP519k16h16 16 16 39746 24521 5 519310 62500 125000 = true := by
  decide +kernel

private theorem chainP519k16h16_53 : ChainAt false policyP519k16h16 16 16 24521 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24521) < 62500)

private theorem chainP519k16h16_45 : ChainAt false policyP519k16h16 16 16 83127 62500 125000 :=
  ChainAt.cons partP519k16h16_45 (ChainAt.cons partP519k16h16_46 (ChainAt.cons partP519k16h16_47 (ChainAt.cons partP519k16h16_48 (ChainAt.cons partP519k16h16_49 (ChainAt.cons partP519k16h16_50 (ChainAt.cons partP519k16h16_51 (ChainAt.cons partP519k16h16_52 (chainP519k16h16_53))))))))

private theorem chainP519k16h16_26 : ChainAt false policyP519k16h16 16 16 83127 0 125000 :=
  ChainAt.split (mid:=62500) (chainP519k16h16_27) (chainP519k16h16_45)

private theorem partP519k16h16_54 : entry false policyP519k16h16 16 16 154191 135535 4 1491755 125000 250000 = true := by
  decide +kernel

private theorem partP519k16h16_55 : entry false policyP519k16h16 16 16 135535 114901 4 1364533 125000 250000 = true := by
  decide +kernel

private theorem partP519k16h16_56 : entry false policyP519k16h16 16 16 114901 100060 4 1204167 125000 250000 = true := by
  decide +kernel

private theorem partP519k16h16_57 : entry false policyP519k16h16 16 16 100060 88011 5 1069533 125000 250000 = true := by
  decide +kernel

private theorem partP519k16h16_58 : entry false policyP519k16h16 16 16 88011 74499 5 941061 125000 250000 = true := by
  decide +kernel

private theorem partP519k16h16_59 : entry false policyP519k16h16 16 16 74499 59687 5 759467 125000 250000 = true := by
  decide +kernel

private theorem partP519k16h16_60 : entry false policyP519k16h16 16 16 59687 40789 5 387259 125000 250000 = true := by
  decide +kernel

private theorem chainP519k16h16_61 : ChainAt false policyP519k16h16 16 16 40789 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40789) < 125000)

private theorem chainP519k16h16_15 : ChainAt false policyP519k16h16 16 16 154191 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP519k16h16_16 (ChainAt.cons partP519k16h16_17 (ChainAt.cons partP519k16h16_18 (ChainAt.cons partP519k16h16_19 (ChainAt.cons partP519k16h16_20 (ChainAt.cons partP519k16h16_21 (ChainAt.cons partP519k16h16_22 (ChainAt.cons partP519k16h16_23 (ChainAt.cons partP519k16h16_24 (ChainAt.cons partP519k16h16_25 (chainP519k16h16_26))))))))))) (ChainAt.cons partP519k16h16_54 (ChainAt.cons partP519k16h16_55 (ChainAt.cons partP519k16h16_56 (ChainAt.cons partP519k16h16_57 (ChainAt.cons partP519k16h16_58 (ChainAt.cons partP519k16h16_59 (ChainAt.cons partP519k16h16_60 (chainP519k16h16_61))))))))

private theorem chainP519k16h16_13 : ChainAt false policyP519k16h16 16 16 157336 0 250000 :=
  ChainAt.cons partP519k16h16_13 (ChainAt.cons partP519k16h16_14 (chainP519k16h16_15))

private theorem partP519k16h16_62 : entry false policyP519k16h16 16 16 208442 179618 4 1763999 250000 500000 = true := by
  decide +kernel

private theorem partP519k16h16_63 : entry false policyP519k16h16 16 16 179618 157144 4 1565137 250000 500000 = true := by
  decide +kernel

private theorem partP519k16h16_64 : entry false policyP519k16h16 16 16 157144 127495 4 1379247 250000 500000 = true := by
  decide +kernel

private theorem partP519k16h16_65 : entry false policyP519k16h16 16 16 127495 96719 4 1043445 250000 500000 = true := by
  decide +kernel

private theorem chainP519k16h16_66 : ChainAt false policyP519k16h16 16 16 96719 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 96719) < 250000)

private theorem chainP519k16h16_5 : ChainAt false policyP519k16h16 16 16 208442 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP519k16h16_6 (ChainAt.cons partP519k16h16_7 (ChainAt.cons partP519k16h16_8 (ChainAt.cons partP519k16h16_9 (ChainAt.cons partP519k16h16_10 (ChainAt.cons partP519k16h16_11 (ChainAt.cons partP519k16h16_12 (chainP519k16h16_13)))))))) (ChainAt.cons partP519k16h16_62 (ChainAt.cons partP519k16h16_63 (ChainAt.cons partP519k16h16_64 (ChainAt.cons partP519k16h16_65 (chainP519k16h16_66)))))

private theorem partP519k16h16_67 : entry false policyP519k16h16 16 16 254000 205388 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP519k16h16_68 : entry false policyP519k16h16 16 16 205388 149160 4 1539987 500000 1000000 = true := by
  decide +kernel

private theorem chainP519k16h16_69 : ChainAt false policyP519k16h16 16 16 149160 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 149160) < 500000)

private theorem chainP519k16h16_0 : ChainAt false policyP519k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP519k16h16_1 (ChainAt.cons partP519k16h16_2 (ChainAt.cons partP519k16h16_3 (ChainAt.cons partP519k16h16_4 (chainP519k16h16_5))))) (ChainAt.cons partP519k16h16_67 (ChainAt.cons partP519k16h16_68 (chainP519k16h16_69)))

private theorem coverP519k16h16 : Covers false policyP519k16h16 16 16 :=
  chainP519k16h16_0

theorem rangeP519k16h16 : Section false 519 537 16 16 :=
  section_of (N:=519) (M:=537) (k:=16) (H:=16) (p:=10938) (u:=98551) (P:=32161) coverP519k16h16 tollP519k16h16 gainP519k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
