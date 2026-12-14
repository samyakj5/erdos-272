module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 519 to 537, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP519k17h17 : Mid.Policy := ⟨519, 537, 37, 17, 11449, 99436, false⟩

private theorem gainP519k17h17 : WorstPoint.Gram.checkGain false 17 34061 519 19 = true := by
  decide +kernel

private theorem tollP519k17h17 : WorstPoint.crestToll policyP519k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP519k17h17_1 : entry false policyP519k17h17 17 17 254000 228647 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP519k17h17_2 : entry false policyP519k17h17 17 17 228647 217421 4 1917683 0 500000 = true := by
  decide +kernel

private theorem partP519k17h17_3 : entry false policyP519k17h17 17 17 217421 211966 4 1870139 0 500000 = true := by
  decide +kernel

private theorem partP519k17h17_4 : entry false policyP519k17h17 17 17 211966 210098 4 1846593 0 500000 = true := by
  decide +kernel

private theorem partP519k17h17_6 : entry false policyP519k17h17 17 17 210098 195010 4 1838459 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_7 : entry false policyP519k17h17 17 17 195010 186333 4 1771399 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_8 : entry false policyP519k17h17 17 17 186333 181677 4 1731655 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_9 : entry false policyP519k17h17 17 17 181677 174774 4 1709945 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_10 : entry false policyP519k17h17 17 17 174774 170516 4 1677241 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_11 : entry false policyP519k17h17 17 17 170516 167331 4 1656745 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_12 : entry false policyP519k17h17 17 17 167331 165186 4 1641247 0 250000 = true := by
  decide +kernel

private theorem partP519k17h17_14 : entry false policyP519k17h17 17 17 165186 153703 4 1630725 0 125000 = true := by
  decide +kernel

private theorem partP519k17h17_15 : entry false policyP519k17h17 17 17 153703 144694 4 1573201 0 125000 = true := by
  decide +kernel

private theorem partP519k17h17_16 : entry false policyP519k17h17 17 17 144694 137691 4 1526549 0 125000 = true := by
  decide +kernel

private theorem partP519k17h17_17 : entry false policyP519k17h17 17 17 137691 132654 4 1489271 0 125000 = true := by
  decide +kernel

private theorem partP519k17h17_18 : entry false policyP519k17h17 17 17 132654 129450 4 1461869 0 125000 = true := by
  decide +kernel

private theorem partP519k17h17_19 : entry false policyP519k17h17 17 17 129450 126820 4 1444169 0 125000 = true := by
  decide +kernel

private theorem partP519k17h17_21 : entry false policyP519k17h17 17 17 126820 117473 4 1429473 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_22 : entry false policyP519k17h17 17 17 117473 106482 5 1375975 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_23 : entry false policyP519k17h17 17 17 106482 97203 5 1310265 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_24 : entry false policyP519k17h17 17 17 97203 89562 5 1252097 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_25 : entry false policyP519k17h17 17 17 89562 84127 5 1202079 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_26 : entry false policyP519k17h17 17 17 84127 80157 5 1165189 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_27 : entry false policyP519k17h17 17 17 80157 77418 5 1137483 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_28 : entry false policyP519k17h17 17 17 77418 75766 5 1117965 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_29 : entry false policyP519k17h17 17 17 75766 73966 5 690321796346 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_30 : entry false policyP519k17h17 17 17 73966 71620 5 697619790486 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_31 : entry false policyP519k17h17 17 17 71620 68678 5 707175782652 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_32 : entry false policyP519k17h17 17 17 68678 64856 5 719223772482 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_33 : entry false policyP519k17h17 17 17 64856 59738 5 734987758660 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_34 : entry false policyP519k17h17 17 17 59738 53207 5 756301738956 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_35 : entry false policyP519k17h17 17 17 53207 44066 5 927666 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_36 : entry false policyP519k17h17 17 17 44066 29713 5 844678 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_37 : entry false policyP519k17h17 17 17 29713 7604 5 694500 0 62500 = true := by
  decide +kernel

private theorem partP519k17h17_38 : entry false policyP519k17h17 17 17 7604 0 2 353804 0 62500 = true := by
  decide +kernel

private theorem chainP519k17h17_27 : ChainAt false policyP519k17h17 17 17 80157 0 62500 :=
  ChainAt.cons partP519k17h17_27 (ChainAt.cons partP519k17h17_28 (ChainAt.cons partP519k17h17_29 (ChainAt.cons partP519k17h17_30 (ChainAt.cons partP519k17h17_31 (ChainAt.cons partP519k17h17_32 (ChainAt.cons partP519k17h17_33 (ChainAt.cons partP519k17h17_34 (ChainAt.cons partP519k17h17_35 (ChainAt.cons partP519k17h17_36 (ChainAt.cons partP519k17h17_37 (ChainAt.endAt partP519k17h17_38)))))))))))

private theorem partP519k17h17_39 : entry false policyP519k17h17 17 17 126820 110913 5 1372879 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_40 : entry false policyP519k17h17 17 17 110913 98265 5 1265887 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_41 : entry false policyP519k17h17 17 17 98265 88165 5 1173009 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_42 : entry false policyP519k17h17 17 17 88165 80616 5 1092429 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_43 : entry false policyP519k17h17 17 17 80616 75403 5 1027487 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_44 : entry false policyP519k17h17 17 17 75403 72128 5 979751 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_45 : entry false policyP519k17h17 17 17 72128 70107 5 948337 62500 125000 = true := by
  decide +kernel

private theorem partP519k17h17_47 : entry false policyP519k17h17 17 17 70107 63372 5 478987407320 62500 93750 = true := by
  decide +kernel

private theorem partP519k17h17_48 : entry false policyP519k17h17 17 17 63372 54634 5 505825363546 62500 93750 = true := by
  decide +kernel

private theorem partP519k17h17_49 : entry false policyP519k17h17 17 17 54634 43315 5 541193295508 62500 93750 = true := by
  decide +kernel

private theorem partP519k17h17_50 : entry false policyP519k17h17 17 17 43315 25236 5 586800 62500 93750 = true := by
  decide +kernel

private theorem chainP519k17h17_51 : ChainAt false policyP519k17h17 17 17 25236 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 25236) < 62500)

private theorem partP519k17h17_52 : entry false policyP519k17h17 17 17 70107 64046 5 830365 93750 125000 = true := by
  decide +kernel

private theorem partP519k17h17_53 : entry false policyP519k17h17 17 17 64046 57373 5 749180 93750 125000 = true := by
  decide +kernel

private theorem partP519k17h17_54 : entry false policyP519k17h17 17 17 57373 46807 5 643194 93750 125000 = true := by
  decide +kernel

private theorem partP519k17h17_55 : entry false policyP519k17h17 17 17 46807 24116 5 457142834218 93750 125000 = true := by
  decide +kernel

private theorem chainP519k17h17_56 : ChainAt false policyP519k17h17 17 17 24116 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24116) < 93750)

private theorem chainP519k17h17_46 : ChainAt false policyP519k17h17 17 17 70107 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP519k17h17_47 (ChainAt.cons partP519k17h17_48 (ChainAt.cons partP519k17h17_49 (ChainAt.cons partP519k17h17_50 (chainP519k17h17_51))))) (ChainAt.cons partP519k17h17_52 (ChainAt.cons partP519k17h17_53 (ChainAt.cons partP519k17h17_54 (ChainAt.cons partP519k17h17_55 (chainP519k17h17_56)))))

private theorem chainP519k17h17_45 : ChainAt false policyP519k17h17 17 17 72128 62500 125000 :=
  ChainAt.cons partP519k17h17_45 (chainP519k17h17_46)

private theorem chainP519k17h17_20 : ChainAt false policyP519k17h17 17 17 126820 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP519k17h17_21 (ChainAt.cons partP519k17h17_22 (ChainAt.cons partP519k17h17_23 (ChainAt.cons partP519k17h17_24 (ChainAt.cons partP519k17h17_25 (ChainAt.cons partP519k17h17_26 (chainP519k17h17_27))))))) (ChainAt.cons partP519k17h17_39 (ChainAt.cons partP519k17h17_40 (ChainAt.cons partP519k17h17_41 (ChainAt.cons partP519k17h17_42 (ChainAt.cons partP519k17h17_43 (ChainAt.cons partP519k17h17_44 (chainP519k17h17_45)))))))

private theorem partP519k17h17_57 : entry false policyP519k17h17 17 17 165186 148105 4 1560941 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_58 : entry false policyP519k17h17 17 17 148105 130452 4 1451739 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_59 : entry false policyP519k17h17 17 17 130452 117013 4 1327257 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_60 : entry false policyP519k17h17 17 17 117013 107357 5 1221805 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_61 : entry false policyP519k17h17 17 17 107357 98456 5 1138299 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_62 : entry false policyP519k17h17 17 17 98456 89443 5 1053623 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_63 : entry false policyP519k17h17 17 17 89443 80650 5 957561 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_64 : entry false policyP519k17h17 17 17 80650 72069 5 849055 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_65 : entry false policyP519k17h17 17 17 72069 63628 5 719333 125000 250000 = true := by
  decide +kernel

private theorem partP519k17h17_66 : entry false policyP519k17h17 17 17 63628 52011 5 276012814822 125000 250000 = true := by
  decide +kernel

private theorem chainP519k17h17_67 : ChainAt false policyP519k17h17 17 17 52011 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 52011) < 125000)

private theorem chainP519k17h17_13 : ChainAt false policyP519k17h17 17 17 165186 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP519k17h17_14 (ChainAt.cons partP519k17h17_15 (ChainAt.cons partP519k17h17_16 (ChainAt.cons partP519k17h17_17 (ChainAt.cons partP519k17h17_18 (ChainAt.cons partP519k17h17_19 (chainP519k17h17_20))))))) (ChainAt.cons partP519k17h17_57 (ChainAt.cons partP519k17h17_58 (ChainAt.cons partP519k17h17_59 (ChainAt.cons partP519k17h17_60 (ChainAt.cons partP519k17h17_61 (ChainAt.cons partP519k17h17_62 (ChainAt.cons partP519k17h17_63 (ChainAt.cons partP519k17h17_64 (ChainAt.cons partP519k17h17_65 (ChainAt.cons partP519k17h17_66 (chainP519k17h17_67)))))))))))

private theorem partP519k17h17_68 : entry false policyP519k17h17 17 17 210098 183022 4 1774477 250000 500000 = true := by
  decide +kernel

private theorem partP519k17h17_69 : entry false policyP519k17h17 17 17 183022 163659 4 1590521 250000 500000 = true := by
  decide +kernel

private theorem partP519k17h17_70 : entry false policyP519k17h17 17 17 163659 138043 4 1436959 250000 500000 = true := by
  decide +kernel

private theorem partP519k17h17_71 : entry false policyP519k17h17 17 17 138043 113761 5 1182267 250000 500000 = true := by
  decide +kernel

private theorem partP519k17h17_72 : entry false policyP519k17h17 17 17 113761 82210 5 769909 250000 500000 = true := by
  decide +kernel

private theorem chainP519k17h17_73 : ChainAt false policyP519k17h17 17 17 82210 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 82210) < 250000)

private theorem chainP519k17h17_5 : ChainAt false policyP519k17h17 17 17 210098 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP519k17h17_6 (ChainAt.cons partP519k17h17_7 (ChainAt.cons partP519k17h17_8 (ChainAt.cons partP519k17h17_9 (ChainAt.cons partP519k17h17_10 (ChainAt.cons partP519k17h17_11 (ChainAt.cons partP519k17h17_12 (chainP519k17h17_13)))))))) (ChainAt.cons partP519k17h17_68 (ChainAt.cons partP519k17h17_69 (ChainAt.cons partP519k17h17_70 (ChainAt.cons partP519k17h17_71 (ChainAt.cons partP519k17h17_72 (chainP519k17h17_73))))))

private theorem partP519k17h17_74 : entry false policyP519k17h17 17 17 254000 207438 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP519k17h17_75 : entry false policyP519k17h17 17 17 207438 155523 4 1569809 500000 1000000 = true := by
  decide +kernel

private theorem chainP519k17h17_76 : ChainAt false policyP519k17h17 17 17 155523 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 155523) < 500000)

private theorem chainP519k17h17_0 : ChainAt false policyP519k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP519k17h17_1 (ChainAt.cons partP519k17h17_2 (ChainAt.cons partP519k17h17_3 (ChainAt.cons partP519k17h17_4 (chainP519k17h17_5))))) (ChainAt.cons partP519k17h17_74 (ChainAt.cons partP519k17h17_75 (chainP519k17h17_76)))

private theorem coverP519k17h17 : Covers false policyP519k17h17 17 17 :=
  chainP519k17h17_0

theorem rangeP519k17h17 : Section false 519 537 17 17 :=
  section_of (N:=519) (M:=537) (k:=17) (H:=17) (p:=11449) (u:=99436) (P:=34061) coverP519k17h17 tollP519k17h17 gainP519k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
