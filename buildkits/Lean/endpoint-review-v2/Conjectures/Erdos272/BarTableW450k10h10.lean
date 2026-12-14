module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k10h10 : Mid.Policy := ⟨450, 499, 36, 10, 9381, 92093, false⟩

private theorem gainW450k10h10 : WorstPoint.Gram.checkGain false 10 17363 450 50 = true := by
  decide +kernel

private theorem tollW450k10h10 : WorstPoint.crestToll policyW450k10h10 10 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k10h10_1 : entry false policyW450k10h10 10 10 254000 246303 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW450k10h10_3 : entry false policyW450k10h10 10 10 246303 227981 2 1990159 0 250000 = true := by
  decide +kernel

private theorem partW450k10h10_4 : entry false policyW450k10h10 10 10 227981 220212 2 1914897 0 250000 = true := by
  decide +kernel

private theorem partW450k10h10_5 : entry false policyW450k10h10 10 10 220212 216118 2 1882073 0 250000 = true := by
  decide +kernel

private theorem partW450k10h10_6 : entry false policyW450k10h10 10 10 216118 214218 2 1864541 0 250000 = true := by
  decide +kernel

private theorem partW450k10h10_7 : entry false policyW450k10h10 10 10 214218 212766 2 1856349 0 250000 = true := by
  decide +kernel

private theorem partW450k10h10_9 : entry false policyW450k10h10 10 10 212766 202174 2 1850065 0 125000 = true := by
  decide +kernel

private theorem partW450k10h10_10 : entry false policyW450k10h10 10 10 202174 196114 2 1803553 0 125000 = true := by
  decide +kernel

private theorem partW450k10h10_11 : entry false policyW450k10h10 10 10 196114 193311 2 1776393 0 125000 = true := by
  decide +kernel

private theorem partW450k10h10_12 : entry false policyW450k10h10 10 10 193311 191363 2 1763687 0 125000 = true := by
  decide +kernel

private theorem partW450k10h10_14 : entry false policyW450k10h10 10 10 191363 180194 2 1754805 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_15 : entry false policyW450k10h10 10 10 180194 171786 2 1702973 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_16 : entry false policyW450k10h10 10 10 171786 163039 2 4047666931 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_17 : entry false policyW450k10h10 10 10 163039 151206 2 4047624171 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_18 : entry false policyW450k10h10 10 10 151206 137882 2 4047564457 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_19 : entry false policyW450k10h10 10 10 137882 122367 2 4047494347 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_20 : entry false policyW450k10h10 10 10 122367 104157 2 4047408287 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_21 : entry false policyW450k10h10 10 10 104157 83874 2 4049299985 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_22 : entry false policyW450k10h10 10 10 83874 67658 2 3849167291 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_23 : entry false policyW450k10h10 10 10 67658 57136 2 3649049097 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_24 : entry false policyW450k10h10 10 10 57136 48844 3 3648964775 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_25 : entry false policyW450k10h10 10 10 48844 40964 3 3850892879 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_26 : entry false policyW450k10h10 10 10 40964 33509 3 3870818455 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_27 : entry false policyW450k10h10 10 10 33509 26879 3 3870741091 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_28 : entry false policyW450k10h10 10 10 26879 20211 3 3870664665 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_29 : entry false policyW450k10h10 10 10 20211 12253 3 3670577333 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_30 : entry false policyW450k10h10 10 10 12253 3872 3 3470451245 0 62500 = true := by
  decide +kernel

private theorem partW450k10h10_31 : entry false policyW450k10h10 10 10 3872 0 3 2668256571 0 62500 = true := by
  decide +kernel

private theorem chainW450k10h10_27 : ChainAt false policyW450k10h10 10 10 33509 0 62500 :=
  ChainAt.cons partW450k10h10_27 (ChainAt.cons partW450k10h10_28 (ChainAt.cons partW450k10h10_29 (ChainAt.cons partW450k10h10_30 (ChainAt.endAt partW450k10h10_31))))

private theorem partW450k10h10_32 : entry false policyW450k10h10 10 10 191363 181119 2 1735441 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_33 : entry false policyW450k10h10 10 10 181119 173009 2 1683555 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_34 : entry false policyW450k10h10 10 10 173009 164763 2 4047645263 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_35 : entry false policyW450k10h10 10 10 164763 155260 2 4047600961 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_36 : entry false policyW450k10h10 10 10 155260 143721 2 4047548185 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_37 : entry false policyW450k10h10 10 10 143721 130518 2 4047481327 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_38 : entry false policyW450k10h10 10 10 130518 112677 2 4047400505 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_39 : entry false policyW450k10h10 10 10 112677 93453 2 4049282291 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_40 : entry false policyW450k10h10 10 10 93453 75499 2 4049139471 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_41 : entry false policyW450k10h10 10 10 75499 63882 2 3848984503 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_42 : entry false policyW450k10h10 10 10 63882 53153 3 4050867357 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_43 : entry false policyW450k10h10 10 10 53153 43394 3 4050739091 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_44 : entry false policyW450k10h10 10 10 43394 31304 3 4070592253 62500 125000 = true := by
  decide +kernel

private theorem partW450k10h10_45 : entry false policyW450k10h10 10 10 31304 10923 3 4072262483 62500 125000 = true := by
  decide +kernel

private theorem chainW450k10h10_46 : ChainAt false policyW450k10h10 10 10 10923 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 10923) < 62500)

private theorem chainW450k10h10_45 : ChainAt false policyW450k10h10 10 10 31304 62500 125000 :=
  ChainAt.cons partW450k10h10_45 (chainW450k10h10_46)

private theorem chainW450k10h10_13 : ChainAt false policyW450k10h10 10 10 191363 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW450k10h10_14 (ChainAt.cons partW450k10h10_15 (ChainAt.cons partW450k10h10_16 (ChainAt.cons partW450k10h10_17 (ChainAt.cons partW450k10h10_18 (ChainAt.cons partW450k10h10_19 (ChainAt.cons partW450k10h10_20 (ChainAt.cons partW450k10h10_21 (ChainAt.cons partW450k10h10_22 (ChainAt.cons partW450k10h10_23 (ChainAt.cons partW450k10h10_24 (ChainAt.cons partW450k10h10_25 (ChainAt.cons partW450k10h10_26 (chainW450k10h10_27)))))))))))))) (ChainAt.cons partW450k10h10_32 (ChainAt.cons partW450k10h10_33 (ChainAt.cons partW450k10h10_34 (ChainAt.cons partW450k10h10_35 (ChainAt.cons partW450k10h10_36 (ChainAt.cons partW450k10h10_37 (ChainAt.cons partW450k10h10_38 (ChainAt.cons partW450k10h10_39 (ChainAt.cons partW450k10h10_40 (ChainAt.cons partW450k10h10_41 (ChainAt.cons partW450k10h10_42 (ChainAt.cons partW450k10h10_43 (ChainAt.cons partW450k10h10_44 (chainW450k10h10_45))))))))))))))

private theorem partW450k10h10_47 : entry false policyW450k10h10 10 10 212766 202042 2 1825593 125000 250000 = true := by
  decide +kernel

private theorem partW450k10h10_48 : entry false policyW450k10h10 10 10 202042 196485 2 1769985 125000 250000 = true := by
  decide +kernel

private theorem partW450k10h10_49 : entry false policyW450k10h10 10 10 196485 193111 2 1740351 125000 250000 = true := by
  decide +kernel

private theorem partW450k10h10_50 : entry false policyW450k10h10 10 10 193111 191168 2 1722065 125000 250000 = true := by
  decide +kernel

private theorem partW450k10h10_51 : entry false policyW450k10h10 10 10 191168 189647 2 1711431 125000 250000 = true := by
  decide +kernel

private theorem partW450k10h10_53 : entry false policyW450k10h10 10 10 189647 179819 2 1703053 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_54 : entry false policyW450k10h10 10 10 179819 171915 2 1647699 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_55 : entry false policyW450k10h10 10 10 171915 164983 2 1601531 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_56 : entry false policyW450k10h10 10 10 164983 156856 2 4047563743 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_57 : entry false policyW450k10h10 10 10 156856 146882 2 4047512921 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_58 : entry false policyW450k10h10 10 10 146882 130924 2 4047447581 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_59 : entry false policyW450k10h10 10 10 130924 113137 2 4049334821 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_60 : entry false policyW450k10h10 10 10 113137 94427 2 4049193229 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_61 : entry false policyW450k10h10 10 10 94427 78095 2 4049016237 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_62 : entry false policyW450k10h10 10 10 78095 62419 3 4050817639 125000 187500 = true := by
  decide +kernel

private theorem partW450k10h10_63 : entry false policyW450k10h10 10 10 62419 46241 3 502397 125000 187500 = true := by
  decide +kernel

private theorem chainW450k10h10_64 : ChainAt false policyW450k10h10 10 10 46241 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 46241) < 125000)

private theorem partW450k10h10_65 : entry false policyW450k10h10 10 10 189647 178826 2 1674211 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_66 : entry false policyW450k10h10 10 10 178826 170016 2 1605499 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_67 : entry false policyW450k10h10 10 10 170016 162394 2 1546571 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_68 : entry false policyW450k10h10 10 10 162394 152027 2 1493073 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_69 : entry false policyW450k10h10 10 10 152027 138202 2 4047419933 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_70 : entry false policyW450k10h10 10 10 138202 121541 2 4049307011 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_71 : entry false policyW450k10h10 10 10 121541 104080 2 4049149087 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_72 : entry false policyW450k10h10 10 10 104080 86195 2 4048937137 187500 250000 = true := by
  decide +kernel

private theorem partW450k10h10_73 : entry false policyW450k10h10 10 10 86195 61583 3 520519 187500 250000 = true := by
  decide +kernel

private theorem chainW450k10h10_74 : ChainAt false policyW450k10h10 10 10 61583 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 61583) < 187500)

private theorem chainW450k10h10_52 : ChainAt false policyW450k10h10 10 10 189647 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partW450k10h10_53 (ChainAt.cons partW450k10h10_54 (ChainAt.cons partW450k10h10_55 (ChainAt.cons partW450k10h10_56 (ChainAt.cons partW450k10h10_57 (ChainAt.cons partW450k10h10_58 (ChainAt.cons partW450k10h10_59 (ChainAt.cons partW450k10h10_60 (ChainAt.cons partW450k10h10_61 (ChainAt.cons partW450k10h10_62 (ChainAt.cons partW450k10h10_63 (chainW450k10h10_64)))))))))))) (ChainAt.cons partW450k10h10_65 (ChainAt.cons partW450k10h10_66 (ChainAt.cons partW450k10h10_67 (ChainAt.cons partW450k10h10_68 (ChainAt.cons partW450k10h10_69 (ChainAt.cons partW450k10h10_70 (ChainAt.cons partW450k10h10_71 (ChainAt.cons partW450k10h10_72 (ChainAt.cons partW450k10h10_73 (chainW450k10h10_74))))))))))

private theorem chainW450k10h10_51 : ChainAt false policyW450k10h10 10 10 191168 125000 250000 :=
  ChainAt.cons partW450k10h10_51 (chainW450k10h10_52)

private theorem chainW450k10h10_8 : ChainAt false policyW450k10h10 10 10 212766 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW450k10h10_9 (ChainAt.cons partW450k10h10_10 (ChainAt.cons partW450k10h10_11 (ChainAt.cons partW450k10h10_12 (chainW450k10h10_13))))) (ChainAt.cons partW450k10h10_47 (ChainAt.cons partW450k10h10_48 (ChainAt.cons partW450k10h10_49 (ChainAt.cons partW450k10h10_50 (chainW450k10h10_51)))))

private theorem partW450k10h10_75 : entry false policyW450k10h10 10 10 246303 212415 2 1985153 250000 500000 = true := by
  decide +kernel

private theorem partW450k10h10_76 : entry false policyW450k10h10 10 10 212415 204673 2 1788995 250000 500000 = true := by
  decide +kernel

private theorem partW450k10h10_77 : entry false policyW450k10h10 10 10 204673 202854 2 1739817 250000 500000 = true := by
  decide +kernel

private theorem partW450k10h10_79 : entry false policyW450k10h10 10 10 202854 192971 2 1727975 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_80 : entry false policyW450k10h10 10 10 192971 187560 2 1661521 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_81 : entry false policyW450k10h10 10 10 187560 184137 2 1623465 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_82 : entry false policyW450k10h10 10 10 184137 179586 2 1598707 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_83 : entry false policyW450k10h10 10 10 179586 175191 2 1564897 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_84 : entry false policyW450k10h10 10 10 175191 167642 2 1531187 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_85 : entry false policyW450k10h10 10 10 167642 159024 2 1470545 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_86 : entry false policyW450k10h10 10 10 159024 149946 2 1396285 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_87 : entry false policyW450k10h10 10 10 149946 138736 2 1310691 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_88 : entry false policyW450k10h10 10 10 138736 123928 2 1190405 250000 375000 = true := by
  decide +kernel

private theorem partW450k10h10_89 : entry false policyW450k10h10 10 10 123928 107812 2 987545 250000 375000 = true := by
  decide +kernel

private theorem chainW450k10h10_90 : ChainAt false policyW450k10h10 10 10 107812 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 107812) < 250000)

private theorem chainW450k10h10_85 : ChainAt false policyW450k10h10 10 10 167642 250000 375000 :=
  ChainAt.cons partW450k10h10_85 (ChainAt.cons partW450k10h10_86 (ChainAt.cons partW450k10h10_87 (ChainAt.cons partW450k10h10_88 (ChainAt.cons partW450k10h10_89 (chainW450k10h10_90)))))

private theorem partW450k10h10_91 : entry false policyW450k10h10 10 10 202854 185915 2 1653981 375000 500000 = true := by
  decide +kernel

private theorem partW450k10h10_92 : entry false policyW450k10h10 10 10 185915 168797 2 1487901 375000 500000 = true := by
  decide +kernel

private theorem partW450k10h10_93 : entry false policyW450k10h10 10 10 168797 141484 2 1268083 375000 500000 = true := by
  decide +kernel

private theorem chainW450k10h10_94 : ChainAt false policyW450k10h10 10 10 141484 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 141484) < 375000)

private theorem chainW450k10h10_78 : ChainAt false policyW450k10h10 10 10 202854 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partW450k10h10_79 (ChainAt.cons partW450k10h10_80 (ChainAt.cons partW450k10h10_81 (ChainAt.cons partW450k10h10_82 (ChainAt.cons partW450k10h10_83 (ChainAt.cons partW450k10h10_84 (chainW450k10h10_85))))))) (ChainAt.cons partW450k10h10_91 (ChainAt.cons partW450k10h10_92 (ChainAt.cons partW450k10h10_93 (chainW450k10h10_94))))

private theorem chainW450k10h10_2 : ChainAt false policyW450k10h10 10 10 246303 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW450k10h10_3 (ChainAt.cons partW450k10h10_4 (ChainAt.cons partW450k10h10_5 (ChainAt.cons partW450k10h10_6 (ChainAt.cons partW450k10h10_7 (chainW450k10h10_8)))))) (ChainAt.cons partW450k10h10_75 (ChainAt.cons partW450k10h10_76 (ChainAt.cons partW450k10h10_77 (chainW450k10h10_78))))

private theorem partW450k10h10_95 : entry false policyW450k10h10 10 10 254000 219597 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW450k10h10_96 : entry false policyW450k10h10 10 10 219597 186780 2 1721627 500000 1000000 = true := by
  decide +kernel

private theorem chainW450k10h10_97 : ChainAt false policyW450k10h10 10 10 186780 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186780) < 500000)

private theorem chainW450k10h10_0 : ChainAt false policyW450k10h10 10 10 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW450k10h10_1 (chainW450k10h10_2)) (ChainAt.cons partW450k10h10_95 (ChainAt.cons partW450k10h10_96 (chainW450k10h10_97)))

private theorem coverW450k10h10 : Covers false policyW450k10h10 10 10 :=
  chainW450k10h10_0

theorem rangeW450k10h10 : Section false 450 499 10 10 :=
  section_of (N:=450) (M:=499) (k:=10) (H:=10) (p:=9381) (u:=92093) (P:=17363) coverW450k10h10 tollW450k10h10 gainW450k10h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
