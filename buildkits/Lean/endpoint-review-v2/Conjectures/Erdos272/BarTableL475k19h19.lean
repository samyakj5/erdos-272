module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 499, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k19h19 : Mid.Policy := ⟨475, 499, 36, 19, 13596, 107329, false⟩

private theorem gainL475k19h19 : WorstPoint.Gram.checkGain true 18 44024 475 25 = true := by
  decide +kernel

private theorem tollL475k19h19 : WorstPoint.crestToll policyL475k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k19h19_1 : entry false policyL475k19h19 19 19 254000 250860 5 1999 0 500000 = true := by
  decide +kernel

private theorem partL475k19h19_3 : entry false policyL475k19h19 19 19 250860 237038 5 1999 0 250000 = true := by
  decide +kernel

private theorem partL475k19h19_4 : entry false policyL475k19h19 19 19 237038 233175 5 1952463 0 250000 = true := by
  decide +kernel

private theorem partL475k19h19_5 : entry false policyL475k19h19 19 19 233175 231649 5 1936529 0 250000 = true := by
  decide +kernel

private theorem partL475k19h19_7 : entry false policyL475k19h19 19 19 231649 222540 5 1930199 0 125000 = true := by
  decide +kernel

private theorem partL475k19h19_8 : entry false policyL475k19h19 19 19 222540 214091 5 1891967 0 125000 = true := by
  decide +kernel

private theorem partL475k19h19_9 : entry false policyL475k19h19 19 19 214091 210175 5 1855801 0 125000 = true := by
  decide +kernel

private theorem partL475k19h19_10 : entry false policyL475k19h19 19 19 210175 208404 5 1838795 0 125000 = true := by
  decide +kernel

private theorem partL475k19h19_11 : entry false policyL475k19h19 19 19 208404 206748 5 1831053 0 125000 = true := by
  decide +kernel

private theorem partL475k19h19_13 : entry false policyL475k19h19 19 19 206748 198670 5 1823785 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_14 : entry false policyL475k19h19 19 19 198670 193241 5 1787899 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_15 : entry false policyL475k19h19 19 19 193241 189569 5 1763369 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_16 : entry false policyL475k19h19 19 19 189569 185086 5 1746583 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_17 : entry false policyL475k19h19 19 19 185086 182603 5 1725867 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_18 : entry false policyL475k19h19 19 19 182603 180986 5 1714285 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_19 : entry false policyL475k19h19 19 19 180986 178954 5 266411973108 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_20 : entry false policyL475k19h19 19 19 178954 176177 5 273193970312 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_21 : entry false policyL475k19h19 19 19 176177 171923 5 282493966430 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_22 : entry false policyL475k19h19 19 19 171923 166501 5 296811960354 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_23 : entry false policyL475k19h19 19 19 166501 158578 5 315185952366 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_24 : entry false policyL475k19h19 19 19 158578 147978 5 342297940172 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_25 : entry false policyL475k19h19 19 19 147978 133220 5 379071922788 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_26 : entry false policyL475k19h19 19 19 133220 114384 5 431277896250 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_27 : entry false policyL475k19h19 19 19 114384 87276 5 499735857564 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_28 : entry false policyL475k19h19 19 19 87276 53915 5 602239788940 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_29 : entry false policyL475k19h19 19 19 53915 16415 5 933786 0 62500 = true := by
  decide +kernel

private theorem partL475k19h19_30 : entry false policyL475k19h19 19 19 16415 0 2 517486 0 62500 = true := by
  decide +kernel

private theorem chainL475k19h19_27 : ChainAt false policyL475k19h19 19 19 114384 0 62500 :=
  ChainAt.cons partL475k19h19_27 (ChainAt.cons partL475k19h19_28 (ChainAt.cons partL475k19h19_29 (ChainAt.endAt partL475k19h19_30)))

private theorem chainL475k19h19_13 : ChainAt false policyL475k19h19 19 19 206748 0 62500 :=
  ChainAt.cons partL475k19h19_13 (ChainAt.cons partL475k19h19_14 (ChainAt.cons partL475k19h19_15 (ChainAt.cons partL475k19h19_16 (ChainAt.cons partL475k19h19_17 (ChainAt.cons partL475k19h19_18 (ChainAt.cons partL475k19h19_19 (ChainAt.cons partL475k19h19_20 (ChainAt.cons partL475k19h19_21 (ChainAt.cons partL475k19h19_22 (ChainAt.cons partL475k19h19_23 (ChainAt.cons partL475k19h19_24 (ChainAt.cons partL475k19h19_25 (ChainAt.cons partL475k19h19_26 (chainL475k19h19_27))))))))))))))

private theorem partL475k19h19_31 : entry false policyL475k19h19 19 19 206748 196764 5 1810357 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_32 : entry false policyL475k19h19 19 19 196764 190051 5 1762133 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_33 : entry false policyL475k19h19 19 19 190051 183400 5 1728889 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_34 : entry false policyL475k19h19 19 19 183400 177931 5 1695257 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_35 : entry false policyL475k19h19 19 19 177931 173179 5 54303721352 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_36 : entry false policyL475k19h19 19 19 173179 166181 5 69897712012 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_37 : entry false policyL475k19h19 19 19 166181 156955 5 93045697670 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_38 : entry false policyL475k19h19 19 19 156955 144550 5 123907677602 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_39 : entry false policyL475k19h19 19 19 144550 128415 5 166047648240 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_40 : entry false policyL475k19h19 19 19 128415 105764 5 222023605126 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_41 : entry false policyL475k19h19 19 19 105764 78159 5 303011532032 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_42 : entry false policyL475k19h19 19 19 78159 47190 5 405941411252 62500 125000 = true := by
  decide +kernel

private theorem partL475k19h19_43 : entry false policyL475k19h19 19 19 47190 5932 5 650256 62500 125000 = true := by
  decide +kernel

private theorem chainL475k19h19_44 : ChainAt false policyL475k19h19 19 19 5932 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 5932) < 62500)

private theorem chainL475k19h19_31 : ChainAt false policyL475k19h19 19 19 206748 62500 125000 :=
  ChainAt.cons partL475k19h19_31 (ChainAt.cons partL475k19h19_32 (ChainAt.cons partL475k19h19_33 (ChainAt.cons partL475k19h19_34 (ChainAt.cons partL475k19h19_35 (ChainAt.cons partL475k19h19_36 (ChainAt.cons partL475k19h19_37 (ChainAt.cons partL475k19h19_38 (ChainAt.cons partL475k19h19_39 (ChainAt.cons partL475k19h19_40 (ChainAt.cons partL475k19h19_41 (ChainAt.cons partL475k19h19_42 (ChainAt.cons partL475k19h19_43 (chainL475k19h19_44)))))))))))))

private theorem chainL475k19h19_12 : ChainAt false policyL475k19h19 19 19 206748 0 125000 :=
  ChainAt.split (mid:=62500) (chainL475k19h19_13) (chainL475k19h19_31)

private theorem partL475k19h19_45 : entry false policyL475k19h19 19 19 231649 220841 5 1918999 125000 250000 = true := by
  decide +kernel

private theorem partL475k19h19_46 : entry false policyL475k19h19 19 19 220841 209682 5 1866199 125000 250000 = true := by
  decide +kernel

private theorem partL475k19h19_47 : entry false policyL475k19h19 19 19 209682 204734 5 1809805 125000 250000 = true := by
  decide +kernel

private theorem partL475k19h19_48 : entry false policyL475k19h19 19 19 204734 202160 5 1784133 125000 250000 = true := by
  decide +kernel

private theorem partL475k19h19_49 : entry false policyL475k19h19 19 19 202160 200794 5 1770607 125000 250000 = true := by
  decide +kernel

private theorem partL475k19h19_51 : entry false policyL475k19h19 19 19 200794 192291 5 1763379 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_52 : entry false policyL475k19h19 19 19 192291 182835 5 1717587 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_53 : entry false policyL475k19h19 19 19 182835 176421 5 1664917 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_54 : entry false policyL475k19h19 19 19 176421 170231 5 1628040 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_55 : entry false policyL475k19h19 19 19 170231 162026 5 1591488 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_56 : entry false policyL475k19h19 19 19 162026 151730 5 1541436 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_57 : entry false policyL475k19h19 19 19 151730 136538 5 1475730 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_58 : entry false policyL475k19h19 19 19 136538 116777 5 1371740 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_59 : entry false policyL475k19h19 19 19 116777 92639 5 41017260866 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_60 : entry false policyL475k19h19 19 19 92639 64724 5 993056 125000 187500 = true := by
  decide +kernel

private theorem partL475k19h19_61 : entry false policyL475k19h19 19 19 64724 22811 5 230510798694 125000 187500 = true := by
  decide +kernel

private theorem chainL475k19h19_62 : ChainAt false policyL475k19h19 19 19 22811 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 22811) < 125000)

private theorem chainL475k19h19_51 : ChainAt false policyL475k19h19 19 19 200794 125000 187500 :=
  ChainAt.cons partL475k19h19_51 (ChainAt.cons partL475k19h19_52 (ChainAt.cons partL475k19h19_53 (ChainAt.cons partL475k19h19_54 (ChainAt.cons partL475k19h19_55 (ChainAt.cons partL475k19h19_56 (ChainAt.cons partL475k19h19_57 (ChainAt.cons partL475k19h19_58 (ChainAt.cons partL475k19h19_59 (ChainAt.cons partL475k19h19_60 (ChainAt.cons partL475k19h19_61 (chainL475k19h19_62)))))))))))

private theorem partL475k19h19_63 : entry false policyL475k19h19 19 19 200794 187051 5 1741373 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_64 : entry false policyL475k19h19 19 19 187051 177489 5 1658063 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_65 : entry false policyL475k19h19 19 19 177489 171156 5 1596739 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_66 : entry false policyL475k19h19 19 19 171156 162716 5 1554360 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_67 : entry false policyL475k19h19 19 19 162716 150157 5 1495384 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_68 : entry false policyL475k19h19 19 19 150157 133741 5 1401342 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_69 : entry false policyL475k19h19 19 19 133741 113426 5 1263450 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_70 : entry false policyL475k19h19 19 19 113426 89103 5 1054864 187500 250000 = true := by
  decide +kernel

private theorem partL475k19h19_71 : entry false policyL475k19h19 19 19 89103 49766 5 637436 187500 250000 = true := by
  decide +kernel

private theorem chainL475k19h19_72 : ChainAt false policyL475k19h19 19 19 49766 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 49766) < 187500)

private theorem chainL475k19h19_63 : ChainAt false policyL475k19h19 19 19 200794 187500 250000 :=
  ChainAt.cons partL475k19h19_63 (ChainAt.cons partL475k19h19_64 (ChainAt.cons partL475k19h19_65 (ChainAt.cons partL475k19h19_66 (ChainAt.cons partL475k19h19_67 (ChainAt.cons partL475k19h19_68 (ChainAt.cons partL475k19h19_69 (ChainAt.cons partL475k19h19_70 (ChainAt.cons partL475k19h19_71 (chainL475k19h19_72)))))))))

private theorem chainL475k19h19_50 : ChainAt false policyL475k19h19 19 19 200794 125000 250000 :=
  ChainAt.split (mid:=187500) (chainL475k19h19_51) (chainL475k19h19_63)

private theorem chainL475k19h19_6 : ChainAt false policyL475k19h19 19 19 231649 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k19h19_7 (ChainAt.cons partL475k19h19_8 (ChainAt.cons partL475k19h19_9 (ChainAt.cons partL475k19h19_10 (ChainAt.cons partL475k19h19_11 (chainL475k19h19_12)))))) (ChainAt.cons partL475k19h19_45 (ChainAt.cons partL475k19h19_46 (ChainAt.cons partL475k19h19_47 (ChainAt.cons partL475k19h19_48 (ChainAt.cons partL475k19h19_49 (chainL475k19h19_50))))))

private theorem partL475k19h19_73 : entry false policyL475k19h19 19 19 250860 225514 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_74 : entry false policyL475k19h19 19 19 225514 214049 5 1868169 250000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_75 : entry false policyL475k19h19 19 19 214049 210808 5 1799137 250000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_76 : entry false policyL475k19h19 19 19 210808 209319 5 1778943 250000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_78 : entry false policyL475k19h19 19 19 209319 201172 5 1769559 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_79 : entry false policyL475k19h19 19 19 201172 191563 5 1716923 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_80 : entry false policyL475k19h19 19 19 191563 186072 5 1651739 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_81 : entry false policyL475k19h19 19 19 186072 182552 5 1612771 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_82 : entry false policyL475k19h19 19 19 182552 177978 5 1587051 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_83 : entry false policyL475k19h19 19 19 177978 171881 5 1552689 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_84 : entry false policyL475k19h19 19 19 171881 165147 5 1505049 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_85 : entry false policyL475k19h19 19 19 165147 156995 5 1449644 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_86 : entry false policyL475k19h19 19 19 156995 147442 5 1377882 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_87 : entry false policyL475k19h19 19 19 147442 134372 5 1285432 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_88 : entry false policyL475k19h19 19 19 134372 113442 5 1137418 250000 375000 = true := by
  decide +kernel

private theorem partL475k19h19_89 : entry false policyL475k19h19 19 19 113442 76983 5 760094 250000 375000 = true := by
  decide +kernel

private theorem chainL475k19h19_90 : ChainAt false policyL475k19h19 19 19 76983 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 76983) < 250000)

private theorem chainL475k19h19_83 : ChainAt false policyL475k19h19 19 19 177978 250000 375000 :=
  ChainAt.cons partL475k19h19_83 (ChainAt.cons partL475k19h19_84 (ChainAt.cons partL475k19h19_85 (ChainAt.cons partL475k19h19_86 (ChainAt.cons partL475k19h19_87 (ChainAt.cons partL475k19h19_88 (ChainAt.cons partL475k19h19_89 (chainL475k19h19_90)))))))

private theorem partL475k19h19_91 : entry false policyL475k19h19 19 19 209319 190788 5 1709781 375000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_92 : entry false policyL475k19h19 19 19 190788 174433 5 1539291 375000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_93 : entry false policyL475k19h19 19 19 174433 157108 5 1349501 375000 500000 = true := by
  decide +kernel

private theorem partL475k19h19_94 : entry false policyL475k19h19 19 19 157108 126085 5 1031096 375000 500000 = true := by
  decide +kernel

private theorem chainL475k19h19_95 : ChainAt false policyL475k19h19 19 19 126085 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 126085) < 375000)

private theorem chainL475k19h19_77 : ChainAt false policyL475k19h19 19 19 209319 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL475k19h19_78 (ChainAt.cons partL475k19h19_79 (ChainAt.cons partL475k19h19_80 (ChainAt.cons partL475k19h19_81 (ChainAt.cons partL475k19h19_82 (chainL475k19h19_83)))))) (ChainAt.cons partL475k19h19_91 (ChainAt.cons partL475k19h19_92 (ChainAt.cons partL475k19h19_93 (ChainAt.cons partL475k19h19_94 (chainL475k19h19_95)))))

private theorem chainL475k19h19_2 : ChainAt false policyL475k19h19 19 19 250860 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k19h19_3 (ChainAt.cons partL475k19h19_4 (ChainAt.cons partL475k19h19_5 (chainL475k19h19_6)))) (ChainAt.cons partL475k19h19_73 (ChainAt.cons partL475k19h19_74 (ChainAt.cons partL475k19h19_75 (ChainAt.cons partL475k19h19_76 (chainL475k19h19_77)))))

private theorem partL475k19h19_96 : entry false policyL475k19h19 19 19 254000 230660 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL475k19h19_97 : entry false policyL475k19h19 19 19 230660 204074 5 1836001 500000 1000000 = true := by
  decide +kernel

private theorem partL475k19h19_98 : entry false policyL475k19h19 19 19 204074 172967 5 1519963 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k19h19_99 : ChainAt false policyL475k19h19 19 19 172967 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 172967) < 500000)

private theorem chainL475k19h19_0 : ChainAt false policyL475k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k19h19_1 (chainL475k19h19_2)) (ChainAt.cons partL475k19h19_96 (ChainAt.cons partL475k19h19_97 (ChainAt.cons partL475k19h19_98 (chainL475k19h19_99))))

private theorem coverL475k19h19 : Covers false policyL475k19h19 19 19 :=
  chainL475k19h19_0

theorem rangeL475k19h19 : Section 475 499 19 19 :=
  section_of (N:=475) (M:=499) (k:=19) (H:=19) (p:=13596) (u:=107329) (P:=44024) coverL475k19h19 tollL475k19h19 gainL475k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
