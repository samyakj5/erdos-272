module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 518, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k18h18 : Mid.Policy := ⟨500, 518, 37, 18, 12175, 105440, false⟩

private theorem gainL500k18h18 : WorstPoint.Gram.checkGain true 17 41731 500 19 = true := by
  decide +kernel

private theorem tollL500k18h18 : WorstPoint.crestToll policyL500k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k18h18_1 : entry false policyL500k18h18 18 18 254000 241906 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k18h18_2 : entry false policyL500k18h18 18 18 241906 239411 4 1972359 0 500000 = true := by
  decide +kernel

private theorem partL500k18h18_4 : entry false policyL500k18h18 18 18 239411 224323 5 1962187 0 250000 = true := by
  decide +kernel

private theorem partL500k18h18_5 : entry false policyL500k18h18 18 18 224323 213506 5 1899511 0 250000 = true := by
  decide +kernel

private theorem partL500k18h18_6 : entry false policyL500k18h18 18 18 213506 209038 5 1853271 0 250000 = true := by
  decide +kernel

private theorem partL500k18h18_7 : entry false policyL500k18h18 18 18 209038 207106 5 1833829 0 250000 = true := by
  decide +kernel

private theorem partL500k18h18_9 : entry false policyL500k18h18 18 18 207106 196666 5 1825359 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_10 : entry false policyL500k18h18 18 18 196666 191255 5 1778883 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_11 : entry false policyL500k18h18 18 18 191255 185352 5 1754311 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_12 : entry false policyL500k18h18 18 18 185352 181936 5 1727103 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_13 : entry false policyL500k18h18 18 18 181936 177451 5 1711161 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_14 : entry false policyL500k18h18 18 18 177451 175332 5 1689999 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_15 : entry false policyL500k18h18 18 18 175332 172875 5 1679909 0 125000 = true := by
  decide +kernel

private theorem partL500k18h18_17 : entry false policyL500k18h18 18 18 172875 162654 5 1668131 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_18 : entry false policyL500k18h18 18 18 162654 155230 5 1618217 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_19 : entry false policyL500k18h18 18 18 155230 148713 5 1580971 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_20 : entry false policyL500k18h18 18 18 148713 143788 5 1547535 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_21 : entry false policyL500k18h18 18 18 143788 141110 5 1521777 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_22 : entry false policyL500k18h18 18 18 141110 138381 5 1507587 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_23 : entry false policyL500k18h18 18 18 138381 136684 5 1492985 0 62500 = true := by
  decide +kernel

private theorem partL500k18h18_25 : entry false policyL500k18h18 18 18 136684 130131 5 1483833 0 31250 = true := by
  decide +kernel

private theorem partL500k18h18_26 : entry false policyL500k18h18 18 18 130131 121170 5 468061916008 0 31250 = true := by
  decide +kernel

private theorem partL500k18h18_27 : entry false policyL500k18h18 18 18 121170 107851 5 500913898292 0 31250 = true := by
  decide +kernel

private theorem partL500k18h18_28 : entry false policyL500k18h18 18 18 107851 88446 5 550683869310 0 31250 = true := by
  decide +kernel

private theorem partL500k18h18_29 : entry false policyL500k18h18 18 18 88446 62372 5 625367819962 0 31250 = true := by
  decide +kernel

private theorem partL500k18h18_30 : entry false policyL500k18h18 18 18 62372 29554 5 730247734222 0 31250 = true := by
  decide +kernel

private theorem partL500k18h18_31 : entry false policyL500k18h18 18 18 29554 0 3 692652 0 31250 = true := by
  decide +kernel

private theorem chainL500k18h18_27 : ChainAt false policyL500k18h18 18 18 121170 0 31250 :=
  ChainAt.cons partL500k18h18_27 (ChainAt.cons partL500k18h18_28 (ChainAt.cons partL500k18h18_29 (ChainAt.cons partL500k18h18_30 (ChainAt.endAt partL500k18h18_31))))

private theorem partL500k18h18_32 : entry false policyL500k18h18 18 18 136684 128376 5 1460647 31250 62500 = true := by
  decide +kernel

private theorem partL500k18h18_33 : entry false policyL500k18h18 18 18 128376 117515 5 360161772250 31250 62500 = true := by
  decide +kernel

private theorem partL500k18h18_34 : entry false policyL500k18h18 18 18 117515 102105 5 399593745430 31250 62500 = true := by
  decide +kernel

private theorem partL500k18h18_35 : entry false policyL500k18h18 18 18 102105 81387 5 456795702254 31250 62500 = true := by
  decide +kernel

private theorem partL500k18h18_36 : entry false policyL500k18h18 18 18 81387 54964 5 536219631386 31250 62500 = true := by
  decide +kernel

private theorem partL500k18h18_37 : entry false policyL500k18h18 18 18 54964 22788 5 642223505544 31250 62500 = true := by
  decide +kernel

private theorem partL500k18h18_38 : entry false policyL500k18h18 18 18 22788 0 3 411760 31250 62500 = true := by
  decide +kernel

private theorem chainL500k18h18_34 : ChainAt false policyL500k18h18 18 18 117515 31250 62500 :=
  ChainAt.cons partL500k18h18_34 (ChainAt.cons partL500k18h18_35 (ChainAt.cons partL500k18h18_36 (ChainAt.cons partL500k18h18_37 (ChainAt.endAt partL500k18h18_38))))

private theorem chainL500k18h18_24 : ChainAt false policyL500k18h18 18 18 136684 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL500k18h18_25 (ChainAt.cons partL500k18h18_26 (chainL500k18h18_27))) (ChainAt.cons partL500k18h18_32 (ChainAt.cons partL500k18h18_33 (chainL500k18h18_34)))

private theorem partL500k18h18_39 : entry false policyL500k18h18 18 18 172875 160398 5 1640507 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_40 : entry false policyL500k18h18 18 18 160398 150243 5 1572913 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_41 : entry false policyL500k18h18 18 18 150243 141887 5 1515467 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_42 : entry false policyL500k18h18 18 18 141887 136119 5 1466347 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_43 : entry false policyL500k18h18 18 18 136119 128958 5 1431359 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_44 : entry false policyL500k18h18 18 18 128958 122823 5 1386565 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_45 : entry false policyL500k18h18 18 18 122823 115804 5 267059613938 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_46 : entry false policyL500k18h18 18 18 115804 106669 5 292349592174 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_47 : entry false policyL500k18h18 18 18 106669 94585 5 325703561292 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_48 : entry false policyL500k18h18 18 18 94585 79256 5 370629515018 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_49 : entry false policyL500k18h18 18 18 79256 61244 5 429021444302 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_50 : entry false policyL500k18h18 18 18 61244 37747 5 833940 62500 125000 = true := by
  decide +kernel

private theorem partL500k18h18_51 : entry false policyL500k18h18 18 18 37747 0 5 475800 62500 125000 = true := by
  decide +kernel

private theorem chainL500k18h18_49 : ChainAt false policyL500k18h18 18 18 79256 62500 125000 :=
  ChainAt.cons partL500k18h18_49 (ChainAt.cons partL500k18h18_50 (ChainAt.endAt partL500k18h18_51))

private theorem chainL500k18h18_16 : ChainAt false policyL500k18h18 18 18 172875 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL500k18h18_17 (ChainAt.cons partL500k18h18_18 (ChainAt.cons partL500k18h18_19 (ChainAt.cons partL500k18h18_20 (ChainAt.cons partL500k18h18_21 (ChainAt.cons partL500k18h18_22 (ChainAt.cons partL500k18h18_23 (chainL500k18h18_24)))))))) (ChainAt.cons partL500k18h18_39 (ChainAt.cons partL500k18h18_40 (ChainAt.cons partL500k18h18_41 (ChainAt.cons partL500k18h18_42 (ChainAt.cons partL500k18h18_43 (ChainAt.cons partL500k18h18_44 (ChainAt.cons partL500k18h18_45 (ChainAt.cons partL500k18h18_46 (ChainAt.cons partL500k18h18_47 (ChainAt.cons partL500k18h18_48 (chainL500k18h18_49)))))))))))

private theorem chainL500k18h18_13 : ChainAt false policyL500k18h18 18 18 181936 0 125000 :=
  ChainAt.cons partL500k18h18_13 (ChainAt.cons partL500k18h18_14 (ChainAt.cons partL500k18h18_15 (chainL500k18h18_16)))

private theorem partL500k18h18_52 : entry false policyL500k18h18 18 18 207106 192803 4 1796493 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_53 : entry false policyL500k18h18 18 18 192803 181351 5 1720385 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_54 : entry false policyL500k18h18 18 18 181351 171824 5 1656471 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_55 : entry false policyL500k18h18 18 18 171824 165221 5 1600991 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_56 : entry false policyL500k18h18 18 18 165221 159974 5 1561155 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_57 : entry false policyL500k18h18 18 18 159974 156175 5 1528613 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_58 : entry false policyL500k18h18 18 18 156175 153387 5 1504521 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_59 : entry false policyL500k18h18 18 18 153387 148411 5 1486543 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_60 : entry false policyL500k18h18 18 18 148411 142073 5 1453783 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_61 : entry false policyL500k18h18 18 18 142073 136843 5 1410713 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_62 : entry false policyL500k18h18 18 18 136843 132726 5 1373925 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_63 : entry false policyL500k18h18 18 18 132726 129585 5 1344091 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_64 : entry false policyL500k18h18 18 18 129585 127144 5 1320769 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_65 : entry false policyL500k18h18 18 18 127144 125292 5 1302287 125000 250000 = true := by
  decide +kernel

private theorem partL500k18h18_67 : entry false policyL500k18h18 18 18 125292 118507 5 1288043 125000 187500 = true := by
  decide +kernel

private theorem partL500k18h18_68 : entry false policyL500k18h18 18 18 118507 112462 5 59853293940 125000 187500 = true := by
  decide +kernel

private theorem partL500k18h18_69 : entry false policyL500k18h18 18 18 112462 104585 5 81225264606 125000 187500 = true := by
  decide +kernel

private theorem partL500k18h18_70 : entry false policyL500k18h18 18 18 104585 94848 5 109383222206 125000 187500 = true := by
  decide +kernel

private theorem partL500k18h18_71 : entry false policyL500k18h18 18 18 94848 82706 5 1016622 125000 187500 = true := by
  decide +kernel

private theorem partL500k18h18_72 : entry false policyL500k18h18 18 18 82706 65605 5 876126 125000 187500 = true := by
  decide +kernel

private theorem partL500k18h18_73 : entry false policyL500k18h18 18 18 65605 36589 5 254324844258 125000 187500 = true := by
  decide +kernel

private theorem chainL500k18h18_74 : ChainAt false policyL500k18h18 18 18 36589 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 36589) < 125000)

private theorem chainL500k18h18_70 : ChainAt false policyL500k18h18 18 18 104585 125000 187500 :=
  ChainAt.cons partL500k18h18_70 (ChainAt.cons partL500k18h18_71 (ChainAt.cons partL500k18h18_72 (ChainAt.cons partL500k18h18_73 (chainL500k18h18_74))))

private theorem partL500k18h18_75 : entry false policyL500k18h18 18 18 125292 114969 5 1183305 187500 250000 = true := by
  decide +kernel

private theorem partL500k18h18_76 : entry false policyL500k18h18 18 18 114969 107101 5 1072915 187500 250000 = true := by
  decide +kernel

private theorem partL500k18h18_77 : entry false policyL500k18h18 18 18 107101 96010 5 975182 187500 250000 = true := by
  decide +kernel

private theorem partL500k18h18_78 : entry false policyL500k18h18 18 18 96010 76937 5 800460 187500 250000 = true := by
  decide +kernel

private theorem chainL500k18h18_79 : ChainAt false policyL500k18h18 18 18 76937 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 76937) < 187500)

private theorem chainL500k18h18_78 : ChainAt false policyL500k18h18 18 18 96010 187500 250000 :=
  ChainAt.cons partL500k18h18_78 (chainL500k18h18_79)

private theorem chainL500k18h18_66 : ChainAt false policyL500k18h18 18 18 125292 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL500k18h18_67 (ChainAt.cons partL500k18h18_68 (ChainAt.cons partL500k18h18_69 (chainL500k18h18_70)))) (ChainAt.cons partL500k18h18_75 (ChainAt.cons partL500k18h18_76 (ChainAt.cons partL500k18h18_77 (chainL500k18h18_78))))

private theorem chainL500k18h18_56 : ChainAt false policyL500k18h18 18 18 165221 125000 250000 :=
  ChainAt.cons partL500k18h18_56 (ChainAt.cons partL500k18h18_57 (ChainAt.cons partL500k18h18_58 (ChainAt.cons partL500k18h18_59 (ChainAt.cons partL500k18h18_60 (ChainAt.cons partL500k18h18_61 (ChainAt.cons partL500k18h18_62 (ChainAt.cons partL500k18h18_63 (ChainAt.cons partL500k18h18_64 (ChainAt.cons partL500k18h18_65 (chainL500k18h18_66))))))))))

private theorem chainL500k18h18_8 : ChainAt false policyL500k18h18 18 18 207106 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL500k18h18_9 (ChainAt.cons partL500k18h18_10 (ChainAt.cons partL500k18h18_11 (ChainAt.cons partL500k18h18_12 (chainL500k18h18_13))))) (ChainAt.cons partL500k18h18_52 (ChainAt.cons partL500k18h18_53 (ChainAt.cons partL500k18h18_54 (ChainAt.cons partL500k18h18_55 (chainL500k18h18_56)))))

private theorem partL500k18h18_80 : entry false policyL500k18h18 18 18 239411 213312 5 1947423 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_81 : entry false policyL500k18h18 18 18 213312 199479 4 1794573 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_82 : entry false policyL500k18h18 18 18 199479 188713 5 1705695 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_83 : entry false policyL500k18h18 18 18 188713 183284 5 1631683 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_84 : entry false policyL500k18h18 18 18 183284 175679 5 1592451 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_85 : entry false policyL500k18h18 18 18 175679 163940 5 1534985 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_86 : entry false policyL500k18h18 18 18 163940 149951 5 1439369 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_87 : entry false policyL500k18h18 18 18 149951 135855 5 1310741 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_88 : entry false policyL500k18h18 18 18 135855 120659 5 1155909 250000 500000 = true := by
  decide +kernel

private theorem partL500k18h18_89 : entry false policyL500k18h18 18 18 120659 103753 5 929907 250000 500000 = true := by
  decide +kernel

private theorem chainL500k18h18_90 : ChainAt false policyL500k18h18 18 18 103753 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103753) < 250000)

private theorem chainL500k18h18_89 : ChainAt false policyL500k18h18 18 18 120659 250000 500000 :=
  ChainAt.cons partL500k18h18_89 (chainL500k18h18_90)

private theorem chainL500k18h18_3 : ChainAt false policyL500k18h18 18 18 239411 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k18h18_4 (ChainAt.cons partL500k18h18_5 (ChainAt.cons partL500k18h18_6 (ChainAt.cons partL500k18h18_7 (chainL500k18h18_8))))) (ChainAt.cons partL500k18h18_80 (ChainAt.cons partL500k18h18_81 (ChainAt.cons partL500k18h18_82 (ChainAt.cons partL500k18h18_83 (ChainAt.cons partL500k18h18_84 (ChainAt.cons partL500k18h18_85 (ChainAt.cons partL500k18h18_86 (ChainAt.cons partL500k18h18_87 (ChainAt.cons partL500k18h18_88 (chainL500k18h18_89))))))))))

private theorem partL500k18h18_91 : entry false policyL500k18h18 18 18 254000 220201 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k18h18_92 : entry false policyL500k18h18 18 18 220201 180274 5 1728339 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k18h18_93 : ChainAt false policyL500k18h18 18 18 180274 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180274) < 500000)

private theorem chainL500k18h18_0 : ChainAt false policyL500k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k18h18_1 (ChainAt.cons partL500k18h18_2 (chainL500k18h18_3))) (ChainAt.cons partL500k18h18_91 (ChainAt.cons partL500k18h18_92 (chainL500k18h18_93)))

private theorem coverL500k18h18 : Covers false policyL500k18h18 18 18 :=
  chainL500k18h18_0

theorem rangeL500k18h18 : Section 500 518 18 18 :=
  section_of (N:=500) (M:=518) (k:=18) (H:=18) (p:=12175) (u:=105440) (P:=41731) coverL500k18h18 tollL500k18h18 gainL500k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
