module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 518, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k17h17 : Mid.Policy := ⟨500, 518, 37, 17, 11896, 104105, false⟩

private theorem gainL500k17h17 : WorstPoint.Gram.checkGain true 16 38965 500 19 = true := by
  decide +kernel

private theorem tollL500k17h17 : WorstPoint.crestToll policyL500k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k17h17_1 : entry false policyL500k17h17 17 17 254000 238739 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k17h17_2 : entry false policyL500k17h17 17 17 238739 234711 4 1959439 0 500000 = true := by
  decide +kernel

private theorem partL500k17h17_3 : entry false policyL500k17h17 17 17 234711 232941 4 1942881 0 500000 = true := by
  decide +kernel

private theorem partL500k17h17_4 : entry false policyL500k17h17 17 17 232941 229010 4 1935561 0 500000 = true := by
  decide +kernel

private theorem partL500k17h17_5 : entry false policyL500k17h17 17 17 229010 227225 4 1919201 0 500000 = true := by
  decide +kernel

private theorem partL500k17h17_7 : entry false policyL500k17h17 17 17 227225 213206 4 1911727 0 250000 = true := by
  decide +kernel

private theorem partL500k17h17_8 : entry false policyL500k17h17 17 17 213206 206318 4 1851971 0 250000 = true := by
  decide +kernel

private theorem partL500k17h17_9 : entry false policyL500k17h17 17 17 206318 203116 4 1821891 0 250000 = true := by
  decide +kernel

private theorem partL500k17h17_10 : entry false policyL500k17h17 17 17 203116 199554 4 1807737 0 250000 = true := by
  decide +kernel

private theorem partL500k17h17_12 : entry false policyL500k17h17 17 17 199554 187910 4 1791861 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_13 : entry false policyL500k17h17 17 17 187910 180798 4 1738945 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_14 : entry false policyL500k17h17 17 17 180798 173948 4 1705815 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_15 : entry false policyL500k17h17 17 17 173948 169218 4 1673285 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_16 : entry false policyL500k17h17 17 17 169218 166371 4 1650447 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_17 : entry false policyL500k17h17 17 17 166371 163614 4 1636547 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_18 : entry false policyL500k17h17 17 17 163614 161908 4 1622971 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_19 : entry false policyL500k17h17 17 17 161908 159810 4 1614513 0 125000 = true := by
  decide +kernel

private theorem partL500k17h17_21 : entry false policyL500k17h17 17 17 159810 150147 4 1604051 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_22 : entry false policyL500k17h17 17 17 150147 143469 4 1554955 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_23 : entry false policyL500k17h17 17 17 143469 139063 4 1520095 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_24 : entry false policyL500k17h17 17 17 139063 135695 4 1496649 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_25 : entry false policyL500k17h17 17 17 135695 132514 5 1478475 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_26 : entry false policyL500k17h17 17 17 132514 130497 5 1461101 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_27 : entry false policyL500k17h17 17 17 130497 128874 5 1449977 0 62500 = true := by
  decide +kernel

private theorem partL500k17h17_29 : entry false policyL500k17h17 17 17 128874 122252 5 1440963 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_30 : entry false policyL500k17h17 17 17 122252 116123 5 1403585 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_31 : entry false policyL500k17h17 17 17 116123 110155 5 1368075 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_32 : entry false policyL500k17h17 17 17 110155 105072 5 1332587 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_33 : entry false policyL500k17h17 17 17 105072 100751 5 1301595 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_34 : entry false policyL500k17h17 17 17 100751 96361 5 583049857700 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_35 : entry false policyL500k17h17 17 17 96361 90069 5 599973846656 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_36 : entry false policyL500k17h17 17 17 90069 80978 5 624473829932 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_37 : entry false policyL500k17h17 17 17 80978 68015 5 660403803668 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_38 : entry false policyL500k17h17 17 17 68015 50239 5 712775760962 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_39 : entry false policyL500k17h17 17 17 50239 26398 5 786967688530 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_40 : entry false policyL500k17h17 17 17 26398 0 3 654900 0 31250 = true := by
  decide +kernel

private theorem partL500k17h17_41 : entry false policyL500k17h17 17 17 128874 118458 5 1415051 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_42 : entry false policyL500k17h17 17 17 118458 109420 5 1351727 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_43 : entry false policyL500k17h17 17 17 109420 102139 5 1294135 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_44 : entry false policyL500k17h17 17 17 102139 96699 5 1245691 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_45 : entry false policyL500k17h17 17 17 96699 91725 5 482537690690 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_46 : entry false policyL500k17h17 17 17 91725 84580 5 501565674282 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_47 : entry false policyL500k17h17 17 17 84580 74448 5 529205648934 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_48 : entry false policyL500k17h17 17 17 74448 60801 5 569051608700 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_49 : entry false policyL500k17h17 17 17 60801 42953 5 624003543984 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_50 : entry false policyL500k17h17 17 17 42953 19225 5 731696 31250 62500 = true := by
  decide +kernel

private theorem partL500k17h17_51 : entry false policyL500k17h17 17 17 19225 0 3 315506 31250 62500 = true := by
  decide +kernel

private theorem chainL500k17h17_28 : ChainAt false policyL500k17h17 17 17 128874 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL500k17h17_29 (ChainAt.cons partL500k17h17_30 (ChainAt.cons partL500k17h17_31 (ChainAt.cons partL500k17h17_32 (ChainAt.cons partL500k17h17_33 (ChainAt.cons partL500k17h17_34 (ChainAt.cons partL500k17h17_35 (ChainAt.cons partL500k17h17_36 (ChainAt.cons partL500k17h17_37 (ChainAt.cons partL500k17h17_38 (ChainAt.cons partL500k17h17_39 (ChainAt.endAt partL500k17h17_40)))))))))))) (ChainAt.cons partL500k17h17_41 (ChainAt.cons partL500k17h17_42 (ChainAt.cons partL500k17h17_43 (ChainAt.cons partL500k17h17_44 (ChainAt.cons partL500k17h17_45 (ChainAt.cons partL500k17h17_46 (ChainAt.cons partL500k17h17_47 (ChainAt.cons partL500k17h17_48 (ChainAt.cons partL500k17h17_49 (ChainAt.cons partL500k17h17_50 (ChainAt.endAt partL500k17h17_51)))))))))))

private theorem chainL500k17h17_27 : ChainAt false policyL500k17h17 17 17 130497 0 62500 :=
  ChainAt.cons partL500k17h17_27 (chainL500k17h17_28)

private theorem partL500k17h17_52 : entry false policyL500k17h17 17 17 159810 147266 4 1569649 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_53 : entry false policyL500k17h17 17 17 147266 138068 4 1498169 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_54 : entry false policyL500k17h17 17 17 138068 129442 4 1443285 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_55 : entry false policyL500k17h17 17 17 129442 120990 5 1389643 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_56 : entry false policyL500k17h17 17 17 120990 114805 5 1334769 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_57 : entry false policyL500k17h17 17 17 114805 109339 5 1292975 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_58 : entry false policyL500k17h17 17 17 109339 104824 5 1254745 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_59 : entry false policyL500k17h17 17 17 104824 100817 5 1222159 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_60 : entry false policyL500k17h17 17 17 100817 97567 5 1192403 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_61 : entry false policyL500k17h17 17 17 97567 95367 5 1167643 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_62 : entry false policyL500k17h17 17 17 95367 93441 5 1150539 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_63 : entry false policyL500k17h17 17 17 93441 91959 5 1135329 62500 125000 = true := by
  decide +kernel

private theorem partL500k17h17_65 : entry false policyL500k17h17 17 17 91959 86447 5 385791509254 62500 93750 = true := by
  decide +kernel

private theorem partL500k17h17_66 : entry false policyL500k17h17 17 17 86447 78874 5 406751484790 62500 93750 = true := by
  decide +kernel

private theorem partL500k17h17_67 : entry false policyL500k17h17 17 17 78874 68986 5 435897447718 62500 93750 = true := by
  decide +kernel

private theorem partL500k17h17_68 : entry false policyL500k17h17 17 17 68986 55952 5 474583391604 62500 93750 = true := by
  decide +kernel

private theorem partL500k17h17_69 : entry false policyL500k17h17 17 17 55952 39151 5 526735297716 62500 93750 = true := by
  decide +kernel

private theorem partL500k17h17_70 : entry false policyL500k17h17 17 17 39151 11708 5 506884 62500 93750 = true := by
  decide +kernel

private theorem chainL500k17h17_71 : ChainAt false policyL500k17h17 17 17 11708 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 11708) < 62500)

private theorem partL500k17h17_72 : entry false policyL500k17h17 17 17 91959 86293 5 1062273 93750 125000 = true := by
  decide +kernel

private theorem partL500k17h17_73 : entry false policyL500k17h17 17 17 86293 80838 5 293633302126 93750 125000 = true := by
  decide +kernel

private theorem partL500k17h17_74 : entry false policyL500k17h17 17 17 80838 73543 5 314289267424 93750 125000 = true := by
  decide +kernel

private theorem partL500k17h17_75 : entry false policyL500k17h17 17 17 73543 64044 5 342235214326 93750 125000 = true := by
  decide +kernel

private theorem partL500k17h17_76 : entry false policyL500k17h17 17 17 64044 51772 5 749152 93750 125000 = true := by
  decide +kernel

private theorem partL500k17h17_77 : entry false policyL500k17h17 17 17 51772 30419 5 427964957374 93750 125000 = true := by
  decide +kernel

private theorem chainL500k17h17_78 : ChainAt false policyL500k17h17 17 17 30419 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 30419) < 93750)

private theorem chainL500k17h17_64 : ChainAt false policyL500k17h17 17 17 91959 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL500k17h17_65 (ChainAt.cons partL500k17h17_66 (ChainAt.cons partL500k17h17_67 (ChainAt.cons partL500k17h17_68 (ChainAt.cons partL500k17h17_69 (ChainAt.cons partL500k17h17_70 (chainL500k17h17_71))))))) (ChainAt.cons partL500k17h17_72 (ChainAt.cons partL500k17h17_73 (ChainAt.cons partL500k17h17_74 (ChainAt.cons partL500k17h17_75 (ChainAt.cons partL500k17h17_76 (ChainAt.cons partL500k17h17_77 (chainL500k17h17_78)))))))

private theorem chainL500k17h17_58 : ChainAt false policyL500k17h17 17 17 109339 62500 125000 :=
  ChainAt.cons partL500k17h17_58 (ChainAt.cons partL500k17h17_59 (ChainAt.cons partL500k17h17_60 (ChainAt.cons partL500k17h17_61 (ChainAt.cons partL500k17h17_62 (ChainAt.cons partL500k17h17_63 (chainL500k17h17_64))))))

private theorem chainL500k17h17_20 : ChainAt false policyL500k17h17 17 17 159810 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL500k17h17_21 (ChainAt.cons partL500k17h17_22 (ChainAt.cons partL500k17h17_23 (ChainAt.cons partL500k17h17_24 (ChainAt.cons partL500k17h17_25 (ChainAt.cons partL500k17h17_26 (chainL500k17h17_27))))))) (ChainAt.cons partL500k17h17_52 (ChainAt.cons partL500k17h17_53 (ChainAt.cons partL500k17h17_54 (ChainAt.cons partL500k17h17_55 (ChainAt.cons partL500k17h17_56 (ChainAt.cons partL500k17h17_57 (chainL500k17h17_58)))))))

private theorem chainL500k17h17_13 : ChainAt false policyL500k17h17 17 17 187910 0 125000 :=
  ChainAt.cons partL500k17h17_13 (ChainAt.cons partL500k17h17_14 (ChainAt.cons partL500k17h17_15 (ChainAt.cons partL500k17h17_16 (ChainAt.cons partL500k17h17_17 (ChainAt.cons partL500k17h17_18 (ChainAt.cons partL500k17h17_19 (chainL500k17h17_20)))))))

private theorem partL500k17h17_79 : entry false policyL500k17h17 17 17 199554 182992 4 1756789 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_80 : entry false policyL500k17h17 17 17 182992 170886 4 1665807 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_81 : entry false policyL500k17h17 17 17 170886 162076 4 1595403 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_82 : entry false policyL500k17h17 17 17 162076 155203 4 1541749 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_83 : entry false policyL500k17h17 17 17 155203 150491 4 1498283 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_84 : entry false policyL500k17h17 17 17 150491 142471 4 1467585 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_85 : entry false policyL500k17h17 17 17 142471 135011 4 1413465 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_86 : entry false policyL500k17h17 17 17 135011 129710 4 1360749 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_87 : entry false policyL500k17h17 17 17 129710 125665 5 1321707 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_88 : entry false policyL500k17h17 17 17 125665 122143 5 1290927 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_89 : entry false policyL500k17h17 17 17 122143 119304 5 1263361 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_90 : entry false policyL500k17h17 17 17 119304 117383 5 1240581 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_91 : entry false policyL500k17h17 17 17 117383 115207 5 1224861 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_92 : entry false policyL500k17h17 17 17 115207 113343 5 1206743 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_93 : entry false policyL500k17h17 17 17 113343 111551 5 1190945 125000 250000 = true := by
  decide +kernel

private theorem partL500k17h17_95 : entry false policyL500k17h17 17 17 111551 104452 5 1175499 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_96 : entry false policyL500k17h17 17 17 104452 98269 5 1111583 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_97 : entry false policyL500k17h17 17 17 98269 93787 5 1051747 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_98 : entry false policyL500k17h17 17 17 93787 90165 5 1005397 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_99 : entry false policyL500k17h17 17 17 90165 87563 5 965735 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_100 : entry false policyL500k17h17 17 17 87563 85676 5 935817 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_101 : entry false policyL500k17h17 17 17 85676 84217 5 913269 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_102 : entry false policyL500k17h17 17 17 84217 82747 5 895293 125000 187500 = true := by
  decide +kernel

private theorem partL500k17h17_104 : entry false policyL500k17h17 17 17 82747 77478 5 194589071242 125000 153534 = true := by
  decide +kernel

private theorem partL500k17h17_105 : entry false policyL500k17h17 17 17 77478 70534 5 214389019068 125000 153534 = true := by
  decide +kernel

private theorem partL500k17h17_106 : entry false policyL500k17h17 17 17 70534 60725 5 692086 125000 153534 = true := by
  decide +kernel

private theorem partL500k17h17_107 : entry false policyL500k17h17 17 17 60725 39353 5 278612718274 125000 153534 = true := by
  decide +kernel

private theorem chainL500k17h17_108 : ChainAt false policyL500k17h17 17 17 39353 125000 153534 :=
  ChainAt.close (by decide +kernel : min 153534 (Maple.exteriorCost 39353) < 125000)

private theorem partL500k17h17_109 : entry false policyL500k17h17 17 17 82747 75884 5 747927 153534 187500 = true := by
  decide +kernel

private theorem partL500k17h17_110 : entry false policyL500k17h17 17 17 75884 63125 5 118650713850 153534 187500 = true := by
  decide +kernel

private theorem chainL500k17h17_111 : ChainAt false policyL500k17h17 17 17 63125 153534 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 63125) < 153534)

private theorem chainL500k17h17_103 : ChainAt false policyL500k17h17 17 17 82747 125000 187500 :=
  ChainAt.split (mid:=153534) (ChainAt.cons partL500k17h17_104 (ChainAt.cons partL500k17h17_105 (ChainAt.cons partL500k17h17_106 (ChainAt.cons partL500k17h17_107 (chainL500k17h17_108))))) (ChainAt.cons partL500k17h17_109 (ChainAt.cons partL500k17h17_110 (chainL500k17h17_111)))

private theorem partL500k17h17_112 : entry false policyL500k17h17 17 17 111551 99975 5 1032261 187500 250000 = true := by
  decide +kernel

private theorem partL500k17h17_113 : entry false policyL500k17h17 17 17 99975 87482 5 870129 187500 250000 = true := by
  decide +kernel

private theorem partL500k17h17_114 : entry false policyL500k17h17 17 17 87482 71778 5 580843 187500 250000 = true := by
  decide +kernel

private theorem chainL500k17h17_115 : ChainAt false policyL500k17h17 17 17 71778 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 71778) < 187500)

private theorem chainL500k17h17_94 : ChainAt false policyL500k17h17 17 17 111551 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL500k17h17_95 (ChainAt.cons partL500k17h17_96 (ChainAt.cons partL500k17h17_97 (ChainAt.cons partL500k17h17_98 (ChainAt.cons partL500k17h17_99 (ChainAt.cons partL500k17h17_100 (ChainAt.cons partL500k17h17_101 (ChainAt.cons partL500k17h17_102 (chainL500k17h17_103))))))))) (ChainAt.cons partL500k17h17_112 (ChainAt.cons partL500k17h17_113 (ChainAt.cons partL500k17h17_114 (chainL500k17h17_115))))

private theorem chainL500k17h17_80 : ChainAt false policyL500k17h17 17 17 182992 125000 250000 :=
  ChainAt.cons partL500k17h17_80 (ChainAt.cons partL500k17h17_81 (ChainAt.cons partL500k17h17_82 (ChainAt.cons partL500k17h17_83 (ChainAt.cons partL500k17h17_84 (ChainAt.cons partL500k17h17_85 (ChainAt.cons partL500k17h17_86 (ChainAt.cons partL500k17h17_87 (ChainAt.cons partL500k17h17_88 (ChainAt.cons partL500k17h17_89 (ChainAt.cons partL500k17h17_90 (ChainAt.cons partL500k17h17_91 (ChainAt.cons partL500k17h17_92 (ChainAt.cons partL500k17h17_93 (chainL500k17h17_94))))))))))))))

private theorem chainL500k17h17_11 : ChainAt false policyL500k17h17 17 17 199554 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL500k17h17_12 (chainL500k17h17_13)) (ChainAt.cons partL500k17h17_79 (chainL500k17h17_80))

private theorem partL500k17h17_116 : entry false policyL500k17h17 17 17 227225 202666 4 1878173 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_117 : entry false policyL500k17h17 17 17 202666 189146 4 1726745 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_118 : entry false policyL500k17h17 17 17 189146 182526 4 1634753 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_119 : entry false policyL500k17h17 17 17 182526 173217 4 1586859 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_120 : entry false policyL500k17h17 17 17 173217 158569 4 1515681 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_121 : entry false policyL500k17h17 17 17 158569 143009 4 1392191 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_122 : entry false policyL500k17h17 17 17 143009 126981 5 1238585 250000 500000 = true := by
  decide +kernel

private theorem partL500k17h17_123 : entry false policyL500k17h17 17 17 126981 107794 5 1035753 250000 500000 = true := by
  decide +kernel

private theorem chainL500k17h17_124 : ChainAt false policyL500k17h17 17 17 107794 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107794) < 250000)

private theorem chainL500k17h17_122 : ChainAt false policyL500k17h17 17 17 143009 250000 500000 :=
  ChainAt.cons partL500k17h17_122 (ChainAt.cons partL500k17h17_123 (chainL500k17h17_124))

private theorem chainL500k17h17_6 : ChainAt false policyL500k17h17 17 17 227225 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k17h17_7 (ChainAt.cons partL500k17h17_8 (ChainAt.cons partL500k17h17_9 (ChainAt.cons partL500k17h17_10 (chainL500k17h17_11))))) (ChainAt.cons partL500k17h17_116 (ChainAt.cons partL500k17h17_117 (ChainAt.cons partL500k17h17_118 (ChainAt.cons partL500k17h17_119 (ChainAt.cons partL500k17h17_120 (ChainAt.cons partL500k17h17_121 (chainL500k17h17_122)))))))

private theorem partL500k17h17_125 : entry false policyL500k17h17 17 17 254000 217499 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k17h17_126 : entry false policyL500k17h17 17 17 217499 176656 4 1697811 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k17h17_127 : ChainAt false policyL500k17h17 17 17 176656 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 176656) < 500000)

private theorem chainL500k17h17_0 : ChainAt false policyL500k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k17h17_1 (ChainAt.cons partL500k17h17_2 (ChainAt.cons partL500k17h17_3 (ChainAt.cons partL500k17h17_4 (ChainAt.cons partL500k17h17_5 (chainL500k17h17_6)))))) (ChainAt.cons partL500k17h17_125 (ChainAt.cons partL500k17h17_126 (chainL500k17h17_127)))

private theorem coverL500k17h17 : Covers false policyL500k17h17 17 17 :=
  chainL500k17h17_0

theorem rangeL500k17h17 : Section 500 518 17 17 :=
  section_of (N:=500) (M:=518) (k:=17) (H:=17) (p:=11896) (u:=104105) (P:=38965) coverL500k17h17 tollL500k17h17 gainL500k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
