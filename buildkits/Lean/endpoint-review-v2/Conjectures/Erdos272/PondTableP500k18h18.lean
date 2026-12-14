module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 537, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k18h18 : Mid.Policy := ⟨500, 537, 37, 18, 12519, 99998, false⟩

private theorem gainP500k18h18 : WorstPoint.Gram.checkGain false 18 35268 500 38 = true := by
  decide +kernel

private theorem tollP500k18h18 : WorstPoint.crestToll policyP500k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k18h18_1 : entry false policyP500k18h18 18 18 254000 244750 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP500k18h18_2 : entry false policyP500k18h18 18 18 244750 243242 4 1983891 0 500000 = true := by
  decide +kernel

private theorem partP500k18h18_4 : entry false policyP500k18h18 18 18 243242 229824 4 1977785 0 250000 = true := by
  decide +kernel

private theorem partP500k18h18_5 : entry false policyP500k18h18 18 18 229824 220797 4 1922601 0 250000 = true := by
  decide +kernel

private theorem partP500k18h18_6 : entry false policyP500k18h18 18 18 220797 216811 4 1884563 0 250000 = true := by
  decide +kernel

private theorem partP500k18h18_7 : entry false policyP500k18h18 18 18 216811 214692 4 1867521 0 250000 = true := by
  decide +kernel

private theorem partP500k18h18_9 : entry false policyP500k18h18 18 18 214692 204872 4 1858397 0 125000 = true := by
  decide +kernel

private theorem partP500k18h18_10 : entry false policyP500k18h18 18 18 204872 199434 4 1815513 0 125000 = true := by
  decide +kernel

private theorem partP500k18h18_11 : entry false policyP500k18h18 18 18 199434 194445 4 1791323 0 125000 = true := by
  decide +kernel

private theorem partP500k18h18_12 : entry false policyP500k18h18 18 18 194445 191334 4 1768839 0 125000 = true := by
  decide +kernel

private theorem partP500k18h18_13 : entry false policyP500k18h18 18 18 191334 189248 5 1754671 0 125000 = true := by
  decide +kernel

private theorem partP500k18h18_15 : entry false policyP500k18h18 18 18 189248 179136 5 1745107 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_16 : entry false policyP500k18h18 18 18 179136 171108 5 1697981 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_17 : entry false policyP500k18h18 18 18 171108 164472 5 1659611 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_18 : entry false policyP500k18h18 18 18 164472 159236 5 1627207 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_19 : entry false policyP500k18h18 18 18 159236 155655 5 1601177 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_20 : entry false policyP500k18h18 18 18 155655 151798 5 1583127 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_21 : entry false policyP500k18h18 18 18 151798 149470 5 1563453 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_22 : entry false policyP500k18h18 18 18 149470 147126 5 1551457 0 62500 = true := by
  decide +kernel

private theorem partP500k18h18_24 : entry false policyP500k18h18 18 18 147126 140209 5 1539283 0 31250 = true := by
  decide +kernel

private theorem partP500k18h18_25 : entry false policyP500k18h18 18 18 140209 135032 5 1502781 0 31250 = true := by
  decide +kernel

private theorem partP500k18h18_26 : entry false policyP500k18h18 18 18 135032 130993 5 1474871 0 31250 = true := by
  decide +kernel

private theorem partP500k18h18_27 : entry false policyP500k18h18 18 18 130993 128249 5 1452721 0 31250 = true := by
  decide +kernel

private theorem partP500k18h18_28 : entry false policyP500k18h18 18 18 128249 126017 5 1437477 0 31250 = true := by
  decide +kernel

private theorem partP500k18h18_30 : entry false policyP500k18h18 18 18 126017 122062 5 1424957 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_31 : entry false policyP500k18h18 18 18 122062 118008 5 491285893780 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_32 : entry false policyP500k18h18 18 18 118008 111687 5 506247885338 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_33 : entry false policyP500k18h18 18 18 111687 102166 5 529781871566 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_34 : entry false policyP500k18h18 18 18 102166 88747 5 565727849264 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_35 : entry false policyP500k18h18 18 18 88747 69785 5 617461814078 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_36 : entry false policyP500k18h18 18 18 69785 44741 5 692875754550 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_37 : entry false policyP500k18h18 18 18 44741 11924 5 797135648218 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_38 : entry false policyP500k18h18 18 18 11924 0 2 441790 0 15625 = true := by
  decide +kernel

private theorem partP500k18h18_39 : entry false policyP500k18h18 18 18 126017 121164 5 1411843 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_40 : entry false policyP500k18h18 18 18 121164 116755 5 437123820444 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_41 : entry false policyP500k18h18 18 18 116755 110097 5 453303810180 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_42 : entry false policyP500k18h18 18 18 110097 100582 5 477971793880 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_43 : entry false policyP500k18h18 18 18 100582 87380 5 513721768696 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_44 : entry false policyP500k18h18 18 18 87380 69399 5 564353729344 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_45 : entry false policyP500k18h18 18 18 69399 45904 5 635385664792 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_46 : entry false policyP500k18h18 18 18 45904 15606 5 732211549768 15625 31250 = true := by
  decide +kernel

private theorem partP500k18h18_47 : entry false policyP500k18h18 18 18 15606 0 2 390754 15625 31250 = true := by
  decide +kernel

private theorem chainP500k18h18_29 : ChainAt false policyP500k18h18 18 18 126017 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP500k18h18_30 (ChainAt.cons partP500k18h18_31 (ChainAt.cons partP500k18h18_32 (ChainAt.cons partP500k18h18_33 (ChainAt.cons partP500k18h18_34 (ChainAt.cons partP500k18h18_35 (ChainAt.cons partP500k18h18_36 (ChainAt.cons partP500k18h18_37 (ChainAt.endAt partP500k18h18_38))))))))) (ChainAt.cons partP500k18h18_39 (ChainAt.cons partP500k18h18_40 (ChainAt.cons partP500k18h18_41 (ChainAt.cons partP500k18h18_42 (ChainAt.cons partP500k18h18_43 (ChainAt.cons partP500k18h18_44 (ChainAt.cons partP500k18h18_45 (ChainAt.cons partP500k18h18_46 (ChainAt.endAt partP500k18h18_47)))))))))

private theorem chainP500k18h18_27 : ChainAt false policyP500k18h18 18 18 130993 0 31250 :=
  ChainAt.cons partP500k18h18_27 (ChainAt.cons partP500k18h18_28 (chainP500k18h18_29))

private theorem partP500k18h18_48 : entry false policyP500k18h18 18 18 147126 137699 5 1519371 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_49 : entry false policyP500k18h18 18 18 137699 131047 5 1466463 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_50 : entry false policyP500k18h18 18 18 131047 125508 5 1427891 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_51 : entry false policyP500k18h18 18 18 125508 120402 5 1394919 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_52 : entry false policyP500k18h18 18 18 120402 117016 5 1363781 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_53 : entry false policyP500k18h18 18 18 117016 113060 5 395125737836 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_54 : entry false policyP500k18h18 18 18 113060 107294 5 409635727282 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_55 : entry false policyP500k18h18 18 18 107294 99576 5 430961711148 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_56 : entry false policyP500k18h18 18 18 99576 88838 5 459841687996 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_57 : entry false policyP500k18h18 18 18 88838 74602 5 500689652308 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_58 : entry false policyP500k18h18 18 18 74602 56692 5 556109597024 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_59 : entry false policyP500k18h18 18 18 56692 34380 5 628065508570 31250 62500 = true := by
  decide +kernel

private theorem partP500k18h18_60 : entry false policyP500k18h18 18 18 34380 4447 5 618850 31250 62500 = true := by
  decide +kernel

private theorem chainP500k18h18_61 : ChainAt false policyP500k18h18 18 18 4447 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 4447) < 31250)

private theorem chainP500k18h18_51 : ChainAt false policyP500k18h18 18 18 125508 31250 62500 :=
  ChainAt.cons partP500k18h18_51 (ChainAt.cons partP500k18h18_52 (ChainAt.cons partP500k18h18_53 (ChainAt.cons partP500k18h18_54 (ChainAt.cons partP500k18h18_55 (ChainAt.cons partP500k18h18_56 (ChainAt.cons partP500k18h18_57 (ChainAt.cons partP500k18h18_58 (ChainAt.cons partP500k18h18_59 (ChainAt.cons partP500k18h18_60 (chainP500k18h18_61))))))))))

private theorem chainP500k18h18_23 : ChainAt false policyP500k18h18 18 18 147126 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP500k18h18_24 (ChainAt.cons partP500k18h18_25 (ChainAt.cons partP500k18h18_26 (chainP500k18h18_27)))) (ChainAt.cons partP500k18h18_48 (ChainAt.cons partP500k18h18_49 (ChainAt.cons partP500k18h18_50 (chainP500k18h18_51))))

private theorem partP500k18h18_62 : entry false policyP500k18h18 18 18 189248 175801 5 1724867 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_63 : entry false policyP500k18h18 18 18 175801 165796 5 1655925 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_64 : entry false policyP500k18h18 18 18 165796 158073 5 1602537 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_65 : entry false policyP500k18h18 18 18 158073 151105 5 1559965 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_66 : entry false policyP500k18h18 18 18 151105 146549 5 1520435 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_67 : entry false policyP500k18h18 18 18 146549 142428 5 1493971 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_68 : entry false policyP500k18h18 18 18 142428 138892 5 1469581 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_69 : entry false policyP500k18h18 18 18 138892 134632 5 1448295 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_70 : entry false policyP500k18h18 18 18 134632 129356 5 1422185 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_71 : entry false policyP500k18h18 18 18 129356 124900 5 1389097 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_72 : entry false policyP500k18h18 18 18 124900 122315 5 1360459 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_73 : entry false policyP500k18h18 18 18 122315 119852 5 1343537 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_74 : entry false policyP500k18h18 18 18 119852 118056 5 1327189 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_75 : entry false policyP500k18h18 18 18 118056 116438 5 1315127 62500 125000 = true := by
  decide +kernel

private theorem partP500k18h18_77 : entry false policyP500k18h18 18 18 116438 111570 5 1304155 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_78 : entry false policyP500k18h18 18 18 111570 105908 5 301477571980 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_79 : entry false policyP500k18h18 18 18 105908 98102 5 322179552248 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_80 : entry false policyP500k18h18 18 18 98102 88042 5 351045522802 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_81 : entry false policyP500k18h18 18 18 88042 75101 5 388827480230 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_82 : entry false policyP500k18h18 18 18 75101 58998 5 438449415350 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_83 : entry false policyP500k18h18 18 18 58998 39251 5 501913309846 62500 93750 = true := by
  decide +kernel

private theorem partP500k18h18_84 : entry false policyP500k18h18 18 18 39251 9795 5 509002 62500 93750 = true := by
  decide +kernel

private theorem chainP500k18h18_85 : ChainAt false policyP500k18h18 18 18 9795 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 9795) < 62500)

private theorem partP500k18h18_86 : entry false policyP500k18h18 18 18 116438 110338 5 1264027 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_87 : entry false policyP500k18h18 18 18 110338 105418 5 193645411116 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_88 : entry false policyP500k18h18 18 18 105418 98831 5 211421389742 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_89 : entry false policyP500k18h18 18 18 98831 90177 5 235447358782 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_90 : entry false policyP500k18h18 18 18 90177 79176 5 267421313144 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_91 : entry false policyP500k18h18 18 18 79176 65507 5 308767244216 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_92 : entry false policyP500k18h18 18 18 65507 48857 5 361299131092 93750 125000 = true := by
  decide +kernel

private theorem partP500k18h18_93 : entry false policyP500k18h18 18 18 48857 20462 5 427160878250 93750 125000 = true := by
  decide +kernel

private theorem chainP500k18h18_94 : ChainAt false policyP500k18h18 18 18 20462 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 20462) < 93750)

private theorem chainP500k18h18_76 : ChainAt false policyP500k18h18 18 18 116438 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP500k18h18_77 (ChainAt.cons partP500k18h18_78 (ChainAt.cons partP500k18h18_79 (ChainAt.cons partP500k18h18_80 (ChainAt.cons partP500k18h18_81 (ChainAt.cons partP500k18h18_82 (ChainAt.cons partP500k18h18_83 (ChainAt.cons partP500k18h18_84 (chainP500k18h18_85))))))))) (ChainAt.cons partP500k18h18_86 (ChainAt.cons partP500k18h18_87 (ChainAt.cons partP500k18h18_88 (ChainAt.cons partP500k18h18_89 (ChainAt.cons partP500k18h18_90 (ChainAt.cons partP500k18h18_91 (ChainAt.cons partP500k18h18_92 (ChainAt.cons partP500k18h18_93 (chainP500k18h18_94)))))))))

private theorem chainP500k18h18_74 : ChainAt false policyP500k18h18 18 18 119852 62500 125000 :=
  ChainAt.cons partP500k18h18_74 (ChainAt.cons partP500k18h18_75 (chainP500k18h18_76))

private theorem chainP500k18h18_14 : ChainAt false policyP500k18h18 18 18 189248 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP500k18h18_15 (ChainAt.cons partP500k18h18_16 (ChainAt.cons partP500k18h18_17 (ChainAt.cons partP500k18h18_18 (ChainAt.cons partP500k18h18_19 (ChainAt.cons partP500k18h18_20 (ChainAt.cons partP500k18h18_21 (ChainAt.cons partP500k18h18_22 (chainP500k18h18_23))))))))) (ChainAt.cons partP500k18h18_62 (ChainAt.cons partP500k18h18_63 (ChainAt.cons partP500k18h18_64 (ChainAt.cons partP500k18h18_65 (ChainAt.cons partP500k18h18_66 (ChainAt.cons partP500k18h18_67 (ChainAt.cons partP500k18h18_68 (ChainAt.cons partP500k18h18_69 (ChainAt.cons partP500k18h18_70 (ChainAt.cons partP500k18h18_71 (ChainAt.cons partP500k18h18_72 (ChainAt.cons partP500k18h18_73 (chainP500k18h18_74)))))))))))))

private theorem chainP500k18h18_13 : ChainAt false policyP500k18h18 18 18 191334 0 125000 :=
  ChainAt.cons partP500k18h18_13 (chainP500k18h18_14)

private theorem partP500k18h18_95 : entry false policyP500k18h18 18 18 214692 201018 5 1835373 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_96 : entry false policyP500k18h18 18 18 201018 191006 4 1764567 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_97 : entry false policyP500k18h18 18 18 191006 183335 5 1710541 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_98 : entry false policyP500k18h18 18 18 183335 176937 5 1667751 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_99 : entry false policyP500k18h18 18 18 176937 172072 5 1631045 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_100 : entry false policyP500k18h18 18 18 172072 168777 5 1602463 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_101 : entry false policyP500k18h18 18 18 168777 165804 5 1582757 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_102 : entry false policyP500k18h18 18 18 165804 164096 5 1564721 125000 250000 = true := by
  decide +kernel

private theorem partP500k18h18_104 : entry false policyP500k18h18 18 18 164096 155068 5 1554247 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_105 : entry false policyP500k18h18 18 18 155068 148317 5 1497415 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_106 : entry false policyP500k18h18 18 18 148317 139108 5 1453155 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_107 : entry false policyP500k18h18 18 18 139108 130860 5 1390003 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_108 : entry false policyP500k18h18 18 18 130860 125018 5 1330297 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_109 : entry false policyP500k18h18 18 18 125018 120267 5 1285919 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_110 : entry false policyP500k18h18 18 18 120267 116676 5 1248365 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_111 : entry false policyP500k18h18 18 18 116676 113699 5 1219013 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_112 : entry false policyP500k18h18 18 18 113699 111042 5 1193983 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_113 : entry false policyP500k18h18 18 18 111042 109202 5 1171065 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_114 : entry false policyP500k18h18 18 18 109202 107670 5 1154853 125000 187500 = true := by
  decide +kernel

private theorem partP500k18h18_116 : entry false policyP500k18h18 18 18 107670 103462 5 1141129 125000 156250 = true := by
  decide +kernel

private theorem partP500k18h18_117 : entry false policyP500k18h18 18 18 103462 98125 5 107235209520 125000 156250 = true := by
  decide +kernel

private theorem partP500k18h18_118 : entry false policyP500k18h18 18 18 98125 91406 5 126499176798 125000 156250 = true := by
  decide +kernel

private theorem partP500k18h18_119 : entry false policyP500k18h18 18 18 91406 82760 5 150991130558 125000 156250 = true := by
  decide +kernel

private theorem partP500k18h18_120 : entry false policyP500k18h18 18 18 82760 71943 5 182919059738 125000 156250 = true := by
  decide +kernel

private theorem partP500k18h18_121 : entry false policyP500k18h18 18 18 71943 58031 5 717156 125000 156250 = true := by
  decide +kernel

private theorem chainP500k18h18_122 : ChainAt false policyP500k18h18 18 18 58031 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 58031) < 125000)

private theorem partP500k18h18_123 : entry false policyP500k18h18 18 18 107670 102171 5 1072735 156250 187500 = true := by
  decide +kernel

private theorem partP500k18h18_124 : entry false policyP500k18h18 18 18 102171 97450 5 1843013888 156250 187500 = true := by
  decide +kernel

private theorem partP500k18h18_125 : entry false policyP500k18h18 18 18 97450 91325 5 18706974060 156250 187500 = true := by
  decide +kernel

private theorem partP500k18h18_126 : entry false policyP500k18h18 18 18 91325 83320 5 40774914024 156250 187500 = true := by
  decide +kernel

private theorem partP500k18h18_127 : entry false policyP500k18h18 18 18 83320 71962 5 69954812632 156250 187500 = true := by
  decide +kernel

private theorem chainP500k18h18_128 : ChainAt false policyP500k18h18 18 18 71962 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 71962) < 156250)

private theorem chainP500k18h18_115 : ChainAt false policyP500k18h18 18 18 107670 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP500k18h18_116 (ChainAt.cons partP500k18h18_117 (ChainAt.cons partP500k18h18_118 (ChainAt.cons partP500k18h18_119 (ChainAt.cons partP500k18h18_120 (ChainAt.cons partP500k18h18_121 (chainP500k18h18_122))))))) (ChainAt.cons partP500k18h18_123 (ChainAt.cons partP500k18h18_124 (ChainAt.cons partP500k18h18_125 (ChainAt.cons partP500k18h18_126 (ChainAt.cons partP500k18h18_127 (chainP500k18h18_128))))))

private theorem chainP500k18h18_113 : ChainAt false policyP500k18h18 18 18 111042 125000 187500 :=
  ChainAt.cons partP500k18h18_113 (ChainAt.cons partP500k18h18_114 (chainP500k18h18_115))

private theorem partP500k18h18_129 : entry false policyP500k18h18 18 18 164096 149952 5 1505241 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_130 : entry false policyP500k18h18 18 18 149952 137374 5 1399735 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_131 : entry false policyP500k18h18 18 18 137374 127343 5 1295757 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_132 : entry false policyP500k18h18 18 18 127343 118921 5 1203479 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_133 : entry false policyP500k18h18 18 18 118921 111441 5 1117133 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_134 : entry false policyP500k18h18 18 18 111441 105349 5 1030909 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_135 : entry false policyP500k18h18 18 18 105349 99952 5 951149 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_136 : entry false policyP500k18h18 18 18 99952 94237 5 869753 187500 250000 = true := by
  decide +kernel

private theorem partP500k18h18_137 : entry false policyP500k18h18 18 18 94237 84445 5 765250 187500 250000 = true := by
  decide +kernel

private theorem chainP500k18h18_138 : ChainAt false policyP500k18h18 18 18 84445 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 84445) < 187500)

private theorem chainP500k18h18_103 : ChainAt false policyP500k18h18 18 18 164096 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP500k18h18_104 (ChainAt.cons partP500k18h18_105 (ChainAt.cons partP500k18h18_106 (ChainAt.cons partP500k18h18_107 (ChainAt.cons partP500k18h18_108 (ChainAt.cons partP500k18h18_109 (ChainAt.cons partP500k18h18_110 (ChainAt.cons partP500k18h18_111 (ChainAt.cons partP500k18h18_112 (chainP500k18h18_113)))))))))) (ChainAt.cons partP500k18h18_129 (ChainAt.cons partP500k18h18_130 (ChainAt.cons partP500k18h18_131 (ChainAt.cons partP500k18h18_132 (ChainAt.cons partP500k18h18_133 (ChainAt.cons partP500k18h18_134 (ChainAt.cons partP500k18h18_135 (ChainAt.cons partP500k18h18_136 (ChainAt.cons partP500k18h18_137 (chainP500k18h18_138))))))))))

private theorem chainP500k18h18_99 : ChainAt false policyP500k18h18 18 18 176937 125000 250000 :=
  ChainAt.cons partP500k18h18_99 (ChainAt.cons partP500k18h18_100 (ChainAt.cons partP500k18h18_101 (ChainAt.cons partP500k18h18_102 (chainP500k18h18_103))))

private theorem chainP500k18h18_8 : ChainAt false policyP500k18h18 18 18 214692 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP500k18h18_9 (ChainAt.cons partP500k18h18_10 (ChainAt.cons partP500k18h18_11 (ChainAt.cons partP500k18h18_12 (chainP500k18h18_13))))) (ChainAt.cons partP500k18h18_95 (ChainAt.cons partP500k18h18_96 (ChainAt.cons partP500k18h18_97 (ChainAt.cons partP500k18h18_98 (chainP500k18h18_99)))))

private theorem partP500k18h18_139 : entry false policyP500k18h18 18 18 243242 218637 5 1968515 250000 500000 = true := by
  decide +kernel

private theorem partP500k18h18_140 : entry false policyP500k18h18 18 18 218637 206342 5 1827195 250000 500000 = true := by
  decide +kernel

private theorem partP500k18h18_141 : entry false policyP500k18h18 18 18 206342 195789 5 1750583 250000 500000 = true := by
  decide +kernel

private theorem partP500k18h18_142 : entry false policyP500k18h18 18 18 195789 191485 5 1680853 250000 500000 = true := by
  decide +kernel

private theorem partP500k18h18_143 : entry false policyP500k18h18 18 18 191485 189315 5 1651195 250000 500000 = true := by
  decide +kernel

private theorem partP500k18h18_145 : entry false policyP500k18h18 18 18 189315 178144 5 1635949 250000 375000 = true := by
  decide +kernel

private theorem partP500k18h18_146 : entry false policyP500k18h18 18 18 178144 165264 5 1553955 250000 375000 = true := by
  decide +kernel

private theorem partP500k18h18_147 : entry false policyP500k18h18 18 18 165264 152021 5 1450637 250000 375000 = true := by
  decide +kernel

private theorem partP500k18h18_148 : entry false policyP500k18h18 18 18 152021 141183 5 1331039 250000 375000 = true := by
  decide +kernel

private theorem partP500k18h18_149 : entry false policyP500k18h18 18 18 141183 129096 5 1218393 250000 375000 = true := by
  decide +kernel

private theorem partP500k18h18_150 : entry false policyP500k18h18 18 18 129096 114883 5 1066727 250000 375000 = true := by
  decide +kernel

private theorem partP500k18h18_151 : entry false policyP500k18h18 18 18 114883 97294 5 801865 250000 375000 = true := by
  decide +kernel

private theorem chainP500k18h18_152 : ChainAt false policyP500k18h18 18 18 97294 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 97294) < 250000)

private theorem chainP500k18h18_148 : ChainAt false policyP500k18h18 18 18 152021 250000 375000 :=
  ChainAt.cons partP500k18h18_148 (ChainAt.cons partP500k18h18_149 (ChainAt.cons partP500k18h18_150 (ChainAt.cons partP500k18h18_151 (chainP500k18h18_152))))

private theorem partP500k18h18_153 : entry false policyP500k18h18 18 18 189315 165766 5 1524119 375000 500000 = true := by
  decide +kernel

private theorem partP500k18h18_154 : entry false policyP500k18h18 18 18 165766 137831 5 1218419 375000 500000 = true := by
  decide +kernel

private theorem chainP500k18h18_155 : ChainAt false policyP500k18h18 18 18 137831 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 137831) < 375000)

private theorem chainP500k18h18_144 : ChainAt false policyP500k18h18 18 18 189315 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP500k18h18_145 (ChainAt.cons partP500k18h18_146 (ChainAt.cons partP500k18h18_147 (chainP500k18h18_148)))) (ChainAt.cons partP500k18h18_153 (ChainAt.cons partP500k18h18_154 (chainP500k18h18_155)))

private theorem chainP500k18h18_3 : ChainAt false policyP500k18h18 18 18 243242 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP500k18h18_4 (ChainAt.cons partP500k18h18_5 (ChainAt.cons partP500k18h18_6 (ChainAt.cons partP500k18h18_7 (chainP500k18h18_8))))) (ChainAt.cons partP500k18h18_139 (ChainAt.cons partP500k18h18_140 (ChainAt.cons partP500k18h18_141 (ChainAt.cons partP500k18h18_142 (ChainAt.cons partP500k18h18_143 (chainP500k18h18_144))))))

private theorem partP500k18h18_156 : entry false policyP500k18h18 18 18 254000 225031 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP500k18h18_157 : entry false policyP500k18h18 18 18 225031 191615 4 1779919 500000 1000000 = true := by
  decide +kernel

private theorem partP500k18h18_158 : entry false policyP500k18h18 18 18 191615 148182 5 1261595 500000 1000000 = true := by
  decide +kernel

private theorem chainP500k18h18_159 : ChainAt false policyP500k18h18 18 18 148182 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 148182) < 500000)

private theorem chainP500k18h18_0 : ChainAt false policyP500k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP500k18h18_1 (ChainAt.cons partP500k18h18_2 (chainP500k18h18_3))) (ChainAt.cons partP500k18h18_156 (ChainAt.cons partP500k18h18_157 (ChainAt.cons partP500k18h18_158 (chainP500k18h18_159))))

private theorem coverP500k18h18 : Covers false policyP500k18h18 18 18 :=
  chainP500k18h18_0

theorem rangeP500k18h18 : Section false 500 537 18 18 :=
  section_of (N:=500) (M:=537) (k:=18) (H:=18) (p:=12519) (u:=99998) (P:=35268) coverP500k18h18 tollP500k18h18 gainP500k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
