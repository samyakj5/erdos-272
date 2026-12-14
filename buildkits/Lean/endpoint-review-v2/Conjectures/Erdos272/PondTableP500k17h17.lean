module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 518, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k17h17 : Mid.Policy := ⟨500, 518, 37, 17, 11896, 99696, false⟩

private theorem gainP500k17h17 : WorstPoint.Gram.checkGain false 17 33579 500 19 = true := by
  decide +kernel

private theorem tollP500k17h17 : WorstPoint.crestToll policyP500k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k17h17_1 : entry false policyP500k17h17 17 17 254000 235082 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP500k17h17_2 : entry false policyP500k17h17 17 17 235082 229335 4 1944413 0 500000 = true := by
  decide +kernel

private theorem partP500k17h17_3 : entry false policyP500k17h17 17 17 229335 224107 4 1920559 0 500000 = true := by
  decide +kernel

private theorem partP500k17h17_4 : entry false policyP500k17h17 17 17 224107 221119 4 1898599 0 500000 = true := by
  decide +kernel

private theorem partP500k17h17_6 : entry false policyP500k17h17 17 17 221119 206410 4 1885933 0 250000 = true := by
  decide +kernel

private theorem partP500k17h17_7 : entry false policyP500k17h17 17 17 206410 199476 4 1822297 0 250000 = true := by
  decide +kernel

private theorem partP500k17h17_8 : entry false policyP500k17h17 17 17 199476 194680 4 1791511 0 250000 = true := by
  decide +kernel

private theorem partP500k17h17_9 : entry false policyP500k17h17 17 17 194680 192282 4 1769905 0 250000 = true := by
  decide +kernel

private theorem partP500k17h17_10 : entry false policyP500k17h17 17 17 192282 190797 4 1759001 0 250000 = true := by
  decide +kernel

private theorem partP500k17h17_12 : entry false policyP500k17h17 17 17 190797 179211 4 1752215 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_13 : entry false policyP500k17h17 17 17 179211 169766 4 1698335 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_14 : entry false policyP500k17h17 17 17 169766 163061 4 1653109 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_15 : entry false policyP500k17h17 17 17 163061 158076 4 1620235 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_16 : entry false policyP500k17h17 17 17 158076 154167 4 1595353 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_17 : entry false policyP500k17h17 17 17 154167 151111 4 1575567 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_18 : entry false policyP500k17h17 17 17 151111 148914 4 1559921 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_19 : entry false policyP500k17h17 17 17 148914 146757 4 1548577 0 125000 = true := by
  decide +kernel

private theorem partP500k17h17_21 : entry false policyP500k17h17 17 17 146757 137059 4 1537357 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_22 : entry false policyP500k17h17 17 17 137059 129910 4 1485861 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_23 : entry false policyP500k17h17 17 17 129910 125116 4 1446723 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_24 : entry false policyP500k17h17 17 17 125116 122100 5 1419871 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_25 : entry false policyP500k17h17 17 17 122100 117574 5 1402715 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_26 : entry false policyP500k17h17 17 17 117574 112453 5 1376565 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_27 : entry false policyP500k17h17 17 17 112453 107480 5 1346363 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_28 : entry false policyP500k17h17 17 17 107480 103154 5 1316367 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_29 : entry false policyP500k17h17 17 17 103154 99854 5 1289705 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_30 : entry false policyP500k17h17 17 17 99854 96996 5 1268989 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_31 : entry false policyP500k17h17 17 17 96996 94807 5 1250769 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_32 : entry false policyP500k17h17 17 17 94807 92911 5 1236631 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_33 : entry false policyP500k17h17 17 17 92911 91455 5 1224255 0 62500 = true := by
  decide +kernel

private theorem partP500k17h17_35 : entry false policyP500k17h17 17 17 91455 87292 5 619051833712 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_36 : entry false policyP500k17h17 17 17 87292 81376 5 635381822190 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_37 : entry false policyP500k17h17 17 17 81376 72930 5 658815804874 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_38 : entry false policyP500k17h17 17 17 72930 61348 5 692755777978 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_39 : entry false policyP500k17h17 17 17 61348 45642 5 740267736008 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_40 : entry false policyP500k17h17 17 17 45642 24685 5 806633666192 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_41 : entry false policyP500k17h17 17 17 24685 0 3 633460 0 31250 = true := by
  decide +kernel

private theorem partP500k17h17_42 : entry false policyP500k17h17 17 17 91455 86405 5 1170763 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_43 : entry false policyP500k17h17 17 17 86405 81368 5 522109655624 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_44 : entry false policyP500k17h17 17 17 81368 74552 5 541753636772 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_45 : entry false policyP500k17h17 17 17 74552 65559 5 568639609144 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_46 : entry false policyP500k17h17 17 17 65559 53653 5 604671568190 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_47 : entry false policyP500k17h17 17 17 53653 38173 5 653409503440 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_48 : entry false policyP500k17h17 17 17 38173 16273 5 671384 31250 62500 = true := by
  decide +kernel

private theorem partP500k17h17_49 : entry false policyP500k17h17 17 17 16273 0 2 186976 31250 62500 = true := by
  decide +kernel

private theorem chainP500k17h17_48 : ChainAt false policyP500k17h17 17 17 38173 31250 62500 :=
  ChainAt.cons partP500k17h17_48 (ChainAt.endAt partP500k17h17_49)

private theorem chainP500k17h17_34 : ChainAt false policyP500k17h17 17 17 91455 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP500k17h17_35 (ChainAt.cons partP500k17h17_36 (ChainAt.cons partP500k17h17_37 (ChainAt.cons partP500k17h17_38 (ChainAt.cons partP500k17h17_39 (ChainAt.cons partP500k17h17_40 (ChainAt.endAt partP500k17h17_41))))))) (ChainAt.cons partP500k17h17_42 (ChainAt.cons partP500k17h17_43 (ChainAt.cons partP500k17h17_44 (ChainAt.cons partP500k17h17_45 (ChainAt.cons partP500k17h17_46 (ChainAt.cons partP500k17h17_47 (chainP500k17h17_48)))))))

private theorem chainP500k17h17_27 : ChainAt false policyP500k17h17 17 17 112453 0 62500 :=
  ChainAt.cons partP500k17h17_27 (ChainAt.cons partP500k17h17_28 (ChainAt.cons partP500k17h17_29 (ChainAt.cons partP500k17h17_30 (ChainAt.cons partP500k17h17_31 (ChainAt.cons partP500k17h17_32 (ChainAt.cons partP500k17h17_33 (chainP500k17h17_34)))))))

private theorem partP500k17h17_50 : entry false policyP500k17h17 17 17 146757 133842 4 1495189 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_51 : entry false policyP500k17h17 17 17 133842 122099 4 1417285 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_52 : entry false policyP500k17h17 17 17 122099 113042 5 1342111 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_53 : entry false policyP500k17h17 17 17 113042 105911 5 1280783 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_54 : entry false policyP500k17h17 17 17 105911 99082 5 1230093 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_55 : entry false policyP500k17h17 17 17 99082 94133 5 1179257 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_56 : entry false policyP500k17h17 17 17 94133 90232 5 1140819 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_57 : entry false policyP500k17h17 17 17 90232 87426 5 1109459 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_58 : entry false policyP500k17h17 17 17 87426 85690 5 1086267 62500 125000 = true := by
  decide +kernel

private theorem partP500k17h17_60 : entry false policyP500k17h17 17 17 85690 80555 5 1071631 62500 93750 = true := by
  decide +kernel

private theorem partP500k17h17_61 : entry false policyP500k17h17 17 17 80555 75533 5 429391456334 62500 93750 = true := by
  decide +kernel

private theorem partP500k17h17_62 : entry false policyP500k17h17 17 17 75533 68941 5 448887429858 62500 93750 = true := by
  decide +kernel

private theorem partP500k17h17_63 : entry false policyP500k17h17 17 17 68941 60303 5 474761391324 62500 93750 = true := by
  decide +kernel

private theorem partP500k17h17_64 : entry false policyP500k17h17 17 17 60303 49105 5 509175332336 62500 93750 = true := by
  decide +kernel

private theorem partP500k17h17_65 : entry false policyP500k17h17 17 17 49105 33592 5 678914 62500 93750 = true := by
  decide +kernel

private theorem partP500k17h17_66 : entry false policyP500k17h17 17 17 33592 4825 5 619570979998 62500 93750 = true := by
  decide +kernel

private theorem chainP500k17h17_67 : ChainAt false policyP500k17h17 17 17 4825 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 4825) < 62500)

private theorem partP500k17h17_68 : entry false policyP500k17h17 17 17 85690 79764 5 1002561 93750 125000 = true := by
  decide +kernel

private theorem partP500k17h17_69 : entry false policyP500k17h17 17 17 79764 75614 5 941755 93750 125000 = true := by
  decide +kernel

private theorem partP500k17h17_70 : entry false policyP500k17h17 17 17 75614 71215 5 334263230312 93750 125000 = true := by
  decide +kernel

private theorem partP500k17h17_71 : entry false policyP500k17h17 17 17 71215 65515 5 351231195342 93750 125000 = true := by
  decide +kernel

private theorem partP500k17h17_72 : entry false policyP500k17h17 17 17 65515 58138 5 373429143334 93750 125000 = true := by
  decide +kernel

private theorem partP500k17h17_73 : entry false policyP500k17h17 17 17 58138 46985 5 656574 93750 125000 = true := by
  decide +kernel

private theorem partP500k17h17_74 : entry false policyP500k17h17 17 17 46985 23509 5 447316831954 93750 125000 = true := by
  decide +kernel

private theorem chainP500k17h17_75 : ChainAt false policyP500k17h17 17 17 23509 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 23509) < 93750)

private theorem chainP500k17h17_59 : ChainAt false policyP500k17h17 17 17 85690 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP500k17h17_60 (ChainAt.cons partP500k17h17_61 (ChainAt.cons partP500k17h17_62 (ChainAt.cons partP500k17h17_63 (ChainAt.cons partP500k17h17_64 (ChainAt.cons partP500k17h17_65 (ChainAt.cons partP500k17h17_66 (chainP500k17h17_67)))))))) (ChainAt.cons partP500k17h17_68 (ChainAt.cons partP500k17h17_69 (ChainAt.cons partP500k17h17_70 (ChainAt.cons partP500k17h17_71 (ChainAt.cons partP500k17h17_72 (ChainAt.cons partP500k17h17_73 (ChainAt.cons partP500k17h17_74 (chainP500k17h17_75))))))))

private theorem chainP500k17h17_56 : ChainAt false policyP500k17h17 17 17 94133 62500 125000 :=
  ChainAt.cons partP500k17h17_56 (ChainAt.cons partP500k17h17_57 (ChainAt.cons partP500k17h17_58 (chainP500k17h17_59)))

private theorem chainP500k17h17_20 : ChainAt false policyP500k17h17 17 17 146757 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP500k17h17_21 (ChainAt.cons partP500k17h17_22 (ChainAt.cons partP500k17h17_23 (ChainAt.cons partP500k17h17_24 (ChainAt.cons partP500k17h17_25 (ChainAt.cons partP500k17h17_26 (chainP500k17h17_27))))))) (ChainAt.cons partP500k17h17_50 (ChainAt.cons partP500k17h17_51 (ChainAt.cons partP500k17h17_52 (ChainAt.cons partP500k17h17_53 (ChainAt.cons partP500k17h17_54 (ChainAt.cons partP500k17h17_55 (chainP500k17h17_56)))))))

private theorem chainP500k17h17_13 : ChainAt false policyP500k17h17 17 17 179211 0 125000 :=
  ChainAt.cons partP500k17h17_13 (ChainAt.cons partP500k17h17_14 (ChainAt.cons partP500k17h17_15 (ChainAt.cons partP500k17h17_16 (ChainAt.cons partP500k17h17_17 (ChainAt.cons partP500k17h17_18 (ChainAt.cons partP500k17h17_19 (chainP500k17h17_20)))))))

private theorem partP500k17h17_76 : entry false policyP500k17h17 17 17 190797 173645 4 1709393 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_77 : entry false policyP500k17h17 17 17 173645 159798 4 1611771 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_78 : entry false policyP500k17h17 17 17 159798 150132 4 1527507 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_79 : entry false policyP500k17h17 17 17 150132 138563 4 1465213 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_80 : entry false policyP500k17h17 17 17 138563 128466 4 1386155 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_81 : entry false policyP500k17h17 17 17 128466 121564 4 1312337 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_82 : entry false policyP500k17h17 17 17 121564 116682 5 1258757 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_83 : entry false policyP500k17h17 17 17 116682 112215 5 1219063 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_84 : entry false policyP500k17h17 17 17 112215 108360 5 1181253 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_85 : entry false policyP500k17h17 17 17 108360 104843 5 1147337 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_86 : entry false policyP500k17h17 17 17 104843 100935 5 1115227 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_87 : entry false policyP500k17h17 17 17 100935 97000 5 1078081 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_88 : entry false policyP500k17h17 17 17 97000 93296 5 1038903 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_89 : entry false policyP500k17h17 17 17 93296 89554 5 1000143 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_90 : entry false policyP500k17h17 17 17 89554 85756 5 958823 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_91 : entry false policyP500k17h17 17 17 85756 82362 5 914241 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_92 : entry false policyP500k17h17 17 17 82362 78693 5 871681 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_93 : entry false policyP500k17h17 17 17 78693 75167 5 822089 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_94 : entry false policyP500k17h17 17 17 75167 72004 5 769951 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_95 : entry false policyP500k17h17 17 17 72004 67793 5 718212 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_96 : entry false policyP500k17h17 17 17 67793 59520 5 251274889926 125000 250000 = true := by
  decide +kernel

private theorem partP500k17h17_97 : entry false policyP500k17h17 17 17 59520 40606 5 283308660046 125000 250000 = true := by
  decide +kernel

private theorem chainP500k17h17_98 : ChainAt false policyP500k17h17 17 17 40606 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40606) < 125000)

private theorem chainP500k17h17_91 : ChainAt false policyP500k17h17 17 17 85756 125000 250000 :=
  ChainAt.cons partP500k17h17_91 (ChainAt.cons partP500k17h17_92 (ChainAt.cons partP500k17h17_93 (ChainAt.cons partP500k17h17_94 (ChainAt.cons partP500k17h17_95 (ChainAt.cons partP500k17h17_96 (ChainAt.cons partP500k17h17_97 (chainP500k17h17_98)))))))

private theorem chainP500k17h17_77 : ChainAt false policyP500k17h17 17 17 173645 125000 250000 :=
  ChainAt.cons partP500k17h17_77 (ChainAt.cons partP500k17h17_78 (ChainAt.cons partP500k17h17_79 (ChainAt.cons partP500k17h17_80 (ChainAt.cons partP500k17h17_81 (ChainAt.cons partP500k17h17_82 (ChainAt.cons partP500k17h17_83 (ChainAt.cons partP500k17h17_84 (ChainAt.cons partP500k17h17_85 (ChainAt.cons partP500k17h17_86 (ChainAt.cons partP500k17h17_87 (ChainAt.cons partP500k17h17_88 (ChainAt.cons partP500k17h17_89 (ChainAt.cons partP500k17h17_90 (chainP500k17h17_91))))))))))))))

private theorem chainP500k17h17_11 : ChainAt false policyP500k17h17 17 17 190797 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP500k17h17_12 (chainP500k17h17_13)) (ChainAt.cons partP500k17h17_76 (chainP500k17h17_77))

private theorem partP500k17h17_99 : entry false policyP500k17h17 17 17 221119 197485 4 1842127 250000 500000 = true := by
  decide +kernel

private theorem partP500k17h17_100 : entry false policyP500k17h17 17 17 197485 183291 4 1692335 250000 500000 = true := by
  decide +kernel

private theorem partP500k17h17_101 : entry false policyP500k17h17 17 17 183291 170355 4 1592501 250000 500000 = true := by
  decide +kernel

private theorem partP500k17h17_102 : entry false policyP500k17h17 17 17 170355 151564 4 1492767 250000 500000 = true := by
  decide +kernel

private theorem partP500k17h17_103 : entry false policyP500k17h17 17 17 151564 132530 4 1326601 250000 500000 = true := by
  decide +kernel

private theorem partP500k17h17_104 : entry false policyP500k17h17 17 17 132530 112531 5 1113673 250000 500000 = true := by
  decide +kernel

private theorem partP500k17h17_105 : entry false policyP500k17h17 17 17 112531 85005 5 729715 250000 500000 = true := by
  decide +kernel

private theorem chainP500k17h17_106 : ChainAt false policyP500k17h17 17 17 85005 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 85005) < 250000)

private theorem chainP500k17h17_5 : ChainAt false policyP500k17h17 17 17 221119 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP500k17h17_6 (ChainAt.cons partP500k17h17_7 (ChainAt.cons partP500k17h17_8 (ChainAt.cons partP500k17h17_9 (ChainAt.cons partP500k17h17_10 (chainP500k17h17_11)))))) (ChainAt.cons partP500k17h17_99 (ChainAt.cons partP500k17h17_100 (ChainAt.cons partP500k17h17_101 (ChainAt.cons partP500k17h17_102 (ChainAt.cons partP500k17h17_103 (ChainAt.cons partP500k17h17_104 (ChainAt.cons partP500k17h17_105 (chainP500k17h17_106))))))))

private theorem partP500k17h17_107 : entry false policyP500k17h17 17 17 254000 213842 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP500k17h17_108 : entry false policyP500k17h17 17 17 213842 168603 4 1654211 500000 1000000 = true := by
  decide +kernel

private theorem chainP500k17h17_109 : ChainAt false policyP500k17h17 17 17 168603 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 168603) < 500000)

private theorem chainP500k17h17_0 : ChainAt false policyP500k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP500k17h17_1 (ChainAt.cons partP500k17h17_2 (ChainAt.cons partP500k17h17_3 (ChainAt.cons partP500k17h17_4 (chainP500k17h17_5))))) (ChainAt.cons partP500k17h17_107 (ChainAt.cons partP500k17h17_108 (chainP500k17h17_109)))

private theorem coverP500k17h17 : Covers false policyP500k17h17 17 17 :=
  chainP500k17h17_0

theorem rangeP500k17h17 : Section false 500 518 17 17 :=
  section_of (N:=500) (M:=518) (k:=17) (H:=17) (p:=11896) (u:=99696) (P:=33579) coverP500k17h17 tollP500k17h17 gainP500k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
