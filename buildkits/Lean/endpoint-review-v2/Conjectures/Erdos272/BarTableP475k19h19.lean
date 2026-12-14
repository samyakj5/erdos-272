module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 499, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k19h19 : Mid.Policy := ⟨475, 499, 36, 19, 13596, 101413, false⟩

private theorem gainP475k19h19 : WorstPoint.Gram.checkGain false 19 35966 475 25 = true := by
  decide +kernel

private theorem tollP475k19h19 : WorstPoint.crestToll policyP475k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k19h19_1 : entry false policyP475k19h19 19 19 254000 249025 5 1999 0 500000 = true := by
  decide +kernel

private theorem partP475k19h19_3 : entry false policyP475k19h19 19 19 249025 235000 5 1999 0 250000 = true := by
  decide +kernel

private theorem partP475k19h19_4 : entry false policyP475k19h19 19 19 235000 230048 5 1944073 0 250000 = true := by
  decide +kernel

private theorem partP475k19h19_5 : entry false policyP475k19h19 19 19 230048 227926 5 1923535 0 250000 = true := by
  decide +kernel

private theorem partP475k19h19_6 : entry false policyP475k19h19 19 19 227926 223013 5 1914665 0 250000 = true := by
  decide +kernel

private theorem partP475k19h19_7 : entry false policyP475k19h19 19 19 223013 220848 5 1893973 0 250000 = true := by
  decide +kernel

private theorem partP475k19h19_9 : entry false policyP475k19h19 19 19 220848 211914 5 1884781 0 125000 = true := by
  decide +kernel

private theorem partP475k19h19_10 : entry false policyP475k19h19 19 19 211914 206969 5 1846367 0 125000 = true := by
  decide +kernel

private theorem partP475k19h19_11 : entry false policyP475k19h19 19 19 206969 204562 5 1824755 0 125000 = true := by
  decide +kernel

private theorem partP475k19h19_12 : entry false policyP475k19h19 19 19 204562 203133 5 1814143 0 125000 = true := by
  decide +kernel

private theorem partP475k19h19_14 : entry false policyP475k19h19 19 19 203133 194801 5 1807813 0 62500 = true := by
  decide +kernel

private theorem partP475k19h19_15 : entry false policyP475k19h19 19 19 194801 189201 5 1770453 0 62500 = true := by
  decide +kernel

private theorem partP475k19h19_16 : entry false policyP475k19h19 19 19 189201 183125 5 1744891 0 62500 = true := by
  decide +kernel

private theorem partP475k19h19_17 : entry false policyP475k19h19 19 19 183125 179458 5 1716727 0 62500 = true := by
  decide +kernel

private theorem partP475k19h19_18 : entry false policyP475k19h19 19 19 179458 176749 5 1699501 0 62500 = true := by
  decide +kernel

private theorem partP475k19h19_19 : entry false policyP475k19h19 19 19 176749 174388 5 1686663 0 62500 = true := by
  decide +kernel

private theorem partP475k19h19_21 : entry false policyP475k19h19 19 19 174388 167832 5 1675393 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_22 : entry false policyP475k19h19 19 19 167832 160052 5 310661954354 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_23 : entry false policyP475k19h19 19 19 160052 149538 5 337229942488 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_24 : entry false policyP475k19h19 19 19 149538 135201 5 373621925426 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_25 : entry false policyP475k19h19 19 19 135201 116183 5 424199899986 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_26 : entry false policyP475k19h19 19 19 116183 90805 5 493103861528 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_27 : entry false policyP475k19h19 19 19 90805 58265 5 588607798962 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_28 : entry false policyP475k19h19 19 19 58265 20192 5 717901688426 0 31250 = true := by
  decide +kernel

private theorem partP475k19h19_29 : entry false policyP475k19h19 19 19 20192 0 2 573396 0 31250 = true := by
  decide +kernel

private theorem chainP475k19h19_27 : ChainAt false policyP475k19h19 19 19 90805 0 31250 :=
  ChainAt.cons partP475k19h19_27 (ChainAt.cons partP475k19h19_28 (ChainAt.endAt partP475k19h19_29))

private theorem partP475k19h19_30 : entry false policyP475k19h19 19 19 174388 165778 5 1662529 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_31 : entry false policyP475k19h19 19 19 165778 156722 5 205391824134 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_32 : entry false policyP475k19h19 19 19 156722 144844 5 236055807370 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_33 : entry false policyP475k19h19 19 19 144844 128922 5 276893783632 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_34 : entry false policyP475k19h19 19 19 128922 107690 5 332797748132 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_35 : entry false policyP475k19h19 19 19 107690 80144 5 409581692378 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_36 : entry false policyP475k19h19 19 19 80144 47757 5 513439598884 31250 62500 = true := by
  decide +kernel

private theorem partP475k19h19_37 : entry false policyP475k19h19 19 19 47757 11194 5 642645429880 31250 62500 = true := by
  decide +kernel

private theorem chainP475k19h19_38 : ChainAt false policyP475k19h19 19 19 11194 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 11194) < 31250)

private theorem chainP475k19h19_36 : ChainAt false policyP475k19h19 19 19 80144 31250 62500 :=
  ChainAt.cons partP475k19h19_36 (ChainAt.cons partP475k19h19_37 (chainP475k19h19_38))

private theorem chainP475k19h19_20 : ChainAt false policyP475k19h19 19 19 174388 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP475k19h19_21 (ChainAt.cons partP475k19h19_22 (ChainAt.cons partP475k19h19_23 (ChainAt.cons partP475k19h19_24 (ChainAt.cons partP475k19h19_25 (ChainAt.cons partP475k19h19_26 (chainP475k19h19_27))))))) (ChainAt.cons partP475k19h19_30 (ChainAt.cons partP475k19h19_31 (ChainAt.cons partP475k19h19_32 (ChainAt.cons partP475k19h19_33 (ChainAt.cons partP475k19h19_34 (ChainAt.cons partP475k19h19_35 (chainP475k19h19_36)))))))

private theorem partP475k19h19_39 : entry false policyP475k19h19 19 19 203133 192346 5 1793057 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_40 : entry false policyP475k19h19 19 19 192346 183266 5 1740331 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_41 : entry false policyP475k19h19 19 19 183266 176050 5 1694573 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_42 : entry false policyP475k19h19 19 19 176050 170886 5 1657229 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_43 : entry false policyP475k19h19 19 19 170886 168048 5 1629935 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_44 : entry false policyP475k19h19 19 19 168048 164957 5 1614721 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_45 : entry false policyP475k19h19 19 19 164957 161502 5 97117695088 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_46 : entry false policyP475k19h19 19 19 161502 156905 5 108647687666 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_47 : entry false policyP475k19h19 19 19 156905 150417 5 124075677488 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_48 : entry false policyP475k19h19 19 19 150417 141842 5 146023662492 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_49 : entry false policyP475k19h19 19 19 141842 131269 5 175347641422 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_50 : entry false policyP475k19h19 19 19 131269 115307 5 212023613214 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_51 : entry false policyP475k19h19 19 19 115307 95674 5 268531564952 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_52 : entry false policyP475k19h19 19 19 95674 72212 5 340065493006 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_53 : entry false policyP475k19h19 19 19 72212 46101 5 949158 62500 125000 = true := by
  decide +kernel

private theorem partP475k19h19_54 : entry false policyP475k19h19 19 19 46101 10168 5 633232 62500 125000 = true := by
  decide +kernel

private theorem chainP475k19h19_55 : ChainAt false policyP475k19h19 19 19 10168 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 10168) < 62500)

private theorem chainP475k19h19_52 : ChainAt false policyP475k19h19 19 19 95674 62500 125000 :=
  ChainAt.cons partP475k19h19_52 (ChainAt.cons partP475k19h19_53 (ChainAt.cons partP475k19h19_54 (chainP475k19h19_55)))

private theorem chainP475k19h19_13 : ChainAt false policyP475k19h19 19 19 203133 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k19h19_14 (ChainAt.cons partP475k19h19_15 (ChainAt.cons partP475k19h19_16 (ChainAt.cons partP475k19h19_17 (ChainAt.cons partP475k19h19_18 (ChainAt.cons partP475k19h19_19 (chainP475k19h19_20))))))) (ChainAt.cons partP475k19h19_39 (ChainAt.cons partP475k19h19_40 (ChainAt.cons partP475k19h19_41 (ChainAt.cons partP475k19h19_42 (ChainAt.cons partP475k19h19_43 (ChainAt.cons partP475k19h19_44 (ChainAt.cons partP475k19h19_45 (ChainAt.cons partP475k19h19_46 (ChainAt.cons partP475k19h19_47 (ChainAt.cons partP475k19h19_48 (ChainAt.cons partP475k19h19_49 (ChainAt.cons partP475k19h19_50 (ChainAt.cons partP475k19h19_51 (chainP475k19h19_52))))))))))))))

private theorem partP475k19h19_56 : entry false policyP475k19h19 19 19 220848 207848 5 1866233 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_57 : entry false policyP475k19h19 19 19 207848 202483 5 1800339 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_58 : entry false policyP475k19h19 19 19 202483 199036 5 1772311 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_59 : entry false policyP475k19h19 19 19 199036 197448 5 1754027 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_60 : entry false policyP475k19h19 19 19 197448 191618 5 1745529 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_61 : entry false policyP475k19h19 19 19 191618 188768 5 1713901 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_62 : entry false policyP475k19h19 19 19 188768 187152 5 1698189 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_63 : entry false policyP475k19h19 19 19 187152 185488 5 1689203 125000 250000 = true := by
  decide +kernel

private theorem partP475k19h19_65 : entry false policyP475k19h19 19 19 185488 176262 5 1679891 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_66 : entry false policyP475k19h19 19 19 176262 169425 5 1627115 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_67 : entry false policyP475k19h19 19 19 169425 164447 5 1586655 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_68 : entry false policyP475k19h19 19 19 164447 160600 5 1556404 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_69 : entry false policyP475k19h19 19 19 160600 155812 5 1532538 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_70 : entry false policyP475k19h19 19 19 155812 149823 5 1502194 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_71 : entry false policyP475k19h19 19 19 149823 139802 5 1463168 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_72 : entry false policyP475k19h19 19 19 139802 126562 5 1394884 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_73 : entry false policyP475k19h19 19 19 126562 110362 5 7119304948 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_74 : entry false policyP475k19h19 19 19 110362 91226 5 63517228622 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_75 : entry false policyP475k19h19 19 19 91226 68811 5 977576 125000 187500 = true := by
  decide +kernel

private theorem partP475k19h19_76 : entry false policyP475k19h19 19 19 68811 36289 5 215018874340 125000 187500 = true := by
  decide +kernel

private theorem chainP475k19h19_77 : ChainAt false policyP475k19h19 19 19 36289 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 36289) < 125000)

private theorem chainP475k19h19_74 : ChainAt false policyP475k19h19 19 19 110362 125000 187500 :=
  ChainAt.cons partP475k19h19_74 (ChainAt.cons partP475k19h19_75 (ChainAt.cons partP475k19h19_76 (chainP475k19h19_77)))

private theorem partP475k19h19_78 : entry false policyP475k19h19 19 19 185488 174998 5 1648243 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_79 : entry false policyP475k19h19 19 19 174998 167243 5 1580249 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_80 : entry false policyP475k19h19 19 19 167243 160298 5 1527397 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_81 : entry false policyP475k19h19 19 19 160298 152566 5 1477904 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_82 : entry false policyP475k19h19 19 19 152566 142761 5 1420040 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_83 : entry false policyP475k19h19 19 19 142761 130429 5 1341666 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_84 : entry false policyP475k19h19 19 19 130429 115248 5 1232930 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_85 : entry false policyP475k19h19 19 19 115248 97528 5 1076128 187500 250000 = true := by
  decide +kernel

private theorem partP475k19h19_86 : entry false policyP475k19h19 19 19 97528 71192 5 828412 187500 250000 = true := by
  decide +kernel

private theorem chainP475k19h19_87 : ChainAt false policyP475k19h19 19 19 71192 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 71192) < 187500)

private theorem chainP475k19h19_64 : ChainAt false policyP475k19h19 19 19 185488 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP475k19h19_65 (ChainAt.cons partP475k19h19_66 (ChainAt.cons partP475k19h19_67 (ChainAt.cons partP475k19h19_68 (ChainAt.cons partP475k19h19_69 (ChainAt.cons partP475k19h19_70 (ChainAt.cons partP475k19h19_71 (ChainAt.cons partP475k19h19_72 (ChainAt.cons partP475k19h19_73 (chainP475k19h19_74)))))))))) (ChainAt.cons partP475k19h19_78 (ChainAt.cons partP475k19h19_79 (ChainAt.cons partP475k19h19_80 (ChainAt.cons partP475k19h19_81 (ChainAt.cons partP475k19h19_82 (ChainAt.cons partP475k19h19_83 (ChainAt.cons partP475k19h19_84 (ChainAt.cons partP475k19h19_85 (ChainAt.cons partP475k19h19_86 (chainP475k19h19_87))))))))))

private theorem chainP475k19h19_60 : ChainAt false policyP475k19h19 19 19 197448 125000 250000 :=
  ChainAt.cons partP475k19h19_60 (ChainAt.cons partP475k19h19_61 (ChainAt.cons partP475k19h19_62 (ChainAt.cons partP475k19h19_63 (chainP475k19h19_64))))

private theorem chainP475k19h19_8 : ChainAt false policyP475k19h19 19 19 220848 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP475k19h19_9 (ChainAt.cons partP475k19h19_10 (ChainAt.cons partP475k19h19_11 (ChainAt.cons partP475k19h19_12 (chainP475k19h19_13))))) (ChainAt.cons partP475k19h19_56 (ChainAt.cons partP475k19h19_57 (ChainAt.cons partP475k19h19_58 (ChainAt.cons partP475k19h19_59 (chainP475k19h19_60)))))

private theorem partP475k19h19_88 : entry false policyP475k19h19 19 19 249025 223475 5 1999793 250000 500000 = true := by
  decide +kernel

private theorem partP475k19h19_89 : entry false policyP475k19h19 19 19 223475 211563 5 1856149 250000 500000 = true := by
  decide +kernel

private theorem partP475k19h19_90 : entry false policyP475k19h19 19 19 211563 207925 5 1783677 250000 500000 = true := by
  decide +kernel

private theorem partP475k19h19_91 : entry false policyP475k19h19 19 19 207925 206327 5 1760709 250000 500000 = true := by
  decide +kernel

private theorem partP475k19h19_93 : entry false policyP475k19h19 19 19 206327 198275 5 1750487 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_94 : entry false policyP475k19h19 19 19 198275 188516 5 1697647 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_95 : entry false policyP475k19h19 19 19 188516 182565 5 1630283 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_96 : entry false policyP475k19h19 19 19 182565 176148 5 1587149 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_97 : entry false policyP475k19h19 19 19 176148 167683 5 1538621 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_98 : entry false policyP475k19h19 19 19 167683 160043 5 1470883 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_99 : entry false policyP475k19h19 19 19 160043 153964 5 1405385 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_100 : entry false policyP475k19h19 19 19 153964 149096 5 1349647 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_101 : entry false policyP475k19h19 19 19 149096 142961 5 1302206 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_102 : entry false policyP475k19h19 19 19 142961 133278 5 1238060 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_103 : entry false policyP475k19h19 19 19 133278 117670 5 1123424 250000 375000 = true := by
  decide +kernel

private theorem partP475k19h19_104 : entry false policyP475k19h19 19 19 117670 91045 5 869308 250000 375000 = true := by
  decide +kernel

private theorem chainP475k19h19_105 : ChainAt false policyP475k19h19 19 19 91045 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 91045) < 250000)

private theorem chainP475k19h19_98 : ChainAt false policyP475k19h19 19 19 167683 250000 375000 :=
  ChainAt.cons partP475k19h19_98 (ChainAt.cons partP475k19h19_99 (ChainAt.cons partP475k19h19_100 (ChainAt.cons partP475k19h19_101 (ChainAt.cons partP475k19h19_102 (ChainAt.cons partP475k19h19_103 (ChainAt.cons partP475k19h19_104 (chainP475k19h19_105)))))))

private theorem partP475k19h19_106 : entry false policyP475k19h19 19 19 206327 187508 5 1684373 375000 500000 = true := by
  decide +kernel

private theorem partP475k19h19_107 : entry false policyP475k19h19 19 19 187508 169590 5 1505087 375000 500000 = true := by
  decide +kernel

private theorem partP475k19h19_108 : entry false policyP475k19h19 19 19 169590 149339 5 1280301 375000 500000 = true := by
  decide +kernel

private theorem chainP475k19h19_109 : ChainAt false policyP475k19h19 19 19 149339 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 149339) < 375000)

private theorem chainP475k19h19_92 : ChainAt false policyP475k19h19 19 19 206327 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP475k19h19_93 (ChainAt.cons partP475k19h19_94 (ChainAt.cons partP475k19h19_95 (ChainAt.cons partP475k19h19_96 (ChainAt.cons partP475k19h19_97 (chainP475k19h19_98)))))) (ChainAt.cons partP475k19h19_106 (ChainAt.cons partP475k19h19_107 (ChainAt.cons partP475k19h19_108 (chainP475k19h19_109))))

private theorem chainP475k19h19_2 : ChainAt false policyP475k19h19 19 19 249025 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k19h19_3 (ChainAt.cons partP475k19h19_4 (ChainAt.cons partP475k19h19_5 (ChainAt.cons partP475k19h19_6 (ChainAt.cons partP475k19h19_7 (chainP475k19h19_8)))))) (ChainAt.cons partP475k19h19_88 (ChainAt.cons partP475k19h19_89 (ChainAt.cons partP475k19h19_90 (ChainAt.cons partP475k19h19_91 (chainP475k19h19_92)))))

private theorem partP475k19h19_110 : entry false policyP475k19h19 19 19 254000 228825 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP475k19h19_111 : entry false policyP475k19h19 19 19 228825 201137 5 1818145 500000 1000000 = true := by
  decide +kernel

private theorem partP475k19h19_112 : entry false policyP475k19h19 19 19 201137 167964 5 1472113 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k19h19_113 : ChainAt false policyP475k19h19 19 19 167964 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167964) < 500000)

private theorem chainP475k19h19_0 : ChainAt false policyP475k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k19h19_1 (chainP475k19h19_2)) (ChainAt.cons partP475k19h19_110 (ChainAt.cons partP475k19h19_111 (ChainAt.cons partP475k19h19_112 (chainP475k19h19_113))))

private theorem coverP475k19h19 : Covers false policyP475k19h19 19 19 :=
  chainP475k19h19_0

theorem rangeP475k19h19 : Section false 475 499 19 19 :=
  section_of (N:=475) (M:=499) (k:=19) (H:=19) (p:=13596) (u:=101413) (P:=35966) coverP475k19h19 tollP475k19h19 gainP475k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
