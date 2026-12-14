module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k19h19 : Mid.Policy := ⟨450, 499, 36, 19, 15193, 106772, false⟩

private theorem gainS450k19h19 : WorstPoint.Gram.checkGain true 19 46662 450 50 = true := by
  decide +kernel

private theorem tollS450k19h19 : WorstPoint.crestToll policyS450k19h19 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k19h19_3 : entry true policyS450k19h19 19 19 254000 246043 5 1999 0 125000 = true := by
  decide +kernel

private theorem partS450k19h19_5 : entry true policyS450k19h19 19 19 246043 239171 5 1989111 0 62500 = true := by
  decide +kernel

private theorem partS450k19h19_6 : entry true policyS450k19h19 19 19 239171 235877 5 1961207 0 62500 = true := by
  decide +kernel

private theorem partS450k19h19_8 : entry true policyS450k19h19 19 19 235877 230830 5 1947689 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_9 : entry true policyS450k19h19 19 19 230830 227548 5 1926793 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_10 : entry true policyS450k19h19 19 19 227548 226056 5 1913081 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_11 : entry true policyS450k19h19 19 19 226056 220819 5 1906815 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_12 : entry true policyS450k19h19 19 19 220819 217696 5 112001996656 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_13 : entry true policyS450k19h19 19 19 217696 214016 5 121801993118 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_14 : entry true policyS450k19h19 19 19 214016 208474 5 133395988870 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_15 : entry true policyS450k19h19 19 19 208474 201791 5 150957982316 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_16 : entry true policyS450k19h19 19 19 201791 192711 5 172301974148 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_17 : entry true policyS450k19h19 19 19 192711 181042 5 201593962548 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_18 : entry true policyS450k19h19 19 19 181042 164083 5 239759946720 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_19 : entry true policyS450k19h19 19 19 164083 140592 5 296321921608 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_20 : entry true policyS450k19h19 19 19 140592 110030 5 376977881800 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_21 : entry true policyS450k19h19 19 19 110030 70733 5 486371818202 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_22 : entry true policyS450k19h19 19 19 70733 24953 5 635673704500 0 31250 = true := by
  decide +kernel

private theorem partS450k19h19_23 : entry true policyS450k19h19 19 19 24953 0 2 636862 0 31250 = true := by
  decide +kernel

private theorem chainS450k19h19_13 : ChainAt true policyS450k19h19 19 19 217696 0 31250 :=
  ChainAt.cons partS450k19h19_13 (ChainAt.cons partS450k19h19_14 (ChainAt.cons partS450k19h19_15 (ChainAt.cons partS450k19h19_16 (ChainAt.cons partS450k19h19_17 (ChainAt.cons partS450k19h19_18 (ChainAt.cons partS450k19h19_19 (ChainAt.cons partS450k19h19_20 (ChainAt.cons partS450k19h19_21 (ChainAt.cons partS450k19h19_22 (ChainAt.endAt partS450k19h19_23))))))))))

private theorem partS450k19h19_24 : entry true policyS450k19h19 19 19 235877 230495 5 1945783 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_25 : entry true policyS450k19h19 19 19 230495 228261 5 1922717 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_26 : entry true policyS450k19h19 19 19 228261 227029 5 1913059 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_27 : entry true policyS450k19h19 19 19 227029 221379 5 1907711 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_28 : entry true policyS450k19h19 19 19 221379 218277 5 315883296 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_29 : entry true policyS450k19h19 19 19 218277 214696 5 9941879200 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_30 : entry true policyS450k19h19 19 19 214696 209340 5 21097874386 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_31 : entry true policyS450k19h19 19 19 209340 202950 5 37875867006 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_32 : entry true policyS450k19h19 19 19 202950 194338 5 58037857908 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_33 : entry true policyS450k19h19 19 19 194338 182767 5 85469845102 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_34 : entry true policyS450k19h19 19 19 182767 166009 5 122807826822 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_35 : entry true policyS450k19h19 19 19 166009 143572 5 177909797842 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_36 : entry true policyS450k19h19 19 19 143572 114216 5 253725753376 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_37 : entry true policyS450k19h19 19 19 114216 77129 5 356817681840 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_38 : entry true policyS450k19h19 19 19 77129 34581 5 494317555784 31250 62500 = true := by
  decide +kernel

private theorem partS450k19h19_39 : entry true policyS450k19h19 19 19 34581 0 3 621760 31250 62500 = true := by
  decide +kernel

private theorem chainS450k19h19_29 : ChainAt true policyS450k19h19 19 19 218277 31250 62500 :=
  ChainAt.cons partS450k19h19_29 (ChainAt.cons partS450k19h19_30 (ChainAt.cons partS450k19h19_31 (ChainAt.cons partS450k19h19_32 (ChainAt.cons partS450k19h19_33 (ChainAt.cons partS450k19h19_34 (ChainAt.cons partS450k19h19_35 (ChainAt.cons partS450k19h19_36 (ChainAt.cons partS450k19h19_37 (ChainAt.cons partS450k19h19_38 (ChainAt.endAt partS450k19h19_39))))))))))

private theorem chainS450k19h19_7 : ChainAt true policyS450k19h19 19 19 235877 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS450k19h19_8 (ChainAt.cons partS450k19h19_9 (ChainAt.cons partS450k19h19_10 (ChainAt.cons partS450k19h19_11 (ChainAt.cons partS450k19h19_12 (chainS450k19h19_13)))))) (ChainAt.cons partS450k19h19_24 (ChainAt.cons partS450k19h19_25 (ChainAt.cons partS450k19h19_26 (ChainAt.cons partS450k19h19_27 (ChainAt.cons partS450k19h19_28 (chainS450k19h19_29))))))

private theorem partS450k19h19_40 : entry true policyS450k19h19 19 19 246043 237896 5 1988043 62500 125000 = true := by
  decide +kernel

private theorem partS450k19h19_41 : entry true policyS450k19h19 19 19 237896 235807 5 1952627 62500 125000 = true := by
  decide +kernel

private theorem partS450k19h19_42 : entry true policyS450k19h19 19 19 235807 234353 5 1943435 62500 125000 = true := by
  decide +kernel

private theorem partS450k19h19_44 : entry true policyS450k19h19 19 19 234353 230349 5 1937009 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_45 : entry true policyS450k19h19 19 19 230349 227895 5 1919195 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_46 : entry true policyS450k19h19 19 19 227895 220617 5 1908187 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_47 : entry true policyS450k19h19 19 19 220617 215962 5 1875136 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_48 : entry true policyS450k19h19 19 19 215962 209735 5 1853664 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_49 : entry true policyS450k19h19 19 19 209735 202565 5 1824518 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_50 : entry true policyS450k19h19 19 19 202565 193360 5 1790322 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_51 : entry true policyS450k19h19 19 19 193360 180535 5 1745360 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_52 : entry true policyS450k19h19 19 19 180535 162484 5 19907700450 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_53 : entry true policyS450k19h19 19 19 162484 138159 5 78835663266 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_54 : entry true policyS450k19h19 19 19 138159 106822 5 160589604426 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_55 : entry true policyS450k19h19 19 19 106822 68167 5 270325507022 62500 93750 = true := by
  decide +kernel

private theorem partS450k19h19_56 : entry true policyS450k19h19 19 19 68167 25696 5 413623322274 62500 93750 = true := by
  decide +kernel

private theorem chainS450k19h19_57 : ChainAt true policyS450k19h19 19 19 25696 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 25696) < 62500)

private theorem chainS450k19h19_48 : ChainAt true policyS450k19h19 19 19 215962 62500 93750 :=
  ChainAt.cons partS450k19h19_48 (ChainAt.cons partS450k19h19_49 (ChainAt.cons partS450k19h19_50 (ChainAt.cons partS450k19h19_51 (ChainAt.cons partS450k19h19_52 (ChainAt.cons partS450k19h19_53 (ChainAt.cons partS450k19h19_54 (ChainAt.cons partS450k19h19_55 (ChainAt.cons partS450k19h19_56 (chainS450k19h19_57)))))))))

private theorem partS450k19h19_58 : entry true policyS450k19h19 19 19 234353 230168 5 1934571 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_59 : entry true policyS450k19h19 19 19 230168 228060 5 1915245 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_60 : entry true policyS450k19h19 19 19 228060 219597 5 1905429 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_61 : entry true policyS450k19h19 19 19 219597 213461 5 1865436 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_62 : entry true policyS450k19h19 19 19 213461 205769 5 1835830 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_63 : entry true policyS450k19h19 19 19 205769 196265 5 1797948 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_64 : entry true policyS450k19h19 19 19 196265 183445 5 1749870 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_65 : entry true policyS450k19h19 19 19 183445 165340 5 1682560 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_66 : entry true policyS450k19h19 19 19 165340 141315 5 1581960 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_67 : entry true policyS450k19h19 19 19 141315 109827 5 39403475364 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_68 : entry true policyS450k19h19 19 19 109827 72085 5 147841361316 93750 125000 = true := by
  decide +kernel

private theorem partS450k19h19_69 : entry true policyS450k19h19 19 19 72085 30766 5 285071139776 93750 125000 = true := by
  decide +kernel

private theorem chainS450k19h19_70 : ChainAt true policyS450k19h19 19 19 30766 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 30766) < 93750)

private theorem chainS450k19h19_62 : ChainAt true policyS450k19h19 19 19 213461 93750 125000 :=
  ChainAt.cons partS450k19h19_62 (ChainAt.cons partS450k19h19_63 (ChainAt.cons partS450k19h19_64 (ChainAt.cons partS450k19h19_65 (ChainAt.cons partS450k19h19_66 (ChainAt.cons partS450k19h19_67 (ChainAt.cons partS450k19h19_68 (ChainAt.cons partS450k19h19_69 (chainS450k19h19_70))))))))

private theorem chainS450k19h19_43 : ChainAt true policyS450k19h19 19 19 234353 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partS450k19h19_44 (ChainAt.cons partS450k19h19_45 (ChainAt.cons partS450k19h19_46 (ChainAt.cons partS450k19h19_47 (chainS450k19h19_48))))) (ChainAt.cons partS450k19h19_58 (ChainAt.cons partS450k19h19_59 (ChainAt.cons partS450k19h19_60 (ChainAt.cons partS450k19h19_61 (chainS450k19h19_62)))))

private theorem chainS450k19h19_4 : ChainAt true policyS450k19h19 19 19 246043 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k19h19_5 (ChainAt.cons partS450k19h19_6 (chainS450k19h19_7))) (ChainAt.cons partS450k19h19_40 (ChainAt.cons partS450k19h19_41 (ChainAt.cons partS450k19h19_42 (chainS450k19h19_43))))

private theorem partS450k19h19_71 : entry true policyS450k19h19 19 19 254000 241112 5 1999 125000 250000 = true := by
  decide +kernel

private theorem partS450k19h19_72 : entry true policyS450k19h19 19 19 241112 239323 5 1963889 125000 250000 = true := by
  decide +kernel

private theorem partS450k19h19_74 : entry true policyS450k19h19 19 19 239323 233995 5 1955493 125000 187500 = true := by
  decide +kernel

private theorem partS450k19h19_75 : entry true policyS450k19h19 19 19 233995 232746 5 1930239 125000 187500 = true := by
  decide +kernel

private theorem partS450k19h19_77 : entry true policyS450k19h19 19 19 232746 228753 5 1924265 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_78 : entry true policyS450k19h19 19 19 228753 219635 5 1905017 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_79 : entry true policyS450k19h19 19 19 219635 213639 5 1860198 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_80 : entry true policyS450k19h19 19 19 213639 206159 5 1830032 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_81 : entry true policyS450k19h19 19 19 206159 197311 5 1791570 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_82 : entry true policyS450k19h19 19 19 197311 185243 5 1744792 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_83 : entry true policyS450k19h19 19 19 185243 166197 5 1678514 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_84 : entry true policyS450k19h19 19 19 166197 141781 5 1567118 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_85 : entry true policyS450k19h19 19 19 141781 109845 5 1408688 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_86 : entry true policyS450k19h19 19 19 109845 72498 5 37345197894 125000 156250 = true := by
  decide +kernel

private theorem partS450k19h19_87 : entry true policyS450k19h19 19 19 72498 31291 5 726666 125000 156250 = true := by
  decide +kernel

private theorem chainS450k19h19_88 : ChainAt true policyS450k19h19 19 19 31291 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 31291) < 125000)

private theorem chainS450k19h19_81 : ChainAt true policyS450k19h19 19 19 206159 125000 156250 :=
  ChainAt.cons partS450k19h19_81 (ChainAt.cons partS450k19h19_82 (ChainAt.cons partS450k19h19_83 (ChainAt.cons partS450k19h19_84 (ChainAt.cons partS450k19h19_85 (ChainAt.cons partS450k19h19_86 (ChainAt.cons partS450k19h19_87 (chainS450k19h19_88)))))))

private theorem partS450k19h19_89 : entry true policyS450k19h19 19 19 232746 228048 5 1921121 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_90 : entry true policyS450k19h19 19 19 228048 218796 5 1897509 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_91 : entry true policyS450k19h19 19 19 218796 211804 5 1849948 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_92 : entry true policyS450k19h19 19 19 211804 203139 5 1813002 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_93 : entry true policyS450k19h19 19 19 203139 192537 5 1765908 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_94 : entry true policyS450k19h19 19 19 192537 175777 5 1706114 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_95 : entry true policyS450k19h19 19 19 175777 154552 5 1605946 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_96 : entry true policyS450k19h19 19 19 154552 125850 5 1466626 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_97 : entry true policyS450k19h19 19 19 125850 91681 5 1245540 156250 187500 = true := by
  decide +kernel

private theorem partS450k19h19_98 : entry true policyS450k19h19 19 19 91681 53126 5 878350 156250 187500 = true := by
  decide +kernel

private theorem chainS450k19h19_99 : ChainAt true policyS450k19h19 19 19 53126 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 53126) < 156250)

private theorem chainS450k19h19_93 : ChainAt true policyS450k19h19 19 19 203139 156250 187500 :=
  ChainAt.cons partS450k19h19_93 (ChainAt.cons partS450k19h19_94 (ChainAt.cons partS450k19h19_95 (ChainAt.cons partS450k19h19_96 (ChainAt.cons partS450k19h19_97 (ChainAt.cons partS450k19h19_98 (chainS450k19h19_99))))))

private theorem chainS450k19h19_76 : ChainAt true policyS450k19h19 19 19 232746 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partS450k19h19_77 (ChainAt.cons partS450k19h19_78 (ChainAt.cons partS450k19h19_79 (ChainAt.cons partS450k19h19_80 (chainS450k19h19_81))))) (ChainAt.cons partS450k19h19_89 (ChainAt.cons partS450k19h19_90 (ChainAt.cons partS450k19h19_91 (ChainAt.cons partS450k19h19_92 (chainS450k19h19_93)))))

private theorem partS450k19h19_100 : entry true policyS450k19h19 19 19 239323 231980 5 1951559 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_101 : entry true policyS450k19h19 19 19 231980 230152 5 1913725 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_102 : entry true policyS450k19h19 19 19 230152 221943 5 1904159 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_103 : entry true policyS450k19h19 19 19 221943 217822 5 1860444 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_104 : entry true policyS450k19h19 19 19 217822 212902 5 1838006 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_105 : entry true policyS450k19h19 19 19 212902 207680 5 1810754 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_106 : entry true policyS450k19h19 19 19 207680 201300 5 1781252 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_107 : entry true policyS450k19h19 19 19 201300 194108 5 1744342 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_108 : entry true policyS450k19h19 19 19 194108 182081 5 1701498 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_109 : entry true policyS450k19h19 19 19 182081 166771 5 1626564 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_110 : entry true policyS450k19h19 19 19 166771 147138 5 1524100 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_111 : entry true policyS450k19h19 19 19 147138 121208 5 1377414 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_112 : entry true policyS450k19h19 19 19 121208 91163 5 1141548 187500 250000 = true := by
  decide +kernel

private theorem partS450k19h19_113 : entry true policyS450k19h19 19 19 91163 48351 5 695014 187500 250000 = true := by
  decide +kernel

private theorem chainS450k19h19_114 : ChainAt true policyS450k19h19 19 19 48351 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48351) < 187500)

private theorem chainS450k19h19_107 : ChainAt true policyS450k19h19 19 19 201300 187500 250000 :=
  ChainAt.cons partS450k19h19_107 (ChainAt.cons partS450k19h19_108 (ChainAt.cons partS450k19h19_109 (ChainAt.cons partS450k19h19_110 (ChainAt.cons partS450k19h19_111 (ChainAt.cons partS450k19h19_112 (ChainAt.cons partS450k19h19_113 (chainS450k19h19_114)))))))

private theorem chainS450k19h19_73 : ChainAt true policyS450k19h19 19 19 239323 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS450k19h19_74 (ChainAt.cons partS450k19h19_75 (chainS450k19h19_76))) (ChainAt.cons partS450k19h19_100 (ChainAt.cons partS450k19h19_101 (ChainAt.cons partS450k19h19_102 (ChainAt.cons partS450k19h19_103 (ChainAt.cons partS450k19h19_104 (ChainAt.cons partS450k19h19_105 (ChainAt.cons partS450k19h19_106 (chainS450k19h19_107))))))))

private theorem chainS450k19h19_2 : ChainAt true policyS450k19h19 19 19 254000 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k19h19_3 (chainS450k19h19_4)) (ChainAt.cons partS450k19h19_71 (ChainAt.cons partS450k19h19_72 (chainS450k19h19_73)))

private theorem partS450k19h19_115 : entry true policyS450k19h19 19 19 254000 233927 5 1000 250000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_116 : entry true policyS450k19h19 19 19 233927 230060 5 1916678 250000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_117 : entry true policyS450k19h19 19 19 230060 224295 5 1894590 250000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_118 : entry true policyS450k19h19 19 19 224295 222844 5 1860996 250000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_120 : entry true policyS450k19h19 19 19 222844 215598 5 1852408 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_121 : entry true policyS450k19h19 19 19 215598 213119 5 1808676 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_122 : entry true policyS450k19h19 19 19 213119 211014 5 1793374 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_123 : entry true policyS450k19h19 19 19 211014 208290 5 1780236 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_124 : entry true policyS450k19h19 19 19 208290 205944 5 1763032 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_125 : entry true policyS450k19h19 19 19 205944 203578 5 1748024 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_126 : entry true policyS450k19h19 19 19 203578 196645 5 1732702 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_127 : entry true policyS450k19h19 19 19 196645 189968 5 1686660 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_128 : entry true policyS450k19h19 19 19 189968 182389 5 1640558 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_129 : entry true policyS450k19h19 19 19 182389 172132 5 1585846 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_130 : entry true policyS450k19h19 19 19 172132 155656 5 1507054 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_131 : entry true policyS450k19h19 19 19 155656 136524 5 1365522 250000 375000 = true := by
  decide +kernel

private theorem partS450k19h19_132 : entry true policyS450k19h19 19 19 136524 108490 5 1164080 250000 375000 = true := by
  decide +kernel

private theorem chainS450k19h19_133 : ChainAt true policyS450k19h19 19 19 108490 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 108490) < 250000)

private theorem chainS450k19h19_126 : ChainAt true policyS450k19h19 19 19 203578 250000 375000 :=
  ChainAt.cons partS450k19h19_126 (ChainAt.cons partS450k19h19_127 (ChainAt.cons partS450k19h19_128 (ChainAt.cons partS450k19h19_129 (ChainAt.cons partS450k19h19_130 (ChainAt.cons partS450k19h19_131 (ChainAt.cons partS450k19h19_132 (chainS450k19h19_133)))))))

private theorem partS450k19h19_134 : entry true policyS450k19h19 19 19 222844 211622 5 1817076 375000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_135 : entry true policyS450k19h19 19 19 211622 197967 5 1728886 375000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_136 : entry true policyS450k19h19 19 19 197967 181548 5 1609384 375000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_137 : entry true policyS450k19h19 19 19 181548 158736 5 1438572 375000 500000 = true := by
  decide +kernel

private theorem partS450k19h19_138 : entry true policyS450k19h19 19 19 158736 120263 5 1074808 375000 500000 = true := by
  decide +kernel

private theorem chainS450k19h19_139 : ChainAt true policyS450k19h19 19 19 120263 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 120263) < 375000)

private theorem chainS450k19h19_119 : ChainAt true policyS450k19h19 19 19 222844 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS450k19h19_120 (ChainAt.cons partS450k19h19_121 (ChainAt.cons partS450k19h19_122 (ChainAt.cons partS450k19h19_123 (ChainAt.cons partS450k19h19_124 (ChainAt.cons partS450k19h19_125 (chainS450k19h19_126))))))) (ChainAt.cons partS450k19h19_134 (ChainAt.cons partS450k19h19_135 (ChainAt.cons partS450k19h19_136 (ChainAt.cons partS450k19h19_137 (ChainAt.cons partS450k19h19_138 (chainS450k19h19_139))))))

private theorem chainS450k19h19_1 : ChainAt true policyS450k19h19 19 19 254000 0 500000 :=
  ChainAt.split (mid:=250000) (chainS450k19h19_2) (ChainAt.cons partS450k19h19_115 (ChainAt.cons partS450k19h19_116 (ChainAt.cons partS450k19h19_117 (ChainAt.cons partS450k19h19_118 (chainS450k19h19_119)))))

private theorem partS450k19h19_140 : entry true policyS450k19h19 19 19 254000 238403 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partS450k19h19_141 : entry true policyS450k19h19 19 19 238403 219148 5 1907468 500000 1000000 = true := by
  decide +kernel

private theorem partS450k19h19_142 : entry true policyS450k19h19 19 19 219148 198588 5 1716596 500000 1000000 = true := by
  decide +kernel

private theorem partS450k19h19_143 : entry true policyS450k19h19 19 19 198588 165666 5 1426200 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k19h19_144 : ChainAt true policyS450k19h19 19 19 165666 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 165666) < 500000)

private theorem chainS450k19h19_0 : ChainAt true policyS450k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainS450k19h19_1) (ChainAt.cons partS450k19h19_140 (ChainAt.cons partS450k19h19_141 (ChainAt.cons partS450k19h19_142 (ChainAt.cons partS450k19h19_143 (chainS450k19h19_144)))))

private theorem coverS450k19h19 : Covers true policyS450k19h19 19 19 :=
  chainS450k19h19_0

theorem rangeS450k19h19 : Section true 450 499 19 19 :=
  section_of (N:=450) (M:=499) (k:=19) (H:=19) (p:=15193) (u:=106772) (P:=46662) coverS450k19h19 tollS450k19h19 gainS450k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
