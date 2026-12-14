module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 474, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k19h19 : Mid.Policy := ⟨450, 474, 36, 19, 14372, 101926, false⟩

private theorem gainP450k19h19 : WorstPoint.Gram.checkGain false 19 35397 450 25 = true := by
  decide +kernel

private theorem tollP450k19h19 : WorstPoint.crestToll policyP450k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k19h19_2 : entry false policyP450k19h19 19 19 254000 244374 5 1999 0 250000 = true := by
  decide +kernel

private theorem partP450k19h19_4 : entry false policyP450k19h19 19 19 244374 235828 5 1982369 0 125000 = true := by
  decide +kernel

private theorem partP450k19h19_5 : entry false policyP450k19h19 19 19 235828 232114 5 1947487 0 125000 = true := by
  decide +kernel

private theorem partP450k19h19_6 : entry false policyP450k19h19 19 19 232114 230405 5 1932131 0 125000 = true := by
  decide +kernel

private theorem partP450k19h19_7 : entry false policyP450k19h19 19 19 230405 229174 5 1925023 0 125000 = true := by
  decide +kernel

private theorem partP450k19h19_9 : entry false policyP450k19h19 19 19 229174 222220 5 1919887 0 62500 = true := by
  decide +kernel

private theorem partP450k19h19_10 : entry false policyP450k19h19 19 19 222220 214156 5 1890611 0 62500 = true := by
  decide +kernel

private theorem partP450k19h19_11 : entry false policyP450k19h19 19 19 214156 209725 5 1856081 0 62500 = true := by
  decide +kernel

private theorem partP450k19h19_12 : entry false policyP450k19h19 19 19 209725 207436 5 1836831 0 62500 = true := by
  decide +kernel

private theorem partP450k19h19_14 : entry false policyP450k19h19 19 19 207436 201858 5 1826807 0 31250 = true := by
  decide +kernel

private theorem partP450k19h19_15 : entry false policyP450k19h19 19 19 201858 197583 5 1802147 0 31250 = true := by
  decide +kernel

private theorem partP450k19h19_16 : entry false policyP450k19h19 19 19 197583 194554 5 1783015 0 31250 = true := by
  decide +kernel

private theorem partP450k19h19_17 : entry false policyP450k19h19 19 19 194554 193009 5 1769333 0 31250 = true := by
  decide +kernel

private theorem partP450k19h19_19 : entry false policyP450k19h19 19 19 193009 189082 5 1762313 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_20 : entry false policyP450k19h19 19 19 189082 185312 5 226823971166 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_21 : entry false policyP450k19h19 19 19 185312 178862 5 239215966130 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_22 : entry false policyP450k19h19 19 19 178862 170012 5 260567957250 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_23 : entry false policyP450k19h19 19 19 170012 158057 5 290173944474 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_24 : entry false policyP450k19h19 19 19 158057 140798 5 330765926020 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_25 : entry false policyP450k19h19 19 19 140798 117760 5 390641896564 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_26 : entry false policyP450k19h19 19 19 117760 87753 5 473111850758 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_27 : entry false policyP450k19h19 19 19 87753 50034 5 585423775348 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_28 : entry false policyP450k19h19 19 19 50034 6594 4 796339696070 0 15625 = true := by
  decide +kernel

private theorem partP450k19h19_29 : entry false policyP450k19h19 19 19 6594 0 2 329814 0 15625 = true := by
  decide +kernel

private theorem chainP450k19h19_27 : ChainAt false policyP450k19h19 19 19 87753 0 15625 :=
  ChainAt.cons partP450k19h19_27 (ChainAt.cons partP450k19h19_28 (ChainAt.endAt partP450k19h19_29))

private theorem partP450k19h19_30 : entry false policyP450k19h19 19 19 193009 189088 5 1757915 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_31 : entry false policyP450k19h19 19 19 189088 185749 5 171059910654 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_32 : entry false policyP450k19h19 19 19 185749 179754 5 181967905808 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_33 : entry false policyP450k19h19 19 19 179754 171475 5 201679896856 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_34 : entry false policyP450k19h19 19 19 171475 160201 5 229165883926 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_35 : entry false policyP450k19h19 19 19 160201 143775 5 267111865152 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_36 : entry false policyP450k19h19 19 19 143775 122354 5 323517835022 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_37 : entry false policyP450k19h19 19 19 122354 94532 5 399223789592 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_38 : entry false policyP450k19h19 19 19 94532 59360 5 501575716166 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_39 : entry false policyP450k19h19 19 19 59360 19760 4 697247642198 15625 31250 = true := by
  decide +kernel

private theorem partP450k19h19_40 : entry false policyP450k19h19 19 19 19760 0 2 474584 15625 31250 = true := by
  decide +kernel

private theorem chainP450k19h19_38 : ChainAt false policyP450k19h19 19 19 94532 15625 31250 :=
  ChainAt.cons partP450k19h19_38 (ChainAt.cons partP450k19h19_39 (ChainAt.endAt partP450k19h19_40))

private theorem chainP450k19h19_18 : ChainAt false policyP450k19h19 19 19 193009 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP450k19h19_19 (ChainAt.cons partP450k19h19_20 (ChainAt.cons partP450k19h19_21 (ChainAt.cons partP450k19h19_22 (ChainAt.cons partP450k19h19_23 (ChainAt.cons partP450k19h19_24 (ChainAt.cons partP450k19h19_25 (ChainAt.cons partP450k19h19_26 (chainP450k19h19_27))))))))) (ChainAt.cons partP450k19h19_30 (ChainAt.cons partP450k19h19_31 (ChainAt.cons partP450k19h19_32 (ChainAt.cons partP450k19h19_33 (ChainAt.cons partP450k19h19_34 (ChainAt.cons partP450k19h19_35 (ChainAt.cons partP450k19h19_36 (ChainAt.cons partP450k19h19_37 (chainP450k19h19_38)))))))))

private theorem partP450k19h19_41 : entry false policyP450k19h19 19 19 207436 200426 5 1820465 31250 62500 = true := by
  decide +kernel

private theorem partP450k19h19_42 : entry false policyP450k19h19 19 19 200426 197053 5 1788177 31250 62500 = true := by
  decide +kernel

private theorem partP450k19h19_43 : entry false policyP450k19h19 19 19 197053 194001 5 1772423 31250 62500 = true := by
  decide +kernel

private theorem partP450k19h19_44 : entry false policyP450k19h19 19 19 194001 191914 5 1758041 31250 62500 = true := by
  decide +kernel

private theorem partP450k19h19_45 : entry false policyP450k19h19 19 19 191914 190245 5 1748135 31250 62500 = true := by
  decide +kernel

private theorem partP450k19h19_47 : entry false policyP450k19h19 19 19 190245 186766 5 1740173 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_48 : entry false policyP450k19h19 19 19 186766 180678 5 123151846598 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_49 : entry false policyP450k19h19 19 19 180678 172357 5 143029836800 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_50 : entry false policyP450k19h19 19 19 172357 160696 5 170461822770 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_51 : entry false policyP450k19h19 19 19 160696 144351 5 209439801748 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_52 : entry false policyP450k19h19 19 19 144351 122657 5 265175769172 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_53 : entry false policyP450k19h19 19 19 122657 94581 5 341291718912 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_54 : entry false policyP450k19h19 19 19 94581 59931 5 443815637016 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_55 : entry false policyP450k19h19 19 19 59931 19655 5 577557489334 31250 46875 = true := by
  decide +kernel

private theorem partP450k19h19_56 : entry false policyP450k19h19 19 19 19655 0 2 329008 31250 46875 = true := by
  decide +kernel

private theorem chainP450k19h19_54 : ChainAt false policyP450k19h19 19 19 94581 31250 46875 :=
  ChainAt.cons partP450k19h19_54 (ChainAt.cons partP450k19h19_55 (ChainAt.endAt partP450k19h19_56))

private theorem partP450k19h19_57 : entry false policyP450k19h19 19 19 190245 186374 5 1735123 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_58 : entry false policyP450k19h19 19 19 186374 179943 5 69227785312 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_59 : entry false policyP450k19h19 19 19 179943 170745 5 90123774078 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_60 : entry false policyP450k19h19 19 19 170745 157512 5 120325757162 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_61 : entry false policyP450k19h19 19 19 157512 139690 5 164449730844 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_62 : entry false policyP450k19h19 19 19 139690 116063 5 225201691002 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_63 : entry false policyP450k19h19 19 19 116063 86139 5 308287628020 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_64 : entry false policyP450k19h19 19 19 86139 50363 5 418179522918 46875 62500 = true := by
  decide +kernel

private theorem partP450k19h19_65 : entry false policyP450k19h19 19 19 50363 9516 5 557533319304 46875 62500 = true := by
  decide +kernel

private theorem chainP450k19h19_66 : ChainAt false policyP450k19h19 19 19 9516 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 9516) < 46875)

private theorem chainP450k19h19_64 : ChainAt false policyP450k19h19 19 19 86139 46875 62500 :=
  ChainAt.cons partP450k19h19_64 (ChainAt.cons partP450k19h19_65 (chainP450k19h19_66))

private theorem chainP450k19h19_46 : ChainAt false policyP450k19h19 19 19 190245 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP450k19h19_47 (ChainAt.cons partP450k19h19_48 (ChainAt.cons partP450k19h19_49 (ChainAt.cons partP450k19h19_50 (ChainAt.cons partP450k19h19_51 (ChainAt.cons partP450k19h19_52 (ChainAt.cons partP450k19h19_53 (chainP450k19h19_54)))))))) (ChainAt.cons partP450k19h19_57 (ChainAt.cons partP450k19h19_58 (ChainAt.cons partP450k19h19_59 (ChainAt.cons partP450k19h19_60 (ChainAt.cons partP450k19h19_61 (ChainAt.cons partP450k19h19_62 (ChainAt.cons partP450k19h19_63 (chainP450k19h19_64))))))))

private theorem chainP450k19h19_13 : ChainAt false policyP450k19h19 19 19 207436 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP450k19h19_14 (ChainAt.cons partP450k19h19_15 (ChainAt.cons partP450k19h19_16 (ChainAt.cons partP450k19h19_17 (chainP450k19h19_18))))) (ChainAt.cons partP450k19h19_41 (ChainAt.cons partP450k19h19_42 (ChainAt.cons partP450k19h19_43 (ChainAt.cons partP450k19h19_44 (ChainAt.cons partP450k19h19_45 (chainP450k19h19_46))))))

private theorem partP450k19h19_67 : entry false policyP450k19h19 19 19 229174 222878 5 1913933 62500 125000 = true := by
  decide +kernel

private theorem partP450k19h19_68 : entry false policyP450k19h19 19 19 222878 212840 5 1885471 62500 125000 = true := by
  decide +kernel

private theorem partP450k19h19_69 : entry false policyP450k19h19 19 19 212840 207084 5 1839115 62500 125000 = true := by
  decide +kernel

private theorem partP450k19h19_70 : entry false policyP450k19h19 19 19 207084 203616 5 1811955 62500 125000 = true := by
  decide +kernel

private theorem partP450k19h19_71 : entry false policyP450k19h19 19 19 203616 202082 5 1795379 62500 125000 = true := by
  decide +kernel

private theorem partP450k19h19_73 : entry false policyP450k19h19 19 19 202082 196747 5 1787993 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_74 : entry false policyP450k19h19 19 19 196747 192592 5 1762049 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_75 : entry false policyP450k19h19 19 19 192592 189697 5 1741553 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_76 : entry false policyP450k19h19 19 19 189697 185348 5 1727117 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_77 : entry false policyP450k19h19 19 19 185348 180399 5 17625722806 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_78 : entry false policyP450k19h19 19 19 180399 172935 5 33625713466 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_79 : entry false policyP450k19h19 19 19 172935 162942 5 57957698780 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_80 : entry false policyP450k19h19 19 19 162942 149764 5 90915677862 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_81 : entry false policyP450k19h19 19 19 149764 132651 5 135081647778 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_82 : entry false policyP450k19h19 19 19 132651 109606 5 193697603556 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_83 : entry false policyP450k19h19 19 19 109606 81211 5 275069531710 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_84 : entry false policyP450k19h19 19 19 81211 48480 5 379623412398 62500 93750 = true := by
  decide +kernel

private theorem partP450k19h19_85 : entry false policyP450k19h19 19 19 48480 11176 5 669728 62500 93750 = true := by
  decide +kernel

private theorem chainP450k19h19_86 : ChainAt false policyP450k19h19 19 19 11176 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 11176) < 62500)

private theorem chainP450k19h19_85 : ChainAt false policyP450k19h19 19 19 48480 62500 93750 :=
  ChainAt.cons partP450k19h19_85 (chainP450k19h19_86)

private theorem partP450k19h19_87 : entry false policyP450k19h19 19 19 202082 195330 5 1779471 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_88 : entry false policyP450k19h19 19 19 195330 190721 5 1745059 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_89 : entry false policyP450k19h19 19 19 190721 184800 5 1721127 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_90 : entry false policyP450k19h19 19 19 184800 179263 5 1689818 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_91 : entry false policyP450k19h19 19 19 179263 171451 5 1659936 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_92 : entry false policyP450k19h19 19 19 171451 160845 5 1616710 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_93 : entry false policyP450k19h19 19 19 160845 146930 5 1555834 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_94 : entry false policyP450k19h19 19 19 146930 128597 5 34327505904 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_95 : entry false policyP450k19h19 19 19 128597 104288 5 96707447960 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_96 : entry false policyP450k19h19 19 19 104288 75218 5 182105351214 93750 125000 = true := by
  decide +kernel

private theorem partP450k19h19_97 : entry false policyP450k19h19 19 19 75218 42694 5 288721180252 93750 125000 = true := by
  decide +kernel

private theorem chainP450k19h19_98 : ChainAt false policyP450k19h19 19 19 42694 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 42694) < 93750)

private theorem chainP450k19h19_72 : ChainAt false policyP450k19h19 19 19 202082 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP450k19h19_73 (ChainAt.cons partP450k19h19_74 (ChainAt.cons partP450k19h19_75 (ChainAt.cons partP450k19h19_76 (ChainAt.cons partP450k19h19_77 (ChainAt.cons partP450k19h19_78 (ChainAt.cons partP450k19h19_79 (ChainAt.cons partP450k19h19_80 (ChainAt.cons partP450k19h19_81 (ChainAt.cons partP450k19h19_82 (ChainAt.cons partP450k19h19_83 (ChainAt.cons partP450k19h19_84 (chainP450k19h19_85))))))))))))) (ChainAt.cons partP450k19h19_87 (ChainAt.cons partP450k19h19_88 (ChainAt.cons partP450k19h19_89 (ChainAt.cons partP450k19h19_90 (ChainAt.cons partP450k19h19_91 (ChainAt.cons partP450k19h19_92 (ChainAt.cons partP450k19h19_93 (ChainAt.cons partP450k19h19_94 (ChainAt.cons partP450k19h19_95 (ChainAt.cons partP450k19h19_96 (ChainAt.cons partP450k19h19_97 (chainP450k19h19_98))))))))))))

private theorem chainP450k19h19_71 : ChainAt false policyP450k19h19 19 19 203616 62500 125000 :=
  ChainAt.cons partP450k19h19_71 (chainP450k19h19_72)

private theorem chainP450k19h19_8 : ChainAt false policyP450k19h19 19 19 229174 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k19h19_9 (ChainAt.cons partP450k19h19_10 (ChainAt.cons partP450k19h19_11 (ChainAt.cons partP450k19h19_12 (chainP450k19h19_13))))) (ChainAt.cons partP450k19h19_67 (ChainAt.cons partP450k19h19_68 (ChainAt.cons partP450k19h19_69 (ChainAt.cons partP450k19h19_70 (chainP450k19h19_71)))))

private theorem partP450k19h19_99 : entry false policyP450k19h19 19 19 244374 230457 5 1979091 125000 250000 = true := by
  decide +kernel

private theorem partP450k19h19_100 : entry false policyP450k19h19 19 19 230457 227359 5 1913257 125000 250000 = true := by
  decide +kernel

private theorem partP450k19h19_101 : entry false policyP450k19h19 19 19 227359 218889 5 1898243 125000 250000 = true := by
  decide +kernel

private theorem partP450k19h19_102 : entry false policyP450k19h19 19 19 218889 215094 5 1856477 125000 250000 = true := by
  decide +kernel

private theorem partP450k19h19_103 : entry false policyP450k19h19 19 19 215094 213518 5 1837407 125000 250000 = true := by
  decide +kernel

private theorem partP450k19h19_105 : entry false policyP450k19h19 19 19 213518 207115 5 1829419 125000 187500 = true := by
  decide +kernel

private theorem partP450k19h19_106 : entry false policyP450k19h19 19 19 207115 203535 5 1796541 125000 187500 = true := by
  decide +kernel

private theorem partP450k19h19_107 : entry false policyP450k19h19 19 19 203535 201201 5 1777849 125000 187500 = true := by
  decide +kernel

private theorem partP450k19h19_108 : entry false policyP450k19h19 19 19 201201 199678 5 1765537 125000 187500 = true := by
  decide +kernel

private theorem partP450k19h19_110 : entry false policyP450k19h19 19 19 199678 194062 5 1757449 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_111 : entry false policyP450k19h19 19 19 194062 185913 5 1727243 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_112 : entry false policyP450k19h19 19 19 185913 180462 5 1682274 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_113 : entry false policyP450k19h19 19 19 180462 172958 5 1651386 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_114 : entry false policyP450k19h19 19 19 172958 162933 5 1607712 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_115 : entry false policyP450k19h19 19 19 162933 149817 5 1547064 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_116 : entry false policyP450k19h19 19 19 149817 131194 5 1463128 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_117 : entry false policyP450k19h19 19 19 131194 107967 5 1332778 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_118 : entry false policyP450k19h19 19 19 107967 80311 5 58289202092 125000 156250 = true := by
  decide +kernel

private theorem partP450k19h19_119 : entry false policyP450k19h19 19 19 80311 49298 5 157711002182 125000 156250 = true := by
  decide +kernel

private theorem chainP450k19h19_120 : ChainAt false policyP450k19h19 19 19 49298 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 49298) < 125000)

private theorem partP450k19h19_121 : entry false policyP450k19h19 19 19 199678 193863 5 1746665 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_122 : entry false policyP450k19h19 19 19 193863 185706 5 1713735 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_123 : entry false policyP450k19h19 19 19 185706 179856 5 1666186 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_124 : entry false policyP450k19h19 19 19 179856 172234 5 1631028 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_125 : entry false policyP450k19h19 19 19 172234 162300 5 1583756 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_126 : entry false policyP450k19h19 19 19 162300 149131 5 1519356 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_127 : entry false policyP450k19h19 19 19 149131 131082 5 1428246 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_128 : entry false policyP450k19h19 19 19 131082 109056 5 1289596 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_129 : entry false policyP450k19h19 19 19 109056 82714 5 1087276 156250 187500 = true := by
  decide +kernel

private theorem partP450k19h19_130 : entry false policyP450k19h19 19 19 82714 51007 5 38408769528 156250 187500 = true := by
  decide +kernel

private theorem chainP450k19h19_131 : ChainAt false policyP450k19h19 19 19 51007 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 51007) < 156250)

private theorem chainP450k19h19_109 : ChainAt false policyP450k19h19 19 19 199678 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP450k19h19_110 (ChainAt.cons partP450k19h19_111 (ChainAt.cons partP450k19h19_112 (ChainAt.cons partP450k19h19_113 (ChainAt.cons partP450k19h19_114 (ChainAt.cons partP450k19h19_115 (ChainAt.cons partP450k19h19_116 (ChainAt.cons partP450k19h19_117 (ChainAt.cons partP450k19h19_118 (ChainAt.cons partP450k19h19_119 (chainP450k19h19_120))))))))))) (ChainAt.cons partP450k19h19_121 (ChainAt.cons partP450k19h19_122 (ChainAt.cons partP450k19h19_123 (ChainAt.cons partP450k19h19_124 (ChainAt.cons partP450k19h19_125 (ChainAt.cons partP450k19h19_126 (ChainAt.cons partP450k19h19_127 (ChainAt.cons partP450k19h19_128 (ChainAt.cons partP450k19h19_129 (ChainAt.cons partP450k19h19_130 (chainP450k19h19_131)))))))))))

private theorem chainP450k19h19_108 : ChainAt false policyP450k19h19 19 19 201201 125000 187500 :=
  ChainAt.cons partP450k19h19_108 (chainP450k19h19_109)

private theorem partP450k19h19_132 : entry false policyP450k19h19 19 19 213518 205894 5 1814197 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_133 : entry false policyP450k19h19 19 19 205894 202038 5 1771019 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_134 : entry false policyP450k19h19 19 19 202038 199351 5 1748663 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_135 : entry false policyP450k19h19 19 19 199351 192530 5 1732865 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_136 : entry false policyP450k19h19 19 19 192530 188596 5 1691911 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_137 : entry false policyP450k19h19 19 19 188596 185702 5 1667699 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_138 : entry false policyP450k19h19 19 19 185702 183847 5 1649591 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_139 : entry false policyP450k19h19 19 19 183847 181156 5 1637848 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_140 : entry false policyP450k19h19 19 19 181156 177849 5 1620614 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_141 : entry false policyP450k19h19 19 19 177849 173345 5 1599102 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_142 : entry false policyP450k19h19 19 19 173345 167692 5 1569180 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_143 : entry false policyP450k19h19 19 19 167692 160795 5 1530522 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_144 : entry false policyP450k19h19 19 19 160795 149891 5 1481520 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_145 : entry false policyP450k19h19 19 19 149891 136378 5 1399256 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_146 : entry false policyP450k19h19 19 19 136378 119701 5 1287014 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_147 : entry false policyP450k19h19 19 19 119701 100132 5 1125548 187500 250000 = true := by
  decide +kernel

private theorem partP450k19h19_148 : entry false policyP450k19h19 19 19 100132 72910 5 872684 187500 250000 = true := by
  decide +kernel

private theorem chainP450k19h19_149 : ChainAt false policyP450k19h19 19 19 72910 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 72910) < 187500)

private theorem chainP450k19h19_135 : ChainAt false policyP450k19h19 19 19 199351 187500 250000 :=
  ChainAt.cons partP450k19h19_135 (ChainAt.cons partP450k19h19_136 (ChainAt.cons partP450k19h19_137 (ChainAt.cons partP450k19h19_138 (ChainAt.cons partP450k19h19_139 (ChainAt.cons partP450k19h19_140 (ChainAt.cons partP450k19h19_141 (ChainAt.cons partP450k19h19_142 (ChainAt.cons partP450k19h19_143 (ChainAt.cons partP450k19h19_144 (ChainAt.cons partP450k19h19_145 (ChainAt.cons partP450k19h19_146 (ChainAt.cons partP450k19h19_147 (ChainAt.cons partP450k19h19_148 (chainP450k19h19_149))))))))))))))

private theorem chainP450k19h19_104 : ChainAt false policyP450k19h19 19 19 213518 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP450k19h19_105 (ChainAt.cons partP450k19h19_106 (ChainAt.cons partP450k19h19_107 (chainP450k19h19_108)))) (ChainAt.cons partP450k19h19_132 (ChainAt.cons partP450k19h19_133 (ChainAt.cons partP450k19h19_134 (chainP450k19h19_135))))

private theorem chainP450k19h19_3 : ChainAt false policyP450k19h19 19 19 244374 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP450k19h19_4 (ChainAt.cons partP450k19h19_5 (ChainAt.cons partP450k19h19_6 (ChainAt.cons partP450k19h19_7 (chainP450k19h19_8))))) (ChainAt.cons partP450k19h19_99 (ChainAt.cons partP450k19h19_100 (ChainAt.cons partP450k19h19_101 (ChainAt.cons partP450k19h19_102 (ChainAt.cons partP450k19h19_103 (chainP450k19h19_104))))))

private theorem partP450k19h19_150 : entry false policyP450k19h19 19 19 254000 232640 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_151 : entry false policyP450k19h19 19 19 232640 221805 5 1909367 250000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_152 : entry false policyP450k19h19 19 19 221805 219403 5 1846225 250000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_154 : entry false policyP450k19h19 19 19 219403 211554 5 1831821 250000 375000 = true := by
  decide +kernel

private theorem partP450k19h19_155 : entry false policyP450k19h19 19 19 211554 208546 5 1783621 250000 375000 = true := by
  decide +kernel

private theorem partP450k19h19_157 : entry false policyP450k19h19 19 19 208546 201581 5 1764659 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_158 : entry false policyP450k19h19 19 19 201581 192034 5 1719619 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_159 : entry false policyP450k19h19 19 19 192034 186128 5 1655021 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_160 : entry false policyP450k19h19 19 19 186128 182095 5 1613174 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_161 : entry false policyP450k19h19 19 19 182095 176815 5 1583666 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_162 : entry false policyP450k19h19 19 19 176815 168478 5 1543770 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_163 : entry false policyP450k19h19 19 19 168478 157474 5 1477446 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_164 : entry false policyP450k19h19 19 19 157474 143883 5 1382260 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_165 : entry false policyP450k19h19 19 19 143883 127261 5 1248054 250000 312500 = true := by
  decide +kernel

private theorem partP450k19h19_166 : entry false policyP450k19h19 19 19 127261 104446 5 1039956 250000 312500 = true := by
  decide +kernel

private theorem chainP450k19h19_167 : ChainAt false policyP450k19h19 19 19 104446 250000 312500 :=
  ChainAt.close (by decide +kernel : min 312500 (Maple.exteriorCost 104446) < 250000)

private theorem chainP450k19h19_161 : ChainAt false policyP450k19h19 19 19 182095 250000 312500 :=
  ChainAt.cons partP450k19h19_161 (ChainAt.cons partP450k19h19_162 (ChainAt.cons partP450k19h19_163 (ChainAt.cons partP450k19h19_164 (ChainAt.cons partP450k19h19_165 (ChainAt.cons partP450k19h19_166 (chainP450k19h19_167))))))

private theorem partP450k19h19_168 : entry false policyP450k19h19 19 19 208546 199928 5 1737865 312500 375000 = true := by
  decide +kernel

private theorem partP450k19h19_169 : entry false policyP450k19h19 19 19 199928 188763 5 1673781 312500 375000 = true := by
  decide +kernel

private theorem partP450k19h19_170 : entry false policyP450k19h19 19 19 188763 179791 5 1584377 312500 375000 = true := by
  decide +kernel

private theorem partP450k19h19_171 : entry false policyP450k19h19 19 19 179791 168935 5 1505946 312500 375000 = true := by
  decide +kernel

private theorem partP450k19h19_172 : entry false policyP450k19h19 19 19 168935 155725 5 1400446 312500 375000 = true := by
  decide +kernel

private theorem partP450k19h19_173 : entry false policyP450k19h19 19 19 155725 138989 5 1248244 312500 375000 = true := by
  decide +kernel

private theorem partP450k19h19_174 : entry false policyP450k19h19 19 19 138989 110769 5 968304 312500 375000 = true := by
  decide +kernel

private theorem chainP450k19h19_175 : ChainAt false policyP450k19h19 19 19 110769 312500 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 110769) < 312500)

private theorem chainP450k19h19_172 : ChainAt false policyP450k19h19 19 19 168935 312500 375000 :=
  ChainAt.cons partP450k19h19_172 (ChainAt.cons partP450k19h19_173 (ChainAt.cons partP450k19h19_174 (chainP450k19h19_175)))

private theorem chainP450k19h19_156 : ChainAt false policyP450k19h19 19 19 208546 250000 375000 :=
  ChainAt.split (mid:=312500) (ChainAt.cons partP450k19h19_157 (ChainAt.cons partP450k19h19_158 (ChainAt.cons partP450k19h19_159 (ChainAt.cons partP450k19h19_160 (chainP450k19h19_161))))) (ChainAt.cons partP450k19h19_168 (ChainAt.cons partP450k19h19_169 (ChainAt.cons partP450k19h19_170 (ChainAt.cons partP450k19h19_171 (chainP450k19h19_172)))))

private theorem partP450k19h19_176 : entry false policyP450k19h19 19 19 219403 206994 5 1790835 375000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_177 : entry false policyP450k19h19 19 19 206994 196122 5 1690097 375000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_178 : entry false policyP450k19h19 19 19 196122 185750 5 1591933 375000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_179 : entry false policyP450k19h19 19 19 185750 176509 5 1486097 375000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_180 : entry false policyP450k19h19 19 19 176509 163293 5 1376808 375000 500000 = true := by
  decide +kernel

private theorem partP450k19h19_181 : entry false policyP450k19h19 19 19 163293 140685 5 1173556 375000 500000 = true := by
  decide +kernel

private theorem chainP450k19h19_182 : ChainAt false policyP450k19h19 19 19 140685 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 140685) < 375000)

private theorem chainP450k19h19_153 : ChainAt false policyP450k19h19 19 19 219403 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP450k19h19_154 (ChainAt.cons partP450k19h19_155 (chainP450k19h19_156))) (ChainAt.cons partP450k19h19_176 (ChainAt.cons partP450k19h19_177 (ChainAt.cons partP450k19h19_178 (ChainAt.cons partP450k19h19_179 (ChainAt.cons partP450k19h19_180 (ChainAt.cons partP450k19h19_181 (chainP450k19h19_182)))))))

private theorem chainP450k19h19_1 : ChainAt false policyP450k19h19 19 19 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP450k19h19_2 (chainP450k19h19_3)) (ChainAt.cons partP450k19h19_150 (ChainAt.cons partP450k19h19_151 (ChainAt.cons partP450k19h19_152 (chainP450k19h19_153))))

private theorem partP450k19h19_183 : entry false policyP450k19h19 19 19 254000 236992 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP450k19h19_184 : entry false policyP450k19h19 19 19 236992 214346 5 1894873 500000 1000000 = true := by
  decide +kernel

private theorem partP450k19h19_185 : entry false policyP450k19h19 19 19 214346 190523 5 1660391 500000 1000000 = true := by
  decide +kernel

private theorem partP450k19h19_186 : entry false policyP450k19h19 19 19 190523 161240 5 1224929 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k19h19_187 : ChainAt false policyP450k19h19 19 19 161240 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 161240) < 500000)

private theorem chainP450k19h19_0 : ChainAt false policyP450k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP450k19h19_1) (ChainAt.cons partP450k19h19_183 (ChainAt.cons partP450k19h19_184 (ChainAt.cons partP450k19h19_185 (ChainAt.cons partP450k19h19_186 (chainP450k19h19_187)))))

private theorem coverP450k19h19 : Covers false policyP450k19h19 19 19 :=
  chainP450k19h19_0

theorem rangeP450k19h19 : Section false 450 474 19 19 :=
  section_of (N:=450) (M:=474) (k:=19) (H:=19) (p:=14372) (u:=101926) (P:=35397) coverP450k19h19 tollP450k19h19 gainP450k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
