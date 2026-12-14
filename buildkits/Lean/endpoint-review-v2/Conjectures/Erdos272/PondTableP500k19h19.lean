module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 537, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k19h19 : Mid.Policy := ⟨500, 537, 37, 19, 13136, 100710, false⟩

private theorem gainP500k19h19 : WorstPoint.Gram.checkGain false 19 36798 500 38 = true := by
  decide +kernel

private theorem tollP500k19h19 : WorstPoint.crestToll policyP500k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k19h19_1 : entry false policyP500k19h19 19 19 254000 247840 5 1999 0 500000 = true := by
  decide +kernel

private theorem partP500k19h19_3 : entry false policyP500k19h19 19 19 247840 233456 5 1996343 0 250000 = true := by
  decide +kernel

private theorem partP500k19h19_4 : entry false policyP500k19h19 19 19 233456 228594 5 1937693 0 250000 = true := by
  decide +kernel

private theorem partP500k19h19_5 : entry false policyP500k19h19 19 19 228594 222053 5 1917463 0 250000 = true := by
  decide +kernel

private theorem partP500k19h19_6 : entry false policyP500k19h19 19 19 222053 219725 5 1889901 0 250000 = true := by
  decide +kernel

private theorem partP500k19h19_7 : entry false policyP500k19h19 19 19 219725 218208 5 1879995 0 250000 = true := by
  decide +kernel

private theorem partP500k19h19_9 : entry false policyP500k19h19 19 19 218208 209015 5 1873511 0 125000 = true := by
  decide +kernel

private theorem partP500k19h19_10 : entry false policyP500k19h19 19 19 209015 204118 5 1833729 0 125000 = true := by
  decide +kernel

private theorem partP500k19h19_11 : entry false policyP500k19h19 19 19 204118 202152 5 1812179 0 125000 = true := by
  decide +kernel

private theorem partP500k19h19_12 : entry false policyP500k19h19 19 19 202152 200438 5 1803455 0 125000 = true := by
  decide +kernel

private theorem partP500k19h19_14 : entry false policyP500k19h19 19 19 200438 190902 5 1795815 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_15 : entry false policyP500k19h19 19 19 190902 182500 5 1752695 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_16 : entry false policyP500k19h19 19 19 182500 176751 5 1713803 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_17 : entry false policyP500k19h19 19 19 176751 172403 5 1686673 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_18 : entry false policyP500k19h19 19 19 172403 169083 5 1665859 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_19 : entry false policyP500k19h19 19 19 169083 166949 5 1649791 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_20 : entry false policyP500k19h19 19 19 166949 164120 5 1639377 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_21 : entry false policyP500k19h19 19 19 164120 162613 5 1625471 0 62500 = true := by
  decide +kernel

private theorem partP500k19h19_23 : entry false policyP500k19h19 19 19 162613 156784 5 1618015 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_24 : entry false policyP500k19h19 19 19 156784 152009 5 1588841 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_25 : entry false policyP500k19h19 19 19 152009 145919 5 373025937558 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_26 : entry false policyP500k19h19 19 19 145919 137432 5 394365927338 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_27 : entry false policyP500k19h19 19 19 137432 125684 5 424445912318 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_28 : entry false policyP500k19h19 19 19 125684 110209 5 466759889836 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_29 : entry false policyP500k19h19 19 19 110209 88264 5 523773856682 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_30 : entry false policyP500k19h19 19 19 88264 59880 5 607329800700 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_31 : entry false policyP500k19h19 19 19 59880 26045 5 720715704530 0 31250 = true := by
  decide +kernel

private theorem partP500k19h19_32 : entry false policyP500k19h19 19 19 26045 0 3 650540 0 31250 = true := by
  decide +kernel

private theorem chainP500k19h19_27 : ChainAt false policyP500k19h19 19 19 137432 0 31250 :=
  ChainAt.cons partP500k19h19_27 (ChainAt.cons partP500k19h19_28 (ChainAt.cons partP500k19h19_29 (ChainAt.cons partP500k19h19_30 (ChainAt.cons partP500k19h19_31 (ChainAt.endAt partP500k19h19_32)))))

private theorem partP500k19h19_33 : entry false policyP500k19h19 19 19 162613 155332 5 1602335 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_34 : entry false policyP500k19h19 19 19 155332 149788 5 1563903 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_35 : entry false policyP500k19h19 19 19 149788 142362 5 267741801704 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_36 : entry false policyP500k19h19 19 19 142362 132329 5 293539786416 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_37 : entry false policyP500k19h19 19 19 132329 118701 5 328865764272 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_38 : entry false policyP500k19h19 19 19 118701 99926 5 377755730994 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_39 : entry false policyP500k19h19 19 19 99926 75548 5 446939677504 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_40 : entry false policyP500k19h19 19 19 75548 46641 5 540265588924 31250 62500 = true := by
  decide +kernel

private theorem partP500k19h19_41 : entry false policyP500k19h19 19 19 46641 13174 5 656777431498 31250 62500 = true := by
  decide +kernel

private theorem chainP500k19h19_42 : ChainAt false policyP500k19h19 19 19 13174 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13174) < 31250)

private theorem chainP500k19h19_37 : ChainAt false policyP500k19h19 19 19 132329 31250 62500 :=
  ChainAt.cons partP500k19h19_37 (ChainAt.cons partP500k19h19_38 (ChainAt.cons partP500k19h19_39 (ChainAt.cons partP500k19h19_40 (ChainAt.cons partP500k19h19_41 (chainP500k19h19_42)))))

private theorem chainP500k19h19_22 : ChainAt false policyP500k19h19 19 19 162613 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP500k19h19_23 (ChainAt.cons partP500k19h19_24 (ChainAt.cons partP500k19h19_25 (ChainAt.cons partP500k19h19_26 (chainP500k19h19_27))))) (ChainAt.cons partP500k19h19_33 (ChainAt.cons partP500k19h19_34 (ChainAt.cons partP500k19h19_35 (ChainAt.cons partP500k19h19_36 (chainP500k19h19_37)))))

private theorem partP500k19h19_43 : entry false policyP500k19h19 19 19 200438 189318 5 1780043 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_44 : entry false policyP500k19h19 19 19 189318 179117 5 1725217 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_45 : entry false policyP500k19h19 19 19 179117 171067 5 1673211 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_46 : entry false policyP500k19h19 19 19 171067 164968 5 1630901 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_47 : entry false policyP500k19h19 19 19 164968 160194 5 1598033 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_48 : entry false policyP500k19h19 19 19 160194 157103 5 1571781 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_49 : entry false policyP500k19h19 19 19 157103 154638 5 1554527 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_50 : entry false policyP500k19h19 19 19 154638 152575 5 1540617 62500 125000 = true := by
  decide +kernel

private theorem partP500k19h19_52 : entry false policyP500k19h19 19 19 152575 146017 5 146505675370 62500 93750 = true := by
  decide +kernel

private theorem partP500k19h19_53 : entry false policyP500k19h19 19 19 146017 137069 5 168903659748 62500 93750 = true := by
  decide +kernel

private theorem partP500k19h19_54 : entry false policyP500k19h19 19 19 137069 124215 5 199817637000 62500 93750 = true := by
  decide +kernel

private theorem partP500k19h19_55 : entry false policyP500k19h19 19 19 124215 107089 5 244965600960 62500 93750 = true := by
  decide +kernel

private theorem partP500k19h19_56 : entry false policyP500k19h19 19 19 107089 85264 5 306563545188 62500 93750 = true := by
  decide +kernel

private theorem partP500k19h19_57 : entry false policyP500k19h19 19 19 85264 59346 5 387663455666 62500 93750 = true := by
  decide +kernel

private theorem partP500k19h19_58 : entry false policyP500k19h19 19 19 59346 29742 5 488215300242 62500 93750 = true := by
  decide +kernel

private theorem chainP500k19h19_59 : ChainAt false policyP500k19h19 19 19 29742 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 29742) < 62500)

private theorem chainP500k19h19_56 : ChainAt false policyP500k19h19 19 19 107089 62500 93750 :=
  ChainAt.cons partP500k19h19_56 (ChainAt.cons partP500k19h19_57 (ChainAt.cons partP500k19h19_58 (chainP500k19h19_59)))

private theorem partP500k19h19_60 : entry false policyP500k19h19 19 19 152575 144342 5 1506411 93750 125000 = true := by
  decide +kernel

private theorem partP500k19h19_61 : entry false policyP500k19h19 19 19 144342 134023 5 63955519240 93750 125000 = true := by
  decide +kernel

private theorem partP500k19h19_62 : entry false policyP500k19h19 19 19 134023 120006 5 99309487436 93750 125000 = true := by
  decide +kernel

private theorem partP500k19h19_63 : entry false policyP500k19h19 19 19 120006 102345 5 148215438554 93750 125000 = true := by
  decide +kernel

private theorem partP500k19h19_64 : entry false policyP500k19h19 19 19 102345 80300 5 211377364438 93750 125000 = true := by
  decide +kernel

private theorem partP500k19h19_65 : entry false policyP500k19h19 19 19 80300 54746 5 292853240308 93750 125000 = true := by
  decide +kernel

private theorem partP500k19h19_66 : entry false policyP500k19h19 19 19 54746 22577 5 593864 93750 125000 = true := by
  decide +kernel

private theorem chainP500k19h19_67 : ChainAt false policyP500k19h19 19 19 22577 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 22577) < 93750)

private theorem chainP500k19h19_64 : ChainAt false policyP500k19h19 19 19 102345 93750 125000 :=
  ChainAt.cons partP500k19h19_64 (ChainAt.cons partP500k19h19_65 (ChainAt.cons partP500k19h19_66 (chainP500k19h19_67)))

private theorem chainP500k19h19_51 : ChainAt false policyP500k19h19 19 19 152575 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP500k19h19_52 (ChainAt.cons partP500k19h19_53 (ChainAt.cons partP500k19h19_54 (ChainAt.cons partP500k19h19_55 (chainP500k19h19_56))))) (ChainAt.cons partP500k19h19_60 (ChainAt.cons partP500k19h19_61 (ChainAt.cons partP500k19h19_62 (ChainAt.cons partP500k19h19_63 (chainP500k19h19_64)))))

private theorem chainP500k19h19_13 : ChainAt false policyP500k19h19 19 19 200438 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP500k19h19_14 (ChainAt.cons partP500k19h19_15 (ChainAt.cons partP500k19h19_16 (ChainAt.cons partP500k19h19_17 (ChainAt.cons partP500k19h19_18 (ChainAt.cons partP500k19h19_19 (ChainAt.cons partP500k19h19_20 (ChainAt.cons partP500k19h19_21 (chainP500k19h19_22))))))))) (ChainAt.cons partP500k19h19_43 (ChainAt.cons partP500k19h19_44 (ChainAt.cons partP500k19h19_45 (ChainAt.cons partP500k19h19_46 (ChainAt.cons partP500k19h19_47 (ChainAt.cons partP500k19h19_48 (ChainAt.cons partP500k19h19_49 (ChainAt.cons partP500k19h19_50 (chainP500k19h19_51)))))))))

private theorem partP500k19h19_68 : entry false policyP500k19h19 19 19 218208 205319 5 1853073 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_69 : entry false policyP500k19h19 19 19 205319 199272 5 1787191 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_70 : entry false policyP500k19h19 19 19 199272 191220 5 1755285 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_71 : entry false policyP500k19h19 19 19 191220 186068 5 1711717 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_72 : entry false policyP500k19h19 19 19 186068 183639 5 1683143 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_73 : entry false policyP500k19h19 19 19 183639 179920 5 1669471 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_74 : entry false policyP500k19h19 19 19 179920 177905 5 1648279 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_75 : entry false policyP500k19h19 19 19 177905 175635 5 1636661 125000 250000 = true := by
  decide +kernel

private theorem partP500k19h19_77 : entry false policyP500k19h19 19 19 175635 167173 5 1623453 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_78 : entry false policyP500k19h19 19 19 167173 160924 5 1573057 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_79 : entry false policyP500k19h19 19 19 160924 156268 5 1534565 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_80 : entry false policyP500k19h19 19 19 156268 152790 5 1505117 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_81 : entry false policyP500k19h19 19 19 152790 148604 5 1482659 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_82 : entry false policyP500k19h19 19 19 148604 143655 5 1455071 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_83 : entry false policyP500k19h19 19 19 143655 138600 5 1421612 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_84 : entry false policyP500k19h19 19 19 138600 131982 5 1386416 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_85 : entry false policyP500k19h19 19 19 131982 124021 5 1338612 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_86 : entry false policyP500k19h19 19 19 124021 113771 5 23829301980 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_87 : entry false policyP500k19h19 19 19 113771 101203 5 59611254204 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_88 : entry false policyP500k19h19 19 19 101203 86669 5 104269184950 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_89 : entry false policyP500k19h19 19 19 86669 68596 5 925228 125000 187500 = true := by
  decide +kernel

private theorem partP500k19h19_90 : entry false policyP500k19h19 19 19 68596 40510 5 224538879584 125000 187500 = true := by
  decide +kernel

private theorem chainP500k19h19_91 : ChainAt false policyP500k19h19 19 19 40510 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 40510) < 125000)

private theorem chainP500k19h19_86 : ChainAt false policyP500k19h19 19 19 124021 125000 187500 :=
  ChainAt.cons partP500k19h19_86 (ChainAt.cons partP500k19h19_87 (ChainAt.cons partP500k19h19_88 (ChainAt.cons partP500k19h19_89 (ChainAt.cons partP500k19h19_90 (chainP500k19h19_91)))))

private theorem partP500k19h19_92 : entry false policyP500k19h19 19 19 175635 165380 5 1584487 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_93 : entry false policyP500k19h19 19 19 165380 155247 5 1514333 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_94 : entry false policyP500k19h19 19 19 155247 146429 5 1440463 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_95 : entry false policyP500k19h19 19 19 146429 139494 5 1371713 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_96 : entry false policyP500k19h19 19 19 139494 133261 5 1314094 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_97 : entry false policyP500k19h19 19 19 133261 125591 5 1259092 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_98 : entry false policyP500k19h19 19 19 125591 116030 5 1186278 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_99 : entry false policyP500k19h19 19 19 116030 104507 5 1085058 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_100 : entry false policyP500k19h19 19 19 104507 88219 5 939230 187500 250000 = true := by
  decide +kernel

private theorem partP500k19h19_101 : entry false policyP500k19h19 19 19 88219 59006 5 608318 187500 250000 = true := by
  decide +kernel

private theorem chainP500k19h19_102 : ChainAt false policyP500k19h19 19 19 59006 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 59006) < 187500)

private theorem chainP500k19h19_101 : ChainAt false policyP500k19h19 19 19 88219 187500 250000 :=
  ChainAt.cons partP500k19h19_101 (chainP500k19h19_102)

private theorem chainP500k19h19_76 : ChainAt false policyP500k19h19 19 19 175635 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP500k19h19_77 (ChainAt.cons partP500k19h19_78 (ChainAt.cons partP500k19h19_79 (ChainAt.cons partP500k19h19_80 (ChainAt.cons partP500k19h19_81 (ChainAt.cons partP500k19h19_82 (ChainAt.cons partP500k19h19_83 (ChainAt.cons partP500k19h19_84 (ChainAt.cons partP500k19h19_85 (chainP500k19h19_86)))))))))) (ChainAt.cons partP500k19h19_92 (ChainAt.cons partP500k19h19_93 (ChainAt.cons partP500k19h19_94 (ChainAt.cons partP500k19h19_95 (ChainAt.cons partP500k19h19_96 (ChainAt.cons partP500k19h19_97 (ChainAt.cons partP500k19h19_98 (ChainAt.cons partP500k19h19_99 (ChainAt.cons partP500k19h19_100 (chainP500k19h19_101))))))))))

private theorem chainP500k19h19_72 : ChainAt false policyP500k19h19 19 19 186068 125000 250000 :=
  ChainAt.cons partP500k19h19_72 (ChainAt.cons partP500k19h19_73 (ChainAt.cons partP500k19h19_74 (ChainAt.cons partP500k19h19_75 (chainP500k19h19_76))))

private theorem chainP500k19h19_8 : ChainAt false policyP500k19h19 19 19 218208 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP500k19h19_9 (ChainAt.cons partP500k19h19_10 (ChainAt.cons partP500k19h19_11 (ChainAt.cons partP500k19h19_12 (chainP500k19h19_13))))) (ChainAt.cons partP500k19h19_68 (ChainAt.cons partP500k19h19_69 (ChainAt.cons partP500k19h19_70 (ChainAt.cons partP500k19h19_71 (chainP500k19h19_72)))))

private theorem partP500k19h19_103 : entry false policyP500k19h19 19 19 247840 222122 5 1993437 250000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_104 : entry false policyP500k19h19 19 19 222122 210126 5 1848115 250000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_105 : entry false policyP500k19h19 19 19 210126 205961 4 1774653 250000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_106 : entry false policyP500k19h19 19 19 205961 198761 5 1748133 250000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_107 : entry false policyP500k19h19 19 19 198761 195509 5 1700901 250000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_108 : entry false policyP500k19h19 19 19 195509 193644 5 1678945 250000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_110 : entry false policyP500k19h19 19 19 193644 184253 5 1666167 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_111 : entry false policyP500k19h19 19 19 184253 175741 5 1599555 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_112 : entry false policyP500k19h19 19 19 175741 165394 5 1535465 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_113 : entry false policyP500k19h19 19 19 165394 155980 5 1451735 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_114 : entry false policyP500k19h19 19 19 155980 148419 5 1368529 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_115 : entry false policyP500k19h19 19 19 148419 141261 5 1295385 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_116 : entry false policyP500k19h19 19 19 141261 134310 5 1219269 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_117 : entry false policyP500k19h19 19 19 134310 126598 5 1136634 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_118 : entry false policyP500k19h19 19 19 126598 113298 5 1029946 250000 375000 = true := by
  decide +kernel

private theorem partP500k19h19_119 : entry false policyP500k19h19 19 19 113298 88838 5 755536 250000 375000 = true := by
  decide +kernel

private theorem chainP500k19h19_120 : ChainAt false policyP500k19h19 19 19 88838 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 88838) < 250000)

private theorem chainP500k19h19_113 : ChainAt false policyP500k19h19 19 19 165394 250000 375000 :=
  ChainAt.cons partP500k19h19_113 (ChainAt.cons partP500k19h19_114 (ChainAt.cons partP500k19h19_115 (ChainAt.cons partP500k19h19_116 (ChainAt.cons partP500k19h19_117 (ChainAt.cons partP500k19h19_118 (ChainAt.cons partP500k19h19_119 (chainP500k19h19_120)))))))

private theorem partP500k19h19_121 : entry false policyP500k19h19 19 19 193644 172635 5 1567901 375000 500000 = true := by
  decide +kernel

private theorem partP500k19h19_122 : entry false policyP500k19h19 19 19 172635 150840 5 1324791 375000 500000 = true := by
  decide +kernel

private theorem chainP500k19h19_123 : ChainAt false policyP500k19h19 19 19 150840 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 150840) < 375000)

private theorem chainP500k19h19_109 : ChainAt false policyP500k19h19 19 19 193644 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP500k19h19_110 (ChainAt.cons partP500k19h19_111 (ChainAt.cons partP500k19h19_112 (chainP500k19h19_113)))) (ChainAt.cons partP500k19h19_121 (ChainAt.cons partP500k19h19_122 (chainP500k19h19_123)))

private theorem chainP500k19h19_2 : ChainAt false policyP500k19h19 19 19 247840 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP500k19h19_3 (ChainAt.cons partP500k19h19_4 (ChainAt.cons partP500k19h19_5 (ChainAt.cons partP500k19h19_6 (ChainAt.cons partP500k19h19_7 (chainP500k19h19_8)))))) (ChainAt.cons partP500k19h19_103 (ChainAt.cons partP500k19h19_104 (ChainAt.cons partP500k19h19_105 (ChainAt.cons partP500k19h19_106 (ChainAt.cons partP500k19h19_107 (ChainAt.cons partP500k19h19_108 (chainP500k19h19_109)))))))

private theorem partP500k19h19_124 : entry false policyP500k19h19 19 19 254000 227503 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP500k19h19_125 : entry false policyP500k19h19 19 19 227503 198951 5 1805031 500000 1000000 = true := by
  decide +kernel

private theorem partP500k19h19_126 : entry false policyP500k19h19 19 19 198951 163269 5 1433039 500000 1000000 = true := by
  decide +kernel

private theorem chainP500k19h19_127 : ChainAt false policyP500k19h19 19 19 163269 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163269) < 500000)

private theorem chainP500k19h19_0 : ChainAt false policyP500k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP500k19h19_1 (chainP500k19h19_2)) (ChainAt.cons partP500k19h19_124 (ChainAt.cons partP500k19h19_125 (ChainAt.cons partP500k19h19_126 (chainP500k19h19_127))))

private theorem coverP500k19h19 : Covers false policyP500k19h19 19 19 :=
  chainP500k19h19_0

theorem rangeP500k19h19 : Section false 500 537 19 19 :=
  section_of (N:=500) (M:=537) (k:=19) (H:=19) (p:=13136) (u:=100710) (P:=36798) coverP500k19h19 tollP500k19h19 gainP500k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
