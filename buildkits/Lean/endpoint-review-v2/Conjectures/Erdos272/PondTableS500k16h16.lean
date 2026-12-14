module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k16h16 : Mid.Policy := ⟨500, 537, 37, 16, 12239, 101719, false⟩

private theorem gainS500k16h16 : WorstPoint.Gram.checkGain true 16 38965 500 38 = true := by
  decide +kernel

private theorem tollS500k16h16 : WorstPoint.crestToll policyS500k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k16h16_1 : entry true policyS500k16h16 16 16 254000 237706 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k16h16_2 : entry true policyS500k16h16 16 16 237706 233548 4 1955207 0 500000 = true := by
  decide +kernel

private theorem partS500k16h16_3 : entry true policyS500k16h16 16 16 233548 231754 4 1938075 0 500000 = true := by
  decide +kernel

private theorem partS500k16h16_4 : entry true policyS500k16h16 16 16 231754 227852 4 1930635 0 500000 = true := by
  decide +kernel

private theorem partS500k16h16_5 : entry true policyS500k16h16 16 16 227852 226066 4 1914355 0 500000 = true := by
  decide +kernel

private theorem partS500k16h16_7 : entry true policyS500k16h16 16 16 226066 211510 4 1906857 0 250000 = true := by
  decide +kernel

private theorem partS500k16h16_8 : entry true policyS500k16h16 16 16 211510 204213 4 1844611 0 250000 = true := by
  decide +kernel

private theorem partS500k16h16_9 : entry true policyS500k16h16 16 16 204213 200868 4 1812599 0 250000 = true := by
  decide +kernel

private theorem partS500k16h16_10 : entry true policyS500k16h16 16 16 200868 197123 4 1797733 0 250000 = true := by
  decide +kernel

private theorem partS500k16h16_11 : entry true policyS500k16h16 16 16 197123 195400 4 1780943 0 250000 = true := by
  decide +kernel

private theorem partS500k16h16_13 : entry true policyS500k16h16 16 16 195400 182964 4 1773165 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_14 : entry true policyS500k16h16 16 16 182964 173964 4 1715973 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_15 : entry true policyS500k16h16 16 16 173964 166849 4 1673361 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_16 : entry true policyS500k16h16 16 16 166849 161158 4 1638889 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_17 : entry true policyS500k16h16 16 16 161158 156868 4 1610781 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_18 : entry true policyS500k16h16 16 16 156868 154035 4 1589265 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_19 : entry true policyS500k16h16 16 16 154035 151898 4 1574893 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_20 : entry true policyS500k16h16 16 16 151898 150195 4 1563965 0 125000 = true := by
  decide +kernel

private theorem partS500k16h16_22 : entry true policyS500k16h16 16 16 150195 140260 4 1555201 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_23 : entry true policyS500k16h16 16 16 140260 132590 4 1503055 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_24 : entry true policyS500k16h16 16 16 132590 127489 4 1461519 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_25 : entry true policyS500k16h16 16 16 127489 123769 4 1433227 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_26 : entry true policyS500k16h16 16 16 123769 119580 4 1412235 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_27 : entry true policyS500k16h16 16 16 119580 114487 5 1388215 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_28 : entry true policyS500k16h16 16 16 114487 109052 5 1358439 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_29 : entry true policyS500k16h16 16 16 109052 104703 5 1325923 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_30 : entry true policyS500k16h16 16 16 104703 100997 5 1299315 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_31 : entry true policyS500k16h16 16 16 100997 97715 5 1276203 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_32 : entry true policyS500k16h16 16 16 97715 95004 5 1255377 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_33 : entry true policyS500k16h16 16 16 95004 92878 5 1237911 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_34 : entry true policyS500k16h16 16 16 92878 91309 5 1224037 0 62500 = true := by
  decide +kernel

private theorem partS500k16h16_36 : entry true policyS500k16h16 16 16 91309 87875 5 1213697 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_37 : entry true policyS500k16h16 16 16 87875 85170 5 1190751 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_38 : entry true policyS500k16h16 16 16 85170 82052 5 636985809340 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_39 : entry true policyS500k16h16 16 16 82052 77300 5 649311800100 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_40 : entry true policyS500k16h16 16 16 77300 70468 5 668245785360 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_41 : entry true policyS500k16h16 16 16 70468 60733 5 695785762618 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_42 : entry true policyS500k16h16 16 16 60733 47361 5 735703726466 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_43 : entry true policyS500k16h16 16 16 47361 28900 5 791923667426 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_44 : entry true policyS500k16h16 16 16 28900 1398 4 685002 0 31250 = true := by
  decide +kernel

private theorem partS500k16h16_45 : entry true policyS500k16h16 16 16 1398 0 2 154560 0 31250 = true := by
  decide +kernel

private theorem chainS500k16h16_41 : ChainAt true policyS500k16h16 16 16 70468 0 31250 :=
  ChainAt.cons partS500k16h16_41 (ChainAt.cons partS500k16h16_42 (ChainAt.cons partS500k16h16_43 (ChainAt.cons partS500k16h16_44 (ChainAt.endAt partS500k16h16_45))))

private theorem partS500k16h16_46 : entry true policyS500k16h16 16 16 91309 85969 5 1169705 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_47 : entry true policyS500k16h16 16 16 85969 81934 5 1130239 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_48 : entry true policyS500k16h16 16 16 81934 78759 5 532835632250 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_49 : entry true policyS500k16h16 16 16 78759 74297 5 545259619760 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_50 : entry true policyS500k16h16 16 16 74297 68112 5 562849601254 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_51 : entry true policyS500k16h16 16 16 68112 59858 5 587489573520 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_52 : entry true policyS500k16h16 16 16 59858 48584 5 620853531938 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_53 : entry true policyS500k16h16 16 16 48584 33511 5 667361463730 31250 62500 = true := by
  decide +kernel

private theorem partS500k16h16_54 : entry true policyS500k16h16 16 16 33511 10499 5 606094 31250 62500 = true := by
  decide +kernel

private theorem chainS500k16h16_55 : ChainAt true policyS500k16h16 16 16 10499 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 10499) < 31250)

private theorem chainS500k16h16_51 : ChainAt true policyS500k16h16 16 16 68112 31250 62500 :=
  ChainAt.cons partS500k16h16_51 (ChainAt.cons partS500k16h16_52 (ChainAt.cons partS500k16h16_53 (ChainAt.cons partS500k16h16_54 (chainS500k16h16_55))))

private theorem chainS500k16h16_35 : ChainAt true policyS500k16h16 16 16 91309 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS500k16h16_36 (ChainAt.cons partS500k16h16_37 (ChainAt.cons partS500k16h16_38 (ChainAt.cons partS500k16h16_39 (ChainAt.cons partS500k16h16_40 (chainS500k16h16_41)))))) (ChainAt.cons partS500k16h16_46 (ChainAt.cons partS500k16h16_47 (ChainAt.cons partS500k16h16_48 (ChainAt.cons partS500k16h16_49 (ChainAt.cons partS500k16h16_50 (chainS500k16h16_51))))))

private theorem chainS500k16h16_27 : ChainAt true policyS500k16h16 16 16 119580 0 62500 :=
  ChainAt.cons partS500k16h16_27 (ChainAt.cons partS500k16h16_28 (ChainAt.cons partS500k16h16_29 (ChainAt.cons partS500k16h16_30 (ChainAt.cons partS500k16h16_31 (ChainAt.cons partS500k16h16_32 (ChainAt.cons partS500k16h16_33 (ChainAt.cons partS500k16h16_34 (chainS500k16h16_35))))))))

private theorem partS500k16h16_56 : entry true policyS500k16h16 16 16 150195 136226 4 1515189 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_57 : entry true policyS500k16h16 16 16 136226 123805 4 1432017 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_58 : entry true policyS500k16h16 16 16 123805 114515 5 1353319 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_59 : entry true policyS500k16h16 16 16 114515 106952 5 1290977 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_60 : entry true policyS500k16h16 16 16 106952 100203 5 1237637 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_61 : entry true policyS500k16h16 16 16 100203 94464 5 1187769 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_62 : entry true policyS500k16h16 16 16 94464 90097 5 1143437 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_63 : entry true policyS500k16h16 16 16 90097 86381 5 1108357 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_64 : entry true policyS500k16h16 16 16 86381 83658 5 1077483 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_65 : entry true policyS500k16h16 16 16 83658 81940 5 1054205 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_66 : entry true policyS500k16h16 16 16 81940 80257 5 1039213 62500 125000 = true := by
  decide +kernel

private theorem partS500k16h16_68 : entry true policyS500k16h16 16 16 80257 76200 5 1024283 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_69 : entry true policyS500k16h16 16 16 76200 73041 5 439617426836 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_70 : entry true policyS500k16h16 16 16 73041 68735 5 451919409132 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_71 : entry true policyS500k16h16 16 16 68735 63063 5 468809383274 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_72 : entry true policyS500k16h16 16 16 63063 55606 5 491273345588 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_73 : entry true policyS500k16h16 16 16 55606 45745 5 521193287842 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_74 : entry true policyS500k16h16 16 16 45745 30683 5 627540 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_75 : entry true policyS500k16h16 16 16 30683 0 5 624656835608 62500 93750 = true := by
  decide +kernel

private theorem partS500k16h16_76 : entry true policyS500k16h16 16 16 80257 74510 5 947001 93750 125000 = true := by
  decide +kernel

private theorem partS500k16h16_77 : entry true policyS500k16h16 16 16 74510 70694 5 883383 93750 125000 = true := by
  decide +kernel

private theorem partS500k16h16_78 : entry true policyS500k16h16 16 16 70694 67502 5 346613184296 93750 125000 = true := by
  decide +kernel

private theorem partS500k16h16_79 : entry true policyS500k16h16 16 16 67502 63286 5 358985155794 93750 125000 = true := by
  decide +kernel

private theorem partS500k16h16_80 : entry true policyS500k16h16 16 16 63286 57509 5 738150 93750 125000 = true := by
  decide +kernel

private theorem partS500k16h16_81 : entry true policyS500k16h16 16 16 57509 48130 5 645602 93750 125000 = true := by
  decide +kernel

private theorem partS500k16h16_82 : entry true policyS500k16h16 16 16 48130 28014 5 435732863256 93750 125000 = true := by
  decide +kernel

private theorem chainS500k16h16_83 : ChainAt true policyS500k16h16 16 16 28014 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28014) < 93750)

private theorem chainS500k16h16_67 : ChainAt true policyS500k16h16 16 16 80257 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partS500k16h16_68 (ChainAt.cons partS500k16h16_69 (ChainAt.cons partS500k16h16_70 (ChainAt.cons partS500k16h16_71 (ChainAt.cons partS500k16h16_72 (ChainAt.cons partS500k16h16_73 (ChainAt.cons partS500k16h16_74 (ChainAt.endAt partS500k16h16_75)))))))) (ChainAt.cons partS500k16h16_76 (ChainAt.cons partS500k16h16_77 (ChainAt.cons partS500k16h16_78 (ChainAt.cons partS500k16h16_79 (ChainAt.cons partS500k16h16_80 (ChainAt.cons partS500k16h16_81 (ChainAt.cons partS500k16h16_82 (chainS500k16h16_83))))))))

private theorem chainS500k16h16_61 : ChainAt true policyS500k16h16 16 16 100203 62500 125000 :=
  ChainAt.cons partS500k16h16_61 (ChainAt.cons partS500k16h16_62 (ChainAt.cons partS500k16h16_63 (ChainAt.cons partS500k16h16_64 (ChainAt.cons partS500k16h16_65 (ChainAt.cons partS500k16h16_66 (chainS500k16h16_67))))))

private theorem chainS500k16h16_21 : ChainAt true policyS500k16h16 16 16 150195 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k16h16_22 (ChainAt.cons partS500k16h16_23 (ChainAt.cons partS500k16h16_24 (ChainAt.cons partS500k16h16_25 (ChainAt.cons partS500k16h16_26 (chainS500k16h16_27)))))) (ChainAt.cons partS500k16h16_56 (ChainAt.cons partS500k16h16_57 (ChainAt.cons partS500k16h16_58 (ChainAt.cons partS500k16h16_59 (ChainAt.cons partS500k16h16_60 (chainS500k16h16_61))))))

private theorem chainS500k16h16_13 : ChainAt true policyS500k16h16 16 16 195400 0 125000 :=
  ChainAt.cons partS500k16h16_13 (ChainAt.cons partS500k16h16_14 (ChainAt.cons partS500k16h16_15 (ChainAt.cons partS500k16h16_16 (ChainAt.cons partS500k16h16_17 (ChainAt.cons partS500k16h16_18 (ChainAt.cons partS500k16h16_19 (ChainAt.cons partS500k16h16_20 (chainS500k16h16_21))))))))

private theorem partS500k16h16_84 : entry true policyS500k16h16 16 16 195400 178278 4 1734495 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_85 : entry true policyS500k16h16 16 16 178278 164526 4 1638819 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_86 : entry true policyS500k16h16 16 16 164526 154720 4 1556891 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_87 : entry true policyS500k16h16 16 16 154720 146950 4 1495171 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_88 : entry true policyS500k16h16 16 16 146950 135394 4 1443993 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_89 : entry true policyS500k16h16 16 16 135394 126084 4 1363517 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_90 : entry true policyS500k16h16 16 16 126084 119543 4 1294157 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_91 : entry true policyS500k16h16 16 16 119543 115508 4 1242519 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_92 : entry true policyS500k16h16 16 16 115508 112040 5 1209271 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_93 : entry true policyS500k16h16 16 16 112040 108564 5 1179739 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_94 : entry true policyS500k16h16 16 16 108564 105228 5 1149163 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_95 : entry true policyS500k16h16 16 16 105228 101540 5 1118801 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_96 : entry true policyS500k16h16 16 16 101540 97499 5 1083941 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_97 : entry true policyS500k16h16 16 16 97499 93405 5 1043979 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_98 : entry true policyS500k16h16 16 16 93405 88766 5 1001313 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_99 : entry true policyS500k16h16 16 16 88766 84300 5 949809 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_100 : entry true policyS500k16h16 16 16 84300 79977 5 896329 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_101 : entry true policyS500k16h16 16 16 79977 75171 5 839923 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_102 : entry true policyS500k16h16 16 16 75171 70402 5 770013 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_103 : entry true policyS500k16h16 16 16 70402 65522 5 689665 125000 250000 = true := by
  decide +kernel

private theorem partS500k16h16_104 : entry true policyS500k16h16 16 16 65522 57179 5 253412841358 125000 250000 = true := by
  decide +kernel

private theorem chainS500k16h16_105 : ChainAt true policyS500k16h16 16 16 57179 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 57179) < 125000)

private theorem chainS500k16h16_98 : ChainAt true policyS500k16h16 16 16 93405 125000 250000 :=
  ChainAt.cons partS500k16h16_98 (ChainAt.cons partS500k16h16_99 (ChainAt.cons partS500k16h16_100 (ChainAt.cons partS500k16h16_101 (ChainAt.cons partS500k16h16_102 (ChainAt.cons partS500k16h16_103 (ChainAt.cons partS500k16h16_104 (chainS500k16h16_105)))))))

private theorem chainS500k16h16_84 : ChainAt true policyS500k16h16 16 16 195400 125000 250000 :=
  ChainAt.cons partS500k16h16_84 (ChainAt.cons partS500k16h16_85 (ChainAt.cons partS500k16h16_86 (ChainAt.cons partS500k16h16_87 (ChainAt.cons partS500k16h16_88 (ChainAt.cons partS500k16h16_89 (ChainAt.cons partS500k16h16_90 (ChainAt.cons partS500k16h16_91 (ChainAt.cons partS500k16h16_92 (ChainAt.cons partS500k16h16_93 (ChainAt.cons partS500k16h16_94 (ChainAt.cons partS500k16h16_95 (ChainAt.cons partS500k16h16_96 (ChainAt.cons partS500k16h16_97 (chainS500k16h16_98))))))))))))))

private theorem chainS500k16h16_12 : ChainAt true policyS500k16h16 16 16 195400 0 250000 :=
  ChainAt.split (mid:=125000) (chainS500k16h16_13) (chainS500k16h16_84)

private theorem partS500k16h16_106 : entry true policyS500k16h16 16 16 226066 200706 4 1871405 250000 500000 = true := by
  decide +kernel

private theorem partS500k16h16_107 : entry true policyS500k16h16 16 16 200706 186722 4 1713843 250000 500000 = true := by
  decide +kernel

private theorem partS500k16h16_108 : entry true policyS500k16h16 16 16 186722 179399 4 1617455 250000 500000 = true := by
  decide +kernel

private theorem partS500k16h16_109 : entry true policyS500k16h16 16 16 179399 166268 4 1563483 250000 500000 = true := by
  decide +kernel

private theorem partS500k16h16_110 : entry true policyS500k16h16 16 16 166268 147410 4 1459093 250000 500000 = true := by
  decide +kernel

private theorem partS500k16h16_111 : entry true policyS500k16h16 16 16 147410 128702 4 1285105 250000 500000 = true := by
  decide +kernel

private theorem partS500k16h16_112 : entry true policyS500k16h16 16 16 128702 108169 5 1061089 250000 500000 = true := by
  decide +kernel

private theorem chainS500k16h16_113 : ChainAt true policyS500k16h16 16 16 108169 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108169) < 250000)

private theorem chainS500k16h16_112 : ChainAt true policyS500k16h16 16 16 128702 250000 500000 :=
  ChainAt.cons partS500k16h16_112 (chainS500k16h16_113)

private theorem chainS500k16h16_6 : ChainAt true policyS500k16h16 16 16 226066 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k16h16_7 (ChainAt.cons partS500k16h16_8 (ChainAt.cons partS500k16h16_9 (ChainAt.cons partS500k16h16_10 (ChainAt.cons partS500k16h16_11 (chainS500k16h16_12)))))) (ChainAt.cons partS500k16h16_106 (ChainAt.cons partS500k16h16_107 (ChainAt.cons partS500k16h16_108 (ChainAt.cons partS500k16h16_109 (ChainAt.cons partS500k16h16_110 (ChainAt.cons partS500k16h16_111 (chainS500k16h16_112)))))))

private theorem partS500k16h16_114 : entry true policyS500k16h16 16 16 254000 216466 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k16h16_115 : entry true policyS500k16h16 16 16 216466 173229 4 1685779 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k16h16_116 : ChainAt true policyS500k16h16 16 16 173229 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 173229) < 500000)

private theorem chainS500k16h16_0 : ChainAt true policyS500k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k16h16_1 (ChainAt.cons partS500k16h16_2 (ChainAt.cons partS500k16h16_3 (ChainAt.cons partS500k16h16_4 (ChainAt.cons partS500k16h16_5 (chainS500k16h16_6)))))) (ChainAt.cons partS500k16h16_114 (ChainAt.cons partS500k16h16_115 (chainS500k16h16_116)))

private theorem coverS500k16h16 : Covers true policyS500k16h16 16 16 :=
  chainS500k16h16_0

theorem rangeS500k16h16 : Section true 500 537 16 16 :=
  section_of (N:=500) (M:=537) (k:=16) (H:=16) (p:=12239) (u:=101719) (P:=38965) coverS500k16h16 tollS500k16h16 gainS500k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
