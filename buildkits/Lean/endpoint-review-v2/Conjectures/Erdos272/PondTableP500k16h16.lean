module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 518, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k16h16 : Mid.Policy := ⟨500, 518, 37, 16, 11359, 98808, false⟩

private theorem gainP500k16h16 : WorstPoint.Gram.checkGain false 16 31739 500 19 = true := by
  decide +kernel

private theorem tollP500k16h16 : WorstPoint.crestToll policyP500k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k16h16_1 : entry false policyP500k16h16 16 16 254000 233945 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP500k16h16_2 : entry false policyP500k16h16 16 16 233945 226862 3 1939717 0 500000 = true := by
  decide +kernel

private theorem partP500k16h16_3 : entry false policyP500k16h16 16 16 226862 222948 4 1910203 0 500000 = true := by
  decide +kernel

private theorem partP500k16h16_4 : entry false policyP500k16h16 16 16 222948 220600 4 1893697 0 500000 = true := by
  decide +kernel

private theorem partP500k16h16_6 : entry false policyP500k16h16 16 16 220600 204834 4 1883725 0 250000 = true := by
  decide +kernel

private theorem partP500k16h16_7 : entry false policyP500k16h16 16 16 204834 197284 4 1815345 0 250000 = true := by
  decide +kernel

private theorem partP500k16h16_8 : entry false policyP500k16h16 16 16 197284 191831 4 1781669 0 250000 = true := by
  decide +kernel

private theorem partP500k16h16_9 : entry false policyP500k16h16 16 16 191831 188726 4 1756943 0 250000 = true := by
  decide +kernel

private theorem partP500k16h16_10 : entry false policyP500k16h16 16 16 188726 187052 4 1742707 0 250000 = true := by
  decide +kernel

private theorem partP500k16h16_12 : entry false policyP500k16h16 16 16 187052 174116 4 1734983 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_13 : entry false policyP500k16h16 16 16 174116 162843 4 1674091 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_14 : entry false policyP500k16h16 16 16 162843 155057 4 1619155 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_15 : entry false policyP500k16h16 16 16 155057 148010 4 1580093 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_16 : entry false policyP500k16h16 16 16 148010 142243 4 1543885 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_17 : entry false policyP500k16h16 16 16 142243 137979 4 1513607 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_18 : entry false policyP500k16h16 16 16 137979 135328 4 1490823 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_19 : entry false policyP500k16h16 16 16 135328 133055 4 1476481 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_20 : entry false policyP500k16h16 16 16 133055 131448 4 1464071 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_21 : entry false policyP500k16h16 16 16 131448 129859 4 1455233 0 125000 = true := by
  decide +kernel

private theorem partP500k16h16_23 : entry false policyP500k16h16 16 16 129859 119189 4 1446441 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_24 : entry false policyP500k16h16 16 16 119189 108511 4 1385953 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_25 : entry false policyP500k16h16 16 16 108511 100028 4 1322643 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_26 : entry false policyP500k16h16 16 16 100028 94122 5 1270091 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_27 : entry false policyP500k16h16 16 16 94122 88934 5 1232175 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_28 : entry false policyP500k16h16 16 16 88934 84320 5 1197875 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_29 : entry false policyP500k16h16 16 16 84320 80993 5 1166519 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_30 : entry false policyP500k16h16 16 16 80993 78597 5 1143373 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_31 : entry false policyP500k16h16 16 16 78597 76718 5 1126409 0 62500 = true := by
  decide +kernel

private theorem partP500k16h16_33 : entry false policyP500k16h16 16 16 76718 72675 5 1112923 0 31250 = true := by
  decide +kernel

private theorem partP500k16h16_34 : entry false policyP500k16h16 16 16 72675 69707 5 1083335 0 31250 = true := by
  decide +kernel

private theorem partP500k16h16_35 : entry false policyP500k16h16 16 16 69707 67395 5 1061085 0 31250 = true := by
  decide +kernel

private theorem partP500k16h16_37 : entry false policyP500k16h16 16 16 67395 62993 4 773767817188 0 15625 = true := by
  decide +kernel

private theorem partP500k16h16_38 : entry false policyP500k16h16 16 16 62993 56267 4 792465801402 0 15625 = true := by
  decide +kernel

private theorem partP500k16h16_39 : entry false policyP500k16h16 16 16 56267 45939 4 821397775224 0 15625 = true := by
  decide +kernel

private theorem partP500k16h16_40 : entry false policyP500k16h16 16 16 45939 30143 4 866731729066 0 15625 = true := by
  decide +kernel

private theorem partP500k16h16_41 : entry false policyP500k16h16 16 16 30143 5277 4 938363637832 0 15625 = true := by
  decide +kernel

private theorem partP500k16h16_42 : entry false policyP500k16h16 16 16 5277 0 2 295572 0 15625 = true := by
  decide +kernel

private theorem chainP500k16h16_41 : ChainAt false policyP500k16h16 16 16 30143 0 15625 :=
  ChainAt.cons partP500k16h16_41 (ChainAt.endAt partP500k16h16_42)

private theorem partP500k16h16_43 : entry false policyP500k16h16 16 16 67395 64547 5 1013133 15625 31250 = true := by
  decide +kernel

private theorem partP500k16h16_44 : entry false policyP500k16h16 16 16 64547 60281 4 725949715472 15625 31250 = true := by
  decide +kernel

private theorem partP500k16h16_45 : entry false policyP500k16h16 16 16 60281 53876 4 744007697030 15625 31250 = true := by
  decide +kernel

private theorem partP500k16h16_46 : entry false policyP500k16h16 16 16 53876 44245 4 771447666762 15625 31250 = true := by
  decide +kernel

private theorem partP500k16h16_47 : entry false policyP500k16h16 16 16 44245 29633 4 813493613874 15625 31250 = true := by
  decide +kernel

private theorem partP500k16h16_48 : entry false policyP500k16h16 16 16 29633 6982 4 879213507160 15625 31250 = true := by
  decide +kernel

private theorem chainP500k16h16_49 : ChainAt false policyP500k16h16 16 16 6982 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 6982) < 15625)

private theorem chainP500k16h16_47 : ChainAt false policyP500k16h16 16 16 44245 15625 31250 :=
  ChainAt.cons partP500k16h16_47 (ChainAt.cons partP500k16h16_48 (chainP500k16h16_49))

private theorem chainP500k16h16_36 : ChainAt false policyP500k16h16 16 16 67395 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP500k16h16_37 (ChainAt.cons partP500k16h16_38 (ChainAt.cons partP500k16h16_39 (ChainAt.cons partP500k16h16_40 (chainP500k16h16_41))))) (ChainAt.cons partP500k16h16_43 (ChainAt.cons partP500k16h16_44 (ChainAt.cons partP500k16h16_45 (ChainAt.cons partP500k16h16_46 (chainP500k16h16_47)))))

private theorem partP500k16h16_50 : entry false policyP500k16h16 16 16 76718 70783 5 1058155 31250 62500 = true := by
  decide +kernel

private theorem partP500k16h16_51 : entry false policyP500k16h16 16 16 70783 66608 5 1009009 31250 62500 = true := by
  decide +kernel

private theorem partP500k16h16_52 : entry false policyP500k16h16 16 16 66608 63623 5 972839 31250 62500 = true := by
  decide +kernel

private theorem partP500k16h16_53 : entry false policyP500k16h16 16 16 63623 61535 5 946065 31250 62500 = true := by
  decide +kernel

private theorem partP500k16h16_54 : entry false policyP500k16h16 16 16 61535 60082 5 926843 31250 62500 = true := by
  decide +kernel

private theorem partP500k16h16_56 : entry false policyP500k16h16 16 16 60082 54216 4 685237598442 31250 46875 = true := by
  decide +kernel

private theorem partP500k16h16_57 : entry false policyP500k16h16 16 16 54216 45419 4 710123565888 31250 46875 = true := by
  decide +kernel

private theorem partP500k16h16_58 : entry false policyP500k16h16 16 16 45419 32108 4 748077508838 31250 46875 = true := by
  decide +kernel

private theorem partP500k16h16_59 : entry false policyP500k16h16 16 16 32108 11872 4 807049391882 31250 46875 = true := by
  decide +kernel

private theorem chainP500k16h16_60 : ChainAt false policyP500k16h16 16 16 11872 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 11872) < 31250)

private theorem chainP500k16h16_58 : ChainAt false policyP500k16h16 16 16 45419 31250 46875 :=
  ChainAt.cons partP500k16h16_58 (ChainAt.cons partP500k16h16_59 (chainP500k16h16_60))

private theorem partP500k16h16_61 : entry false policyP500k16h16 16 16 60082 55479 5 579207449384 46875 62500 = true := by
  decide +kernel

private theorem partP500k16h16_62 : entry false policyP500k16h16 16 16 55479 48723 5 598061418928 46875 62500 = true := by
  decide +kernel

private theorem partP500k16h16_63 : entry false policyP500k16h16 16 16 48723 38686 4 674111415790 46875 62500 = true := by
  decide +kernel

private theorem partP500k16h16_64 : entry false policyP500k16h16 16 16 38686 23493 4 717613319120 46875 62500 = true := by
  decide +kernel

private theorem partP500k16h16_65 : entry false policyP500k16h16 16 16 23493 0 3 838041035164 46875 62500 = true := by
  decide +kernel

private theorem chainP500k16h16_63 : ChainAt false policyP500k16h16 16 16 48723 46875 62500 :=
  ChainAt.cons partP500k16h16_63 (ChainAt.cons partP500k16h16_64 (ChainAt.endAt partP500k16h16_65))

private theorem chainP500k16h16_55 : ChainAt false policyP500k16h16 16 16 60082 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP500k16h16_56 (ChainAt.cons partP500k16h16_57 (chainP500k16h16_58))) (ChainAt.cons partP500k16h16_61 (ChainAt.cons partP500k16h16_62 (chainP500k16h16_63)))

private theorem chainP500k16h16_32 : ChainAt false policyP500k16h16 16 16 76718 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP500k16h16_33 (ChainAt.cons partP500k16h16_34 (ChainAt.cons partP500k16h16_35 (chainP500k16h16_36)))) (ChainAt.cons partP500k16h16_50 (ChainAt.cons partP500k16h16_51 (ChainAt.cons partP500k16h16_52 (ChainAt.cons partP500k16h16_53 (ChainAt.cons partP500k16h16_54 (chainP500k16h16_55))))))

private theorem chainP500k16h16_27 : ChainAt false policyP500k16h16 16 16 94122 0 62500 :=
  ChainAt.cons partP500k16h16_27 (ChainAt.cons partP500k16h16_28 (ChainAt.cons partP500k16h16_29 (ChainAt.cons partP500k16h16_30 (ChainAt.cons partP500k16h16_31 (chainP500k16h16_32)))))

private theorem partP500k16h16_66 : entry false policyP500k16h16 16 16 129859 112807 4 1392289 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_67 : entry false policyP500k16h16 16 16 112807 100670 4 1279149 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_68 : entry false policyP500k16h16 16 16 100670 92090 5 1191297 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_69 : entry false policyP500k16h16 16 16 92090 84529 5 1124519 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_70 : entry false policyP500k16h16 16 16 84529 78600 5 1061715 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_71 : entry false policyP500k16h16 16 16 78600 74097 5 1009335 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_72 : entry false policyP500k16h16 16 16 74097 70489 5 967365 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_73 : entry false policyP500k16h16 16 16 70489 67930 5 932155 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_74 : entry false policyP500k16h16 16 16 67930 66069 5 906213 62500 125000 = true := by
  decide +kernel

private theorem partP500k16h16_76 : entry false policyP500k16h16 16 16 66069 61574 5 886791 62500 93750 = true := by
  decide +kernel

private theorem partP500k16h16_77 : entry false policyP500k16h16 16 16 61574 58266 5 837681 62500 93750 = true := by
  decide +kernel

private theorem partP500k16h16_78 : entry false policyP500k16h16 16 16 58266 56010 5 799241 62500 93750 = true := by
  decide +kernel

private theorem partP500k16h16_80 : entry false policyP500k16h16 16 16 56010 49813 5 537415309120 62500 78125 = true := by
  decide +kernel

private theorem partP500k16h16_81 : entry false policyP500k16h16 16 16 49813 40718 5 562841251976 62500 78125 = true := by
  decide +kernel

private theorem partP500k16h16_82 : entry false policyP500k16h16 16 16 40718 26874 5 538796 62500 78125 = true := by
  decide +kernel

private theorem chainP500k16h16_83 : ChainAt false policyP500k16h16 16 16 26874 62500 78125 :=
  ChainAt.close (by decide +kernel : min 78125 (Maple.exteriorCost 26874) < 62500)

private theorem partP500k16h16_84 : entry false policyP500k16h16 16 16 56010 50514 5 479367184284 78125 93750 = true := by
  decide +kernel

private theorem partP500k16h16_85 : entry false policyP500k16h16 16 16 50514 42286 5 501711118634 78125 93750 = true := by
  decide +kernel

private theorem partP500k16h16_86 : entry false policyP500k16h16 16 16 42286 27214 5 535646972560 78125 93750 = true := by
  decide +kernel

private theorem chainP500k16h16_87 : ChainAt false policyP500k16h16 16 16 27214 78125 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 27214) < 78125)

private theorem chainP500k16h16_79 : ChainAt false policyP500k16h16 16 16 56010 62500 93750 :=
  ChainAt.split (mid:=78125) (ChainAt.cons partP500k16h16_80 (ChainAt.cons partP500k16h16_81 (ChainAt.cons partP500k16h16_82 (chainP500k16h16_83)))) (ChainAt.cons partP500k16h16_84 (ChainAt.cons partP500k16h16_85 (ChainAt.cons partP500k16h16_86 (chainP500k16h16_87))))

private theorem partP500k16h16_88 : entry false policyP500k16h16 16 16 66069 59512 5 777533 93750 125000 = true := by
  decide +kernel

private theorem partP500k16h16_89 : entry false policyP500k16h16 16 16 59512 54440 5 679687 93750 125000 = true := by
  decide +kernel

private theorem partP500k16h16_90 : entry false policyP500k16h16 16 16 54440 49108 5 587719 93750 125000 = true := by
  decide +kernel

private theorem partP500k16h16_91 : entry false policyP500k16h16 16 16 49108 38029 5 449600908342 93750 125000 = true := by
  decide +kernel

private theorem chainP500k16h16_92 : ChainAt false policyP500k16h16 16 16 38029 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 38029) < 93750)

private theorem chainP500k16h16_75 : ChainAt false policyP500k16h16 16 16 66069 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP500k16h16_76 (ChainAt.cons partP500k16h16_77 (ChainAt.cons partP500k16h16_78 (chainP500k16h16_79)))) (ChainAt.cons partP500k16h16_88 (ChainAt.cons partP500k16h16_89 (ChainAt.cons partP500k16h16_90 (ChainAt.cons partP500k16h16_91 (chainP500k16h16_92)))))

private theorem chainP500k16h16_70 : ChainAt false policyP500k16h16 16 16 84529 62500 125000 :=
  ChainAt.cons partP500k16h16_70 (ChainAt.cons partP500k16h16_71 (ChainAt.cons partP500k16h16_72 (ChainAt.cons partP500k16h16_73 (ChainAt.cons partP500k16h16_74 (chainP500k16h16_75)))))

private theorem chainP500k16h16_22 : ChainAt false policyP500k16h16 16 16 129859 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP500k16h16_23 (ChainAt.cons partP500k16h16_24 (ChainAt.cons partP500k16h16_25 (ChainAt.cons partP500k16h16_26 (chainP500k16h16_27))))) (ChainAt.cons partP500k16h16_66 (ChainAt.cons partP500k16h16_67 (ChainAt.cons partP500k16h16_68 (ChainAt.cons partP500k16h16_69 (chainP500k16h16_70)))))

private theorem chainP500k16h16_13 : ChainAt false policyP500k16h16 16 16 174116 0 125000 :=
  ChainAt.cons partP500k16h16_13 (ChainAt.cons partP500k16h16_14 (ChainAt.cons partP500k16h16_15 (ChainAt.cons partP500k16h16_16 (ChainAt.cons partP500k16h16_17 (ChainAt.cons partP500k16h16_18 (ChainAt.cons partP500k16h16_19 (ChainAt.cons partP500k16h16_20 (ChainAt.cons partP500k16h16_21 (chainP500k16h16_22)))))))))

private theorem partP500k16h16_93 : entry false policyP500k16h16 16 16 187052 169456 4 1688645 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_94 : entry false policyP500k16h16 16 16 169456 154041 4 1586841 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_95 : entry false policyP500k16h16 16 16 154041 140700 4 1490783 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_96 : entry false policyP500k16h16 16 16 140700 124961 4 1401169 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_97 : entry false policyP500k16h16 16 16 124961 112771 4 1285475 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_98 : entry false policyP500k16h16 16 16 112771 104047 4 1186043 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_99 : entry false policyP500k16h16 16 16 104047 97047 4 1107793 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_100 : entry false policyP500k16h16 16 16 97047 89787 5 1039383 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_101 : entry false policyP500k16h16 16 16 89787 81959 5 961467 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_102 : entry false policyP500k16h16 16 16 81959 72919 5 866429 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_103 : entry false policyP500k16h16 16 16 72919 62763 5 733755 125000 250000 = true := by
  decide +kernel

private theorem partP500k16h16_104 : entry false policyP500k16h16 16 16 62763 50309 5 513281 125000 250000 = true := by
  decide +kernel

private theorem chainP500k16h16_105 : ChainAt false policyP500k16h16 16 16 50309 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 50309) < 125000)

private theorem chainP500k16h16_94 : ChainAt false policyP500k16h16 16 16 169456 125000 250000 :=
  ChainAt.cons partP500k16h16_94 (ChainAt.cons partP500k16h16_95 (ChainAt.cons partP500k16h16_96 (ChainAt.cons partP500k16h16_97 (ChainAt.cons partP500k16h16_98 (ChainAt.cons partP500k16h16_99 (ChainAt.cons partP500k16h16_100 (ChainAt.cons partP500k16h16_101 (ChainAt.cons partP500k16h16_102 (ChainAt.cons partP500k16h16_103 (ChainAt.cons partP500k16h16_104 (chainP500k16h16_105)))))))))))

private theorem chainP500k16h16_11 : ChainAt false policyP500k16h16 16 16 187052 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP500k16h16_12 (chainP500k16h16_13)) (ChainAt.cons partP500k16h16_93 (chainP500k16h16_94))

private theorem partP500k16h16_106 : entry false policyP500k16h16 16 16 220600 194365 4 1839019 250000 500000 = true := by
  decide +kernel

private theorem partP500k16h16_107 : entry false policyP500k16h16 16 16 194365 179333 4 1671123 250000 500000 = true := by
  decide +kernel

private theorem partP500k16h16_108 : entry false policyP500k16h16 16 16 179333 162313 4 1562985 250000 500000 = true := by
  decide +kernel

private theorem partP500k16h16_109 : entry false policyP500k16h16 16 16 162313 138696 4 1425333 250000 500000 = true := by
  decide +kernel

private theorem partP500k16h16_110 : entry false policyP500k16h16 16 16 138696 113770 4 1189937 250000 500000 = true := by
  decide +kernel

private theorem partP500k16h16_111 : entry false policyP500k16h16 16 16 113770 82662 5 770181 250000 500000 = true := by
  decide +kernel

private theorem chainP500k16h16_112 : ChainAt false policyP500k16h16 16 16 82662 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 82662) < 250000)

private theorem chainP500k16h16_5 : ChainAt false policyP500k16h16 16 16 220600 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP500k16h16_6 (ChainAt.cons partP500k16h16_7 (ChainAt.cons partP500k16h16_8 (ChainAt.cons partP500k16h16_9 (ChainAt.cons partP500k16h16_10 (chainP500k16h16_11)))))) (ChainAt.cons partP500k16h16_106 (ChainAt.cons partP500k16h16_107 (ChainAt.cons partP500k16h16_108 (ChainAt.cons partP500k16h16_109 (ChainAt.cons partP500k16h16_110 (ChainAt.cons partP500k16h16_111 (chainP500k16h16_112)))))))

private theorem partP500k16h16_113 : entry false policyP500k16h16 16 16 254000 211903 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP500k16h16_114 : entry false policyP500k16h16 16 16 211903 162573 4 1629861 500000 1000000 = true := by
  decide +kernel

private theorem chainP500k16h16_115 : ChainAt false policyP500k16h16 16 16 162573 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 162573) < 500000)

private theorem chainP500k16h16_0 : ChainAt false policyP500k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP500k16h16_1 (ChainAt.cons partP500k16h16_2 (ChainAt.cons partP500k16h16_3 (ChainAt.cons partP500k16h16_4 (chainP500k16h16_5))))) (ChainAt.cons partP500k16h16_113 (ChainAt.cons partP500k16h16_114 (chainP500k16h16_115)))

private theorem coverP500k16h16 : Covers false policyP500k16h16 16 16 :=
  chainP500k16h16_0

theorem rangeP500k16h16 : Section false 500 518 16 16 :=
  section_of (N:=500) (M:=518) (k:=16) (H:=16) (p:=11359) (u:=98808) (P:=31739) coverP500k16h16 tollP500k16h16 gainP500k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
