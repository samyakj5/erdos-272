module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 576, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k17h17 : Mid.Policy := ⟨575, 576, 8, 5, 10055, 99370, false⟩

private theorem gainP575k17h17 : WorstPoint.Gram.checkGain false 17 36005 575 2 = true := by
  decide +kernel

private theorem tollP575k17h17 : WorstPoint.crestToll policyP575k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k17h17_0 : entry false policyP575k17h17 17 17 254000 164668 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_1 : entry false policyP575k17h17 17 17 164668 141479 4 1626685 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_2 : entry false policyP575k17h17 17 17 141479 129403 4 1508059 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_3 : entry false policyP575k17h17 17 17 129403 122737 4 1442417 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_4 : entry false policyP575k17h17 17 17 122737 113685 4 1404865 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_5 : entry false policyP575k17h17 17 17 113685 106233 4 1352201 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_6 : entry false policyP575k17h17 17 17 106233 101207 4 1307249 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_7 : entry false policyP575k17h17 17 17 101207 97935 4 1276033 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_8 : entry false policyP575k17h17 17 17 97935 95890 4 1255295 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_9 : entry false policyP575k17h17 17 17 95890 94436 4 1242157 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_10 : entry false policyP575k17h17 17 17 94436 93488 4 1232729 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_11 : entry false policyP575k17h17 17 17 93488 92922 4 1226545 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_12 : entry false policyP575k17h17 17 17 92922 92476 4 1222837 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_13 : entry false policyP575k17h17 17 17 92476 92194 4 1219907 0 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_15 : entry false policyP575k17h17 17 17 92194 86548 4 1218051 0 102752 = true := by
  decide +kernel

private theorem partP575k17h17_16 : entry false policyP575k17h17 17 17 86548 83498 4 1180273 0 102752 = true := by
  decide +kernel

private theorem partP575k17h17_17 : entry false policyP575k17h17 17 17 83498 81982 4 1159353 0 102752 = true := by
  decide +kernel

private theorem partP575k17h17_18 : entry false policyP575k17h17 17 17 81982 81169 4 1148811 0 102752 = true := by
  decide +kernel

private theorem partP575k17h17_19 : entry false policyP575k17h17 17 17 81169 80818 4 1143119 0 102752 = true := by
  decide +kernel

private theorem partP575k17h17_21 : entry false policyP575k17h17 17 17 80818 77793 4 1140653 0 51376 = true := by
  decide +kernel

private theorem partP575k17h17_22 : entry false policyP575k17h17 17 17 77793 76117 4 1119167 0 51376 = true := by
  decide +kernel

private theorem partP575k17h17_23 : entry false policyP575k17h17 17 17 76117 75250 4 1107085 0 51376 = true := by
  decide +kernel

private theorem partP575k17h17_24 : entry false policyP575k17h17 17 17 75250 74810 4 1100781 0 51376 = true := by
  decide +kernel

private theorem partP575k17h17_25 : entry false policyP575k17h17 17 17 74810 74587 4 1097569 0 51376 = true := by
  decide +kernel

private theorem partP575k17h17_27 : entry false policyP575k17h17 17 17 74587 72916 4 1095937 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_28 : entry false policyP575k17h17 17 17 72916 72077 4 1083631 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_29 : entry false policyP575k17h17 17 17 72077 71413 4 776025853422 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_30 : entry false policyP575k17h17 17 17 71413 70456 4 778837851276 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_31 : entry false policyP575k17h17 17 17 70456 69049 4 782897848148 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_32 : entry false policyP575k17h17 17 17 69049 66924 4 788883843480 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_33 : entry false policyP575k17h17 17 17 66924 63808 4 797957836254 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_34 : entry false policyP575k17h17 17 17 63808 59148 4 811345825264 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_35 : entry false policyP575k17h17 17 17 59148 52308 4 831549807874 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_36 : entry false policyP575k17h17 17 17 52308 42018 4 861613779960 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_37 : entry false policyP575k17h17 17 17 42018 26329 4 907809731250 0 25688 = true := by
  decide +kernel

private theorem partP575k17h17_38 : entry false policyP575k17h17 17 17 26329 0 4 652560 0 25688 = true := by
  decide +kernel

private theorem chainP575k17h17_27 : ChainAt false policyP575k17h17 17 17 74587 0 25688 :=
  ChainAt.cons partP575k17h17_27 (ChainAt.cons partP575k17h17_28 (ChainAt.cons partP575k17h17_29 (ChainAt.cons partP575k17h17_30 (ChainAt.cons partP575k17h17_31 (ChainAt.cons partP575k17h17_32 (ChainAt.cons partP575k17h17_33 (ChainAt.cons partP575k17h17_34 (ChainAt.cons partP575k17h17_35 (ChainAt.cons partP575k17h17_36 (ChainAt.cons partP575k17h17_37 (ChainAt.endAt partP575k17h17_38)))))))))))

private theorem partP575k17h17_39 : entry false policyP575k17h17 17 17 74587 73453 4 1050141 25688 51376 = true := by
  decide +kernel

private theorem partP575k17h17_40 : entry false policyP575k17h17 17 17 73453 72840 4 1040983 25688 51376 = true := by
  decide +kernel

private theorem partP575k17h17_41 : entry false policyP575k17h17 17 17 72840 72549 4 1035997 25688 51376 = true := by
  decide +kernel

private theorem partP575k17h17_43 : entry false policyP575k17h17 17 17 72549 71087 4 675985709604 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_44 : entry false policyP575k17h17 17 17 71087 68904 4 682079703674 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_45 : entry false policyP575k17h17 17 17 68904 65639 4 691215694574 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_46 : entry false policyP575k17h17 17 17 65639 60828 4 704963680370 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_47 : entry false policyP575k17h17 17 17 60828 53580 4 725403658004 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_48 : entry false policyP575k17h17 17 17 53580 42646 4 756625620470 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_49 : entry false policyP575k17h17 17 17 42646 25656 4 804753552078 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_50 : entry false policyP575k17h17 17 17 25656 0 4 510552 25688 38532 = true := by
  decide +kernel

private theorem partP575k17h17_51 : entry false policyP575k17h17 17 17 72549 71654 4 1007111 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_52 : entry false policyP575k17h17 17 17 71654 70811 4 631119630468 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_53 : entry false policyP575k17h17 17 17 70811 69570 4 634611626590 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_54 : entry false policyP575k17h17 17 17 69570 67758 4 639763620782 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_55 : entry false policyP575k17h17 17 17 67758 65017 4 647311612086 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_56 : entry false policyP575k17h17 17 17 65017 61002 4 658787598404 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_57 : entry false policyP575k17h17 17 17 61002 54946 4 675723577098 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_58 : entry false policyP575k17h17 17 17 54946 45784 4 701557541616 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_59 : entry false policyP575k17h17 17 17 45784 31711 4 741339477830 38532 51376 = true := by
  decide +kernel

private theorem partP575k17h17_60 : entry false policyP575k17h17 17 17 31711 9159 4 533410 38532 51376 = true := by
  decide +kernel

private theorem chainP575k17h17_61 : ChainAt false policyP575k17h17 17 17 9159 38532 51376 :=
  ChainAt.close (by decide +kernel : min 51376 (Maple.exteriorCost 9159) < 38532)

private theorem chainP575k17h17_42 : ChainAt false policyP575k17h17 17 17 72549 25688 51376 :=
  ChainAt.split (mid:=38532) (ChainAt.cons partP575k17h17_43 (ChainAt.cons partP575k17h17_44 (ChainAt.cons partP575k17h17_45 (ChainAt.cons partP575k17h17_46 (ChainAt.cons partP575k17h17_47 (ChainAt.cons partP575k17h17_48 (ChainAt.cons partP575k17h17_49 (ChainAt.endAt partP575k17h17_50)))))))) (ChainAt.cons partP575k17h17_51 (ChainAt.cons partP575k17h17_52 (ChainAt.cons partP575k17h17_53 (ChainAt.cons partP575k17h17_54 (ChainAt.cons partP575k17h17_55 (ChainAt.cons partP575k17h17_56 (ChainAt.cons partP575k17h17_57 (ChainAt.cons partP575k17h17_58 (ChainAt.cons partP575k17h17_59 (ChainAt.cons partP575k17h17_60 (chainP575k17h17_61)))))))))))

private theorem chainP575k17h17_39 : ChainAt false policyP575k17h17 17 17 74587 25688 51376 :=
  ChainAt.cons partP575k17h17_39 (ChainAt.cons partP575k17h17_40 (ChainAt.cons partP575k17h17_41 (chainP575k17h17_42)))

private theorem chainP575k17h17_26 : ChainAt false policyP575k17h17 17 17 74587 0 51376 :=
  ChainAt.split (mid:=25688) (chainP575k17h17_27) (chainP575k17h17_39)

private theorem partP575k17h17_62 : entry false policyP575k17h17 17 17 80818 78677 4 1051059 51376 102752 = true := by
  decide +kernel

private theorem partP575k17h17_63 : entry false policyP575k17h17 17 17 78677 77474 4 1032753 51376 102752 = true := by
  decide +kernel

private theorem partP575k17h17_64 : entry false policyP575k17h17 17 17 77474 76842 4 1022307 51376 102752 = true := by
  decide +kernel

private theorem partP575k17h17_65 : entry false policyP575k17h17 17 17 76842 76495 4 1016771 51376 102752 = true := by
  decide +kernel

private theorem partP575k17h17_67 : entry false policyP575k17h17 17 17 76495 74796 4 1013717 51376 77064 = true := by
  decide +kernel

private theorem partP575k17h17_68 : entry false policyP575k17h17 17 17 74796 73844 4 998613 51376 77064 = true := by
  decide +kernel

private theorem partP575k17h17_69 : entry false policyP575k17h17 17 17 73844 73295 4 990037 51376 77064 = true := by
  decide +kernel

private theorem partP575k17h17_70 : entry false policyP575k17h17 17 17 73295 73023 4 985053 51376 77064 = true := by
  decide +kernel

private theorem partP575k17h17_72 : entry false policyP575k17h17 17 17 73023 71988 4 982573 51376 64220 = true := by
  decide +kernel

private theorem partP575k17h17_73 : entry false policyP575k17h17 17 17 71988 71369 4 973073 51376 64220 = true := by
  decide +kernel

private theorem partP575k17h17_74 : entry false policyP575k17h17 17 17 71369 71050 4 967341 51376 64220 = true := by
  decide +kernel

private theorem partP575k17h17_76 : entry false policyP575k17h17 17 17 71050 69298 4 585297549668 51376 57798 = true := by
  decide +kernel

private theorem partP575k17h17_77 : entry false policyP575k17h17 17 17 69298 66667 4 592519540398 51376 57798 = true := by
  decide +kernel

private theorem partP575k17h17_78 : entry false policyP575k17h17 17 17 66667 62721 4 603415525902 51376 57798 = true := by
  decide +kernel

private theorem partP575k17h17_79 : entry false policyP575k17h17 17 17 62721 56718 4 619875502724 51376 57798 = true := by
  decide +kernel

private theorem partP575k17h17_80 : entry false policyP575k17h17 17 17 56718 47576 4 645189463516 51376 57798 = true := by
  decide +kernel

private theorem partP575k17h17_81 : entry false policyP575k17h17 17 17 47576 33343 4 684407391306 51376 57798 = true := by
  decide +kernel

private theorem partP575k17h17_82 : entry false policyP575k17h17 17 17 33343 9860 4 747181218186 51376 57798 = true := by
  decide +kernel

private theorem chainP575k17h17_83 : ChainAt false policyP575k17h17 17 17 9860 51376 57798 :=
  ChainAt.close (by decide +kernel : min 57798 (Maple.exteriorCost 9860) < 51376)

private theorem chainP575k17h17_82 : ChainAt false policyP575k17h17 17 17 33343 51376 57798 :=
  ChainAt.cons partP575k17h17_82 (chainP575k17h17_83)

private theorem partP575k17h17_84 : entry false policyP575k17h17 17 17 71050 69778 4 561247509678 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_85 : entry false policyP575k17h17 17 17 69778 67886 4 566469502536 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_86 : entry false policyP575k17h17 17 17 67886 65042 4 574261491586 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_87 : entry false policyP575k17h17 17 17 65042 60765 4 586035474330 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_88 : entry false policyP575k17h17 17 17 60765 54218 4 603879446324 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_89 : entry false policyP575k17h17 17 17 54218 44163 4 631521397516 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_90 : entry false policyP575k17h17 17 17 44163 28264 4 674783301418 57798 64220 = true := by
  decide +kernel

private theorem partP575k17h17_91 : entry false policyP575k17h17 17 17 28264 0 4 745346921044 57798 64220 = true := by
  decide +kernel

private theorem chainP575k17h17_90 : ChainAt false policyP575k17h17 17 17 44163 57798 64220 :=
  ChainAt.cons partP575k17h17_90 (ChainAt.endAt partP575k17h17_91)

private theorem chainP575k17h17_75 : ChainAt false policyP575k17h17 17 17 71050 51376 64220 :=
  ChainAt.split (mid:=57798) (ChainAt.cons partP575k17h17_76 (ChainAt.cons partP575k17h17_77 (ChainAt.cons partP575k17h17_78 (ChainAt.cons partP575k17h17_79 (ChainAt.cons partP575k17h17_80 (ChainAt.cons partP575k17h17_81 (chainP575k17h17_82))))))) (ChainAt.cons partP575k17h17_84 (ChainAt.cons partP575k17h17_85 (ChainAt.cons partP575k17h17_86 (ChainAt.cons partP575k17h17_87 (ChainAt.cons partP575k17h17_88 (ChainAt.cons partP575k17h17_89 (chainP575k17h17_90)))))))

private theorem partP575k17h17_92 : entry false policyP575k17h17 17 17 73023 71964 4 951161 64220 77064 = true := by
  decide +kernel

private theorem partP575k17h17_93 : entry false policyP575k17h17 17 17 71964 71340 4 940755 64220 77064 = true := by
  decide +kernel

private theorem partP575k17h17_94 : entry false policyP575k17h17 17 17 71340 71003 4 934559 64220 77064 = true := by
  decide +kernel

private theorem partP575k17h17_95 : entry false policyP575k17h17 17 17 71003 70783 4 931193 64220 77064 = true := by
  decide +kernel

private theorem partP575k17h17_97 : entry false policyP575k17h17 17 17 70783 69828 4 538357467342 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_98 : entry false policyP575k17h17 17 17 69828 68403 4 542265461606 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_99 : entry false policyP575k17h17 17 17 68403 66244 4 548111452838 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_100 : entry false policyP575k17h17 17 17 66244 63007 4 557001439044 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_101 : entry false policyP575k17h17 17 17 63007 58049 4 570407417094 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_102 : entry false policyP575k17h17 17 17 58049 50474 4 591123379976 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_103 : entry false policyP575k17h17 17 17 50474 38663 4 623215312230 64220 70642 = true := by
  decide +kernel

private theorem partP575k17h17_104 : entry false policyP575k17h17 17 17 38663 19092 4 674383154678 64220 70642 = true := by
  decide +kernel

private theorem chainP575k17h17_105 : ChainAt false policyP575k17h17 17 17 19092 64220 70642 :=
  ChainAt.close (by decide +kernel : min 70642 (Maple.exteriorCost 19092) < 64220)

private theorem chainP575k17h17_102 : ChainAt false policyP575k17h17 17 17 58049 64220 70642 :=
  ChainAt.cons partP575k17h17_102 (ChainAt.cons partP575k17h17_103 (ChainAt.cons partP575k17h17_104 (chainP575k17h17_105)))

private theorem partP575k17h17_106 : entry false policyP575k17h17 17 17 70783 70014 5 911185 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_107 : entry false policyP575k17h17 17 17 70014 69117 4 517579420692 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_108 : entry false policyP575k17h17 17 17 69117 67733 4 521241414832 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_109 : entry false policyP575k17h17 17 17 67733 65641 4 526907405562 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_110 : entry false policyP575k17h17 17 17 65641 62512 4 535503390988 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_111 : entry false policyP575k17h17 17 17 62512 57706 4 548431367774 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_112 : entry false policyP575k17h17 17 17 57706 50314 4 568457328166 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_113 : entry false policyP575k17h17 17 17 50314 38688 4 599677254226 70642 77064 = true := by
  decide +kernel

private theorem partP575k17h17_114 : entry false policyP575k17h17 17 17 38688 18883 4 649855066372 70642 77064 = true := by
  decide +kernel

private theorem chainP575k17h17_115 : ChainAt false policyP575k17h17 17 17 18883 70642 77064 :=
  ChainAt.close (by decide +kernel : min 77064 (Maple.exteriorCost 18883) < 70642)

private theorem chainP575k17h17_111 : ChainAt false policyP575k17h17 17 17 62512 70642 77064 :=
  ChainAt.cons partP575k17h17_111 (ChainAt.cons partP575k17h17_112 (ChainAt.cons partP575k17h17_113 (ChainAt.cons partP575k17h17_114 (chainP575k17h17_115))))

private theorem chainP575k17h17_96 : ChainAt false policyP575k17h17 17 17 70783 64220 77064 :=
  ChainAt.split (mid:=70642) (ChainAt.cons partP575k17h17_97 (ChainAt.cons partP575k17h17_98 (ChainAt.cons partP575k17h17_99 (ChainAt.cons partP575k17h17_100 (ChainAt.cons partP575k17h17_101 (chainP575k17h17_102)))))) (ChainAt.cons partP575k17h17_106 (ChainAt.cons partP575k17h17_107 (ChainAt.cons partP575k17h17_108 (ChainAt.cons partP575k17h17_109 (ChainAt.cons partP575k17h17_110 (chainP575k17h17_111))))))

private theorem chainP575k17h17_71 : ChainAt false policyP575k17h17 17 17 73023 51376 77064 :=
  ChainAt.split (mid:=64220) (ChainAt.cons partP575k17h17_72 (ChainAt.cons partP575k17h17_73 (ChainAt.cons partP575k17h17_74 (chainP575k17h17_75)))) (ChainAt.cons partP575k17h17_92 (ChainAt.cons partP575k17h17_93 (ChainAt.cons partP575k17h17_94 (ChainAt.cons partP575k17h17_95 (chainP575k17h17_96)))))

private theorem chainP575k17h17_68 : ChainAt false policyP575k17h17 17 17 74796 51376 77064 :=
  ChainAt.cons partP575k17h17_68 (ChainAt.cons partP575k17h17_69 (ChainAt.cons partP575k17h17_70 (chainP575k17h17_71)))

private theorem partP575k17h17_116 : entry false policyP575k17h17 17 17 76495 74782 4 952097 77064 102752 = true := by
  decide +kernel

private theorem partP575k17h17_117 : entry false policyP575k17h17 17 17 74782 73751 4 934657 77064 102752 = true := by
  decide +kernel

private theorem partP575k17h17_118 : entry false policyP575k17h17 17 17 73751 73171 4 923969 77064 102752 = true := by
  decide +kernel

private theorem partP575k17h17_119 : entry false policyP575k17h17 17 17 73171 72848 4 917889 77064 102752 = true := by
  decide +kernel

private theorem partP575k17h17_121 : entry false policyP575k17h17 17 17 72848 71728 4 914483 77064 89908 = true := by
  decide +kernel

private theorem partP575k17h17_122 : entry false policyP575k17h17 17 17 71728 71053 4 902551 77064 89908 = true := by
  decide +kernel

private theorem partP575k17h17_123 : entry false policyP575k17h17 17 17 71053 70605 5 895265 77064 89908 = true := by
  decide +kernel

private theorem partP575k17h17_124 : entry false policyP575k17h17 17 17 70605 70234 5 890391 77064 89908 = true := by
  decide +kernel

private theorem partP575k17h17_125 : entry false policyP575k17h17 17 17 70234 69936 5 886329 77064 89908 = true := by
  decide +kernel

private theorem partP575k17h17_126 : entry false policyP575k17h17 17 17 69936 69705 5 883049 77064 89908 = true := by
  decide +kernel

private theorem partP575k17h17_128 : entry false policyP575k17h17 17 17 69705 68832 5 880497 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_129 : entry false policyP575k17h17 17 17 68832 67695 4 498535369304 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_130 : entry false policyP575k17h17 17 17 67695 65956 4 503175361072 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_131 : entry false policyP575k17h17 17 17 65956 63348 4 510293348034 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_132 : entry false policyP575k17h17 17 17 63348 59345 4 521017327354 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_133 : entry false policyP575k17h17 17 17 59345 53192 4 537595292530 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_134 : entry false policyP575k17h17 17 17 53192 43499 4 563357229242 77064 83486 = true := by
  decide +kernel

private theorem partP575k17h17_135 : entry false policyP575k17h17 17 17 43499 27313 4 604667083596 77064 83486 = true := by
  decide +kernel

private theorem chainP575k17h17_136 : ChainAt false policyP575k17h17 17 17 27313 77064 83486 :=
  ChainAt.close (by decide +kernel : min 83486 (Maple.exteriorCost 27313) < 77064)

private theorem chainP575k17h17_131 : ChainAt false policyP575k17h17 17 17 65956 77064 83486 :=
  ChainAt.cons partP575k17h17_131 (ChainAt.cons partP575k17h17_132 (ChainAt.cons partP575k17h17_133 (ChainAt.cons partP575k17h17_134 (ChainAt.cons partP575k17h17_135 (chainP575k17h17_136)))))

private theorem partP575k17h17_137 : entry false policyP575k17h17 17 17 69705 68451 5 859883 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_138 : entry false policyP575k17h17 17 17 68451 67357 5 845175 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_139 : entry false policyP575k17h17 17 17 67357 65797 4 480733312806 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_140 : entry false policyP575k17h17 17 17 65797 63450 4 487101300034 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_141 : entry false policyP575k17h17 17 17 63450 59807 4 496719279730 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_142 : entry false policyP575k17h17 17 17 59807 54172 4 511743245166 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_143 : entry false policyP575k17h17 17 17 54172 45242 4 535215181874 83486 89908 = true := by
  decide +kernel

private theorem partP575k17h17_144 : entry false policyP575k17h17 17 17 45242 30007 4 573015033090 83486 89908 = true := by
  decide +kernel

private theorem chainP575k17h17_145 : ChainAt false policyP575k17h17 17 17 30007 83486 89908 :=
  ChainAt.close (by decide +kernel : min 89908 (Maple.exteriorCost 30007) < 83486)

private theorem chainP575k17h17_140 : ChainAt false policyP575k17h17 17 17 65797 83486 89908 :=
  ChainAt.cons partP575k17h17_140 (ChainAt.cons partP575k17h17_141 (ChainAt.cons partP575k17h17_142 (ChainAt.cons partP575k17h17_143 (ChainAt.cons partP575k17h17_144 (chainP575k17h17_145)))))

private theorem chainP575k17h17_127 : ChainAt false policyP575k17h17 17 17 69705 77064 89908 :=
  ChainAt.split (mid:=83486) (ChainAt.cons partP575k17h17_128 (ChainAt.cons partP575k17h17_129 (ChainAt.cons partP575k17h17_130 (chainP575k17h17_131)))) (ChainAt.cons partP575k17h17_137 (ChainAt.cons partP575k17h17_138 (ChainAt.cons partP575k17h17_139 (chainP575k17h17_140))))

private theorem partP575k17h17_146 : entry false policyP575k17h17 17 17 72848 71466 5 875165 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_147 : entry false policyP575k17h17 17 17 71466 70207 5 858995 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_148 : entry false policyP575k17h17 17 17 70207 69106 5 843921 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_149 : entry false policyP575k17h17 17 17 69106 68119 5 830449 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_150 : entry false policyP575k17h17 17 17 68119 67285 5 818131 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_151 : entry false policyP575k17h17 17 17 67285 66471 5 807531 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_152 : entry false policyP575k17h17 17 17 66471 65785 5 797011 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_153 : entry false policyP575k17h17 17 17 65785 65199 5 788001 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_154 : entry false policyP575k17h17 17 17 65199 64556 5 780197 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_155 : entry false policyP575k17h17 17 17 64556 63533 4 468389239904 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_156 : entry false policyP575k17h17 17 17 63533 61952 4 472573230006 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_157 : entry false policyP575k17h17 17 17 61952 59525 4 479055214016 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_158 : entry false policyP575k17h17 17 17 59525 55777 4 489049187612 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_159 : entry false policyP575k17h17 17 17 55777 49732 4 504583141232 89908 102752 = true := by
  decide +kernel

private theorem partP575k17h17_160 : entry false policyP575k17h17 17 17 49732 39712 4 529907043054 89908 102752 = true := by
  decide +kernel

private theorem chainP575k17h17_161 : ChainAt false policyP575k17h17 17 17 39712 89908 102752 :=
  ChainAt.close (by decide +kernel : min 102752 (Maple.exteriorCost 39712) < 89908)

private theorem chainP575k17h17_156 : ChainAt false policyP575k17h17 17 17 63533 89908 102752 :=
  ChainAt.cons partP575k17h17_156 (ChainAt.cons partP575k17h17_157 (ChainAt.cons partP575k17h17_158 (ChainAt.cons partP575k17h17_159 (ChainAt.cons partP575k17h17_160 (chainP575k17h17_161)))))

private theorem chainP575k17h17_120 : ChainAt false policyP575k17h17 17 17 72848 77064 102752 :=
  ChainAt.split (mid:=89908) (ChainAt.cons partP575k17h17_121 (ChainAt.cons partP575k17h17_122 (ChainAt.cons partP575k17h17_123 (ChainAt.cons partP575k17h17_124 (ChainAt.cons partP575k17h17_125 (ChainAt.cons partP575k17h17_126 (chainP575k17h17_127))))))) (ChainAt.cons partP575k17h17_146 (ChainAt.cons partP575k17h17_147 (ChainAt.cons partP575k17h17_148 (ChainAt.cons partP575k17h17_149 (ChainAt.cons partP575k17h17_150 (ChainAt.cons partP575k17h17_151 (ChainAt.cons partP575k17h17_152 (ChainAt.cons partP575k17h17_153 (ChainAt.cons partP575k17h17_154 (ChainAt.cons partP575k17h17_155 (chainP575k17h17_156)))))))))))

private theorem chainP575k17h17_117 : ChainAt false policyP575k17h17 17 17 74782 77064 102752 :=
  ChainAt.cons partP575k17h17_117 (ChainAt.cons partP575k17h17_118 (ChainAt.cons partP575k17h17_119 (chainP575k17h17_120)))

private theorem chainP575k17h17_66 : ChainAt false policyP575k17h17 17 17 76495 51376 102752 :=
  ChainAt.split (mid:=77064) (ChainAt.cons partP575k17h17_67 (chainP575k17h17_68)) (ChainAt.cons partP575k17h17_116 (chainP575k17h17_117))

private theorem chainP575k17h17_20 : ChainAt false policyP575k17h17 17 17 80818 0 102752 :=
  ChainAt.split (mid:=51376) (ChainAt.cons partP575k17h17_21 (ChainAt.cons partP575k17h17_22 (ChainAt.cons partP575k17h17_23 (ChainAt.cons partP575k17h17_24 (ChainAt.cons partP575k17h17_25 (chainP575k17h17_26)))))) (ChainAt.cons partP575k17h17_62 (ChainAt.cons partP575k17h17_63 (ChainAt.cons partP575k17h17_64 (ChainAt.cons partP575k17h17_65 (chainP575k17h17_66)))))

private theorem partP575k17h17_162 : entry false policyP575k17h17 17 17 92194 87999 4 1042875 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_163 : entry false policyP575k17h17 17 17 87999 85097 4 1001607 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_164 : entry false policyP575k17h17 17 17 85097 82694 4 971753 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_165 : entry false policyP575k17h17 17 17 82694 80982 4 946119 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_166 : entry false policyP575k17h17 17 17 80982 79739 4 927297 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_167 : entry false policyP575k17h17 17 17 79739 78799 4 913317 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_168 : entry false policyP575k17h17 17 17 78799 78069 4 902557 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_169 : entry false policyP575k17h17 17 17 78069 77544 4 894085 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_170 : entry false policyP575k17h17 17 17 77544 77185 4 887927 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_171 : entry false policyP575k17h17 17 17 77185 76929 4 883683 102752 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_173 : entry false policyP575k17h17 17 17 76929 74962 4 880641 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_174 : entry false policyP575k17h17 17 17 74962 73652 4 856787 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_175 : entry false policyP575k17h17 17 17 73652 72850 4 840401 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_176 : entry false policyP575k17h17 17 17 72850 72232 5 830157 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_177 : entry false policyP575k17h17 17 17 72232 71716 5 822145 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_178 : entry false policyP575k17h17 17 17 71716 70945 5 815375 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_179 : entry false policyP575k17h17 17 17 70945 70237 5 805117 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_180 : entry false policyP575k17h17 17 17 70237 69543 5 795537 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_181 : entry false policyP575k17h17 17 17 69543 68938 5 785995 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_182 : entry false policyP575k17h17 17 17 68938 68362 5 777543 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_183 : entry false policyP575k17h17 17 17 68362 67803 5 769381 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_184 : entry false policyP575k17h17 17 17 67803 67292 5 761341 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_185 : entry false policyP575k17h17 17 17 67292 66692 5 753891 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_186 : entry false policyP575k17h17 17 17 66692 66143 5 745009 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_187 : entry false policyP575k17h17 17 17 66143 65593 5 736751 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_188 : entry false policyP575k17h17 17 17 65593 65065 5 728347 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_189 : entry false policyP575k17h17 17 17 65065 64409 5 720147 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_190 : entry false policyP575k17h17 17 17 64409 63678 5 709775 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_191 : entry false policyP575k17h17 17 17 63678 62864 5 697957 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_192 : entry false policyP575k17h17 17 17 62864 61942 5 684453 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_193 : entry false policyP575k17h17 17 17 61942 60840 5 668677 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_194 : entry false policyP575k17h17 17 17 60840 59493 5 649079 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_195 : entry false policyP575k17h17 17 17 59493 57769 5 623871 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_196 : entry false policyP575k17h17 17 17 57769 54542 4 589172 102752 135358 = true := by
  decide +kernel

private theorem partP575k17h17_197 : entry false policyP575k17h17 17 17 54542 47319 4 462070975860 102752 135358 = true := by
  decide +kernel

private theorem chainP575k17h17_198 : ChainAt false policyP575k17h17 17 17 47319 102752 135358 :=
  ChainAt.close (by decide +kernel : min 135358 (Maple.exteriorCost 47319) < 102752)

private theorem chainP575k17h17_188 : ChainAt false policyP575k17h17 17 17 65593 102752 135358 :=
  ChainAt.cons partP575k17h17_188 (ChainAt.cons partP575k17h17_189 (ChainAt.cons partP575k17h17_190 (ChainAt.cons partP575k17h17_191 (ChainAt.cons partP575k17h17_192 (ChainAt.cons partP575k17h17_193 (ChainAt.cons partP575k17h17_194 (ChainAt.cons partP575k17h17_195 (ChainAt.cons partP575k17h17_196 (ChainAt.cons partP575k17h17_197 (chainP575k17h17_198))))))))))

private theorem chainP575k17h17_174 : ChainAt false policyP575k17h17 17 17 74962 102752 135358 :=
  ChainAt.cons partP575k17h17_174 (ChainAt.cons partP575k17h17_175 (ChainAt.cons partP575k17h17_176 (ChainAt.cons partP575k17h17_177 (ChainAt.cons partP575k17h17_178 (ChainAt.cons partP575k17h17_179 (ChainAt.cons partP575k17h17_180 (ChainAt.cons partP575k17h17_181 (ChainAt.cons partP575k17h17_182 (ChainAt.cons partP575k17h17_183 (ChainAt.cons partP575k17h17_184 (ChainAt.cons partP575k17h17_185 (ChainAt.cons partP575k17h17_186 (ChainAt.cons partP575k17h17_187 (chainP575k17h17_188))))))))))))))

private theorem partP575k17h17_199 : entry false policyP575k17h17 17 17 76929 71964 5 744639 135358 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_200 : entry false policyP575k17h17 17 17 71964 64976 5 650855 135358 1000000 = true := by
  decide +kernel

private theorem partP575k17h17_201 : entry false policyP575k17h17 17 17 64976 52733 5 447547 135358 1000000 = true := by
  decide +kernel

private theorem chainP575k17h17_202 : ChainAt false policyP575k17h17 17 17 52733 135358 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 52733) < 135358)

private theorem chainP575k17h17_200 : ChainAt false policyP575k17h17 17 17 71964 135358 1000000 :=
  ChainAt.cons partP575k17h17_200 (ChainAt.cons partP575k17h17_201 (chainP575k17h17_202))

private theorem chainP575k17h17_172 : ChainAt false policyP575k17h17 17 17 76929 102752 1000000 :=
  ChainAt.split (mid:=135358) (ChainAt.cons partP575k17h17_173 (chainP575k17h17_174)) (ChainAt.cons partP575k17h17_199 (chainP575k17h17_200))

private theorem chainP575k17h17_14 : ChainAt false policyP575k17h17 17 17 92194 0 1000000 :=
  ChainAt.split (mid:=102752) (ChainAt.cons partP575k17h17_15 (ChainAt.cons partP575k17h17_16 (ChainAt.cons partP575k17h17_17 (ChainAt.cons partP575k17h17_18 (ChainAt.cons partP575k17h17_19 (chainP575k17h17_20)))))) (ChainAt.cons partP575k17h17_162 (ChainAt.cons partP575k17h17_163 (ChainAt.cons partP575k17h17_164 (ChainAt.cons partP575k17h17_165 (ChainAt.cons partP575k17h17_166 (ChainAt.cons partP575k17h17_167 (ChainAt.cons partP575k17h17_168 (ChainAt.cons partP575k17h17_169 (ChainAt.cons partP575k17h17_170 (ChainAt.cons partP575k17h17_171 (chainP575k17h17_172)))))))))))

private theorem chainP575k17h17_13 : ChainAt false policyP575k17h17 17 17 92476 0 1000000 :=
  ChainAt.cons partP575k17h17_13 (chainP575k17h17_14)

private theorem coverP575k17h17 : Covers false policyP575k17h17 17 17 :=
  ChainAt.cons partP575k17h17_0 (ChainAt.cons partP575k17h17_1 (ChainAt.cons partP575k17h17_2 (ChainAt.cons partP575k17h17_3 (ChainAt.cons partP575k17h17_4 (ChainAt.cons partP575k17h17_5 (ChainAt.cons partP575k17h17_6 (ChainAt.cons partP575k17h17_7 (ChainAt.cons partP575k17h17_8 (ChainAt.cons partP575k17h17_9 (ChainAt.cons partP575k17h17_10 (ChainAt.cons partP575k17h17_11 (ChainAt.cons partP575k17h17_12 (chainP575k17h17_13)))))))))))))

theorem rangeP575k17h17 : Section false 575 576 17 17 :=
  section_of (p:=10055) (u:=99370) (P:=36005) coverP575k17h17 tollP575k17h17 gainP575k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
