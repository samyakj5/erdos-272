module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 575 to 578, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL575k17h17 : Mid.Policy := ⟨575, 578, 29, 17, 10138, 102315, false⟩

private theorem gainextraL575k17h17 : WorstPoint.Gram.checkGain true 16 39172 575 4 = true := by
  decide +kernel

private theorem tollextraL575k17h17 : WorstPoint.crestToll policyextraL575k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL575k17h17_0 : entry false policyextraL575k17h17 17 17 254000 162684 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_1 : entry false policyextraL575k17h17 17 17 162684 144754 4 1617367 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_2 : entry false policyextraL575k17h17 17 17 144754 135349 4 1525865 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_3 : entry false policyextraL575k17h17 17 17 135349 130380 4 1475595 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_4 : entry false policyextraL575k17h17 17 17 130380 127688 4 1448329 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_5 : entry false policyextraL575k17h17 17 17 127688 126149 4 1433341 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_6 : entry false policyextraL575k17h17 17 17 126149 125388 4 1424701 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_7 : entry false policyextraL575k17h17 17 17 125388 124989 4 1420409 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_8 : entry false policyextraL575k17h17 17 17 124989 124630 4 1418153 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_9 : entry false policyextraL575k17h17 17 17 124630 118701 4 1416121 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_10 : entry false policyextraL575k17h17 17 17 118701 113133 4 1382123 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_11 : entry false policyextraL575k17h17 17 17 113133 108494 4 1349411 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_12 : entry false policyextraL575k17h17 17 17 108494 105126 4 1321539 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_13 : entry false policyextraL575k17h17 17 17 105126 102979 4 1300927 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_14 : entry false policyextraL575k17h17 17 17 102979 101574 4 1287615 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_15 : entry false policyextraL575k17h17 17 17 101574 100684 4 1278829 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_16 : entry false policyextraL575k17h17 17 17 100684 99997 4 1273231 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_17 : entry false policyextraL575k17h17 17 17 99997 99516 4 1268895 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_18 : entry false policyextraL575k17h17 17 17 99516 99188 4 1265849 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_20 : entry false policyextraL575k17h17 17 17 99188 93030 4 1263767 0 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_21 : entry false policyextraL575k17h17 17 17 93030 89710 4 1224035 0 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_22 : entry false policyextraL575k17h17 17 17 89710 88178 4 1202067 0 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_23 : entry false policyextraL575k17h17 17 17 88178 87490 4 1191793 0 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_24 : entry false policyextraL575k17h17 17 17 87490 87114 4 1187151 0 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_26 : entry false policyextraL575k17h17 17 17 87114 83572 5 1184605 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_27 : entry false policyextraL575k17h17 17 17 83572 81337 5 1160355 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_28 : entry false policyextraL575k17h17 17 17 81337 79914 5 1144787 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_29 : entry false policyextraL575k17h17 17 17 79914 78950 5 1134765 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_30 : entry false policyextraL575k17h17 17 17 78950 78349 5 1127923 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_31 : entry false policyextraL575k17h17 17 17 78349 77961 5 1123637 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_32 : entry false policyextraL575k17h17 17 17 77961 77736 5 1120861 0 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_34 : entry false policyextraL575k17h17 17 17 77736 75557 5 1119249 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_35 : entry false policyextraL575k17h17 17 17 75557 72830 4 759965863470 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_36 : entry false policyextraL575k17h17 17 17 72830 68876 4 771441854922 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_37 : entry false policyextraL575k17h17 17 17 68876 63020 4 788205841974 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_38 : entry false policyextraL575k17h17 17 17 63020 54418 4 813313821464 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_39 : entry false policyextraL575k17h17 17 17 54418 41751 4 850823787930 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_40 : entry false policyextraL575k17h17 17 17 41751 22906 4 907513728836 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_41 : entry false policyextraL575k17h17 17 17 22906 0 3 609390 0 27913 = true := by
  decide +kernel

private theorem partextraL575k17h17_42 : entry false policyextraL575k17h17 17 17 77736 76098 5 1071553 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_43 : entry false policyextraL575k17h17 17 17 76098 74911 5 1058517 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_44 : entry false policyextraL575k17h17 17 17 74911 74164 4 656385705346 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_45 : entry false policyextraL575k17h17 17 17 74164 73127 4 659475702376 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_46 : entry false policyextraL575k17h17 17 17 73127 71632 4 663773698198 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_47 : entry false policyextraL575k17h17 17 17 71632 69460 4 669985692060 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_48 : entry false policyextraL575k17h17 17 17 69460 66368 4 679045682890 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_49 : entry false policyextraL575k17h17 17 17 66368 61898 4 692019669288 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_50 : entry false policyextraL575k17h17 17 17 61898 55478 4 710931648356 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_51 : entry false policyextraL575k17h17 17 17 55478 46125 4 738433615242 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_52 : entry false policyextraL575k17h17 17 17 46125 32461 4 779245558662 27913 55827 = true := by
  decide +kernel

private theorem partextraL575k17h17_53 : entry false policyextraL575k17h17 17 17 32461 8744 4 606808 27913 55827 = true := by
  decide +kernel

private theorem chainextraL575k17h17_54 : ChainAt false policyextraL575k17h17 17 17 8744 27913 55827 :=
  ChainAt.close (by decide +kernel : min 55827 (Maple.exteriorCost 8744) < 27913)

private theorem chainextraL575k17h17_49 : ChainAt false policyextraL575k17h17 17 17 66368 27913 55827 :=
  ChainAt.cons partextraL575k17h17_49 (ChainAt.cons partextraL575k17h17_50 (ChainAt.cons partextraL575k17h17_51 (ChainAt.cons partextraL575k17h17_52 (ChainAt.cons partextraL575k17h17_53 (chainextraL575k17h17_54)))))

private theorem chainextraL575k17h17_33 : ChainAt false policyextraL575k17h17 17 17 77736 0 55827 :=
  ChainAt.split (mid:=27913) (ChainAt.cons partextraL575k17h17_34 (ChainAt.cons partextraL575k17h17_35 (ChainAt.cons partextraL575k17h17_36 (ChainAt.cons partextraL575k17h17_37 (ChainAt.cons partextraL575k17h17_38 (ChainAt.cons partextraL575k17h17_39 (ChainAt.cons partextraL575k17h17_40 (ChainAt.endAt partextraL575k17h17_41)))))))) (ChainAt.cons partextraL575k17h17_42 (ChainAt.cons partextraL575k17h17_43 (ChainAt.cons partextraL575k17h17_44 (ChainAt.cons partextraL575k17h17_45 (ChainAt.cons partextraL575k17h17_46 (ChainAt.cons partextraL575k17h17_47 (ChainAt.cons partextraL575k17h17_48 (chainextraL575k17h17_49))))))))

private theorem chainextraL575k17h17_27 : ChainAt false policyextraL575k17h17 17 17 83572 0 55827 :=
  ChainAt.cons partextraL575k17h17_27 (ChainAt.cons partextraL575k17h17_28 (ChainAt.cons partextraL575k17h17_29 (ChainAt.cons partextraL575k17h17_30 (ChainAt.cons partextraL575k17h17_31 (ChainAt.cons partextraL575k17h17_32 (chainextraL575k17h17_33))))))

private theorem partextraL575k17h17_55 : entry false policyextraL575k17h17 17 17 87114 84441 5 1095285 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_56 : entry false policyextraL575k17h17 17 17 84441 82621 5 1073209 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_57 : entry false policyextraL575k17h17 17 17 82621 81402 5 1057881 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_58 : entry false policyextraL575k17h17 17 17 81402 80618 5 1047473 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_59 : entry false policyextraL575k17h17 17 17 80618 80120 5 1040717 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_60 : entry false policyextraL575k17h17 17 17 80120 79687 5 1036401 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_61 : entry false policyextraL575k17h17 17 17 79687 79392 5 1032631 55827 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_63 : entry false policyextraL575k17h17 17 17 79392 77399 5 1030053 55827 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_64 : entry false policyextraL575k17h17 17 17 77399 76022 5 1012447 55827 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_65 : entry false policyextraL575k17h17 17 17 76022 74992 5 1000079 55827 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_66 : entry false policyextraL575k17h17 17 17 74992 74331 5 990711 55827 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_67 : entry false policyextraL575k17h17 17 17 74331 73918 5 984647 55827 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_68 : entry false policyextraL575k17h17 17 17 73918 73591 5 980837 55827 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_70 : entry false policyextraL575k17h17 17 17 73591 71376 4 556865534672 55827 69784 = true := by
  decide +kernel

private theorem partextraL575k17h17_71 : entry false policyextraL575k17h17 17 17 71376 68146 4 565923522926 55827 69784 = true := by
  decide +kernel

private theorem partextraL575k17h17_72 : entry false policyextraL575k17h17 17 17 68146 63418 4 579205504912 55827 69784 = true := by
  decide +kernel

private theorem partextraL575k17h17_73 : entry false policyextraL575k17h17 17 17 63418 56454 4 598817476402 55827 69784 = true := by
  decide +kernel

private theorem partextraL575k17h17_74 : entry false policyextraL575k17h17 17 17 56454 46095 4 628071428644 55827 69784 = true := by
  decide +kernel

private theorem partextraL575k17h17_75 : entry false policyextraL575k17h17 17 17 46095 30332 4 672447338892 55827 69784 = true := by
  decide +kernel

private theorem partextraL575k17h17_76 : entry false policyextraL575k17h17 17 17 30332 1682 4 341846 55827 69784 = true := by
  decide +kernel

private theorem chainextraL575k17h17_77 : ChainAt false policyextraL575k17h17 17 17 1682 55827 69784 :=
  ChainAt.close (by decide +kernel : min 69784 (Maple.exteriorCost 1682) < 55827)

private theorem chainextraL575k17h17_70 : ChainAt false policyextraL575k17h17 17 17 73591 55827 69784 :=
  ChainAt.cons partextraL575k17h17_70 (ChainAt.cons partextraL575k17h17_71 (ChainAt.cons partextraL575k17h17_72 (ChainAt.cons partextraL575k17h17_73 (ChainAt.cons partextraL575k17h17_74 (ChainAt.cons partextraL575k17h17_75 (ChainAt.cons partextraL575k17h17_76 (chainextraL575k17h17_77)))))))

private theorem partextraL575k17h17_78 : entry false policyextraL575k17h17 17 17 73591 72103 5 942735 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_79 : entry false policyextraL575k17h17 17 17 72103 70272 4 510911438606 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_80 : entry false policyextraL575k17h17 17 17 70272 67598 4 518363427150 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_81 : entry false policyextraL575k17h17 17 17 67598 63687 4 529295409596 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_82 : entry false policyextraL575k17h17 17 17 63687 57891 4 545395381928 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_83 : entry false policyextraL575k17h17 17 17 57891 49264 4 569507335540 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_84 : entry false policyextraL575k17h17 17 17 49264 36150 4 605969248968 69784 83741 = true := by
  decide +kernel

private theorem partextraL575k17h17_85 : entry false policyextraL575k17h17 17 17 36150 11172 4 662795005378 69784 83741 = true := by
  decide +kernel

private theorem chainextraL575k17h17_86 : ChainAt false policyextraL575k17h17 17 17 11172 69784 83741 :=
  ChainAt.close (by decide +kernel : min 83741 (Maple.exteriorCost 11172) < 69784)

private theorem chainextraL575k17h17_78 : ChainAt false policyextraL575k17h17 17 17 73591 69784 83741 :=
  ChainAt.cons partextraL575k17h17_78 (ChainAt.cons partextraL575k17h17_79 (ChainAt.cons partextraL575k17h17_80 (ChainAt.cons partextraL575k17h17_81 (ChainAt.cons partextraL575k17h17_82 (ChainAt.cons partextraL575k17h17_83 (ChainAt.cons partextraL575k17h17_84 (ChainAt.cons partextraL575k17h17_85 (chainextraL575k17h17_86))))))))

private theorem chainextraL575k17h17_69 : ChainAt false policyextraL575k17h17 17 17 73591 55827 83741 :=
  ChainAt.split (mid:=69784) (chainextraL575k17h17_70) (chainextraL575k17h17_78)

private theorem partextraL575k17h17_87 : entry false policyextraL575k17h17 17 17 79392 77120 5 964197 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_88 : entry false policyextraL575k17h17 17 17 77120 75511 5 940927 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_89 : entry false policyextraL575k17h17 17 17 75511 74282 5 924011 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_90 : entry false policyextraL575k17h17 17 17 74282 73403 5 910831 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_91 : entry false policyextraL575k17h17 17 17 73403 72752 5 901259 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_92 : entry false policyextraL575k17h17 17 17 72752 72306 5 894087 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_93 : entry false policyextraL575k17h17 17 17 72306 71990 5 889131 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_94 : entry false policyextraL575k17h17 17 17 71990 71753 5 885601 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_95 : entry false policyextraL575k17h17 17 17 71753 71471 5 882941 83741 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_97 : entry false policyextraL575k17h17 17 17 71471 70179 5 879763 83741 97698 = true := by
  decide +kernel

private theorem partextraL575k17h17_98 : entry false policyextraL575k17h17 17 17 70179 68387 4 466983331996 83741 97698 = true := by
  decide +kernel

private theorem partextraL575k17h17_99 : entry false policyextraL575k17h17 17 17 68387 65722 4 474249318274 83741 97698 = true := by
  decide +kernel

private theorem partextraL575k17h17_100 : entry false policyextraL575k17h17 17 17 65722 61829 4 485107296646 83741 97698 = true := by
  decide +kernel

private theorem partextraL575k17h17_101 : entry false policyextraL575k17h17 17 17 61829 56022 4 501075261952 83741 97698 = true := by
  decide +kernel

private theorem partextraL575k17h17_102 : entry false policyextraL575k17h17 17 17 56022 47137 4 525143201080 83741 97698 = true := by
  decide +kernel

private theorem partextraL575k17h17_103 : entry false policyextraL575k17h17 17 17 47137 32848 4 506616 83741 97698 = true := by
  decide +kernel

private theorem chainextraL575k17h17_104 : ChainAt false policyextraL575k17h17 17 17 32848 83741 97698 :=
  ChainAt.close (by decide +kernel : min 97698 (Maple.exteriorCost 32848) < 83741)

private theorem partextraL575k17h17_105 : entry false policyextraL575k17h17 17 17 71471 69511 5 831957 97698 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_106 : entry false policyextraL575k17h17 17 17 69511 68003 5 806663 97698 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_107 : entry false policyextraL575k17h17 17 17 68003 65874 4 424309210768 97698 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_108 : entry false policyextraL575k17h17 17 17 65874 62710 4 432923189616 97698 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_109 : entry false policyextraL575k17h17 17 17 62710 57854 4 445791155046 97698 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_110 : entry false policyextraL575k17h17 17 17 57854 50311 4 465709092024 97698 111655 = true := by
  decide +kernel

private theorem partextraL575k17h17_111 : entry false policyextraL575k17h17 17 17 50311 36047 4 497060944594 97698 111655 = true := by
  decide +kernel

private theorem chainextraL575k17h17_112 : ChainAt false policyextraL575k17h17 17 17 36047 97698 111655 :=
  ChainAt.close (by decide +kernel : min 111655 (Maple.exteriorCost 36047) < 97698)

private theorem chainextraL575k17h17_96 : ChainAt false policyextraL575k17h17 17 17 71471 83741 111655 :=
  ChainAt.split (mid:=97698) (ChainAt.cons partextraL575k17h17_97 (ChainAt.cons partextraL575k17h17_98 (ChainAt.cons partextraL575k17h17_99 (ChainAt.cons partextraL575k17h17_100 (ChainAt.cons partextraL575k17h17_101 (ChainAt.cons partextraL575k17h17_102 (ChainAt.cons partextraL575k17h17_103 (chainextraL575k17h17_104)))))))) (ChainAt.cons partextraL575k17h17_105 (ChainAt.cons partextraL575k17h17_106 (ChainAt.cons partextraL575k17h17_107 (ChainAt.cons partextraL575k17h17_108 (ChainAt.cons partextraL575k17h17_109 (ChainAt.cons partextraL575k17h17_110 (ChainAt.cons partextraL575k17h17_111 (chainextraL575k17h17_112))))))))

private theorem chainextraL575k17h17_94 : ChainAt false policyextraL575k17h17 17 17 71990 83741 111655 :=
  ChainAt.cons partextraL575k17h17_94 (ChainAt.cons partextraL575k17h17_95 (chainextraL575k17h17_96))

private theorem chainextraL575k17h17_62 : ChainAt false policyextraL575k17h17 17 17 79392 55827 111655 :=
  ChainAt.split (mid:=83741) (ChainAt.cons partextraL575k17h17_63 (ChainAt.cons partextraL575k17h17_64 (ChainAt.cons partextraL575k17h17_65 (ChainAt.cons partextraL575k17h17_66 (ChainAt.cons partextraL575k17h17_67 (ChainAt.cons partextraL575k17h17_68 (chainextraL575k17h17_69))))))) (ChainAt.cons partextraL575k17h17_87 (ChainAt.cons partextraL575k17h17_88 (ChainAt.cons partextraL575k17h17_89 (ChainAt.cons partextraL575k17h17_90 (ChainAt.cons partextraL575k17h17_91 (ChainAt.cons partextraL575k17h17_92 (ChainAt.cons partextraL575k17h17_93 (chainextraL575k17h17_94))))))))

private theorem chainextraL575k17h17_56 : ChainAt false policyextraL575k17h17 17 17 84441 55827 111655 :=
  ChainAt.cons partextraL575k17h17_56 (ChainAt.cons partextraL575k17h17_57 (ChainAt.cons partextraL575k17h17_58 (ChainAt.cons partextraL575k17h17_59 (ChainAt.cons partextraL575k17h17_60 (ChainAt.cons partextraL575k17h17_61 (chainextraL575k17h17_62))))))

private theorem chainextraL575k17h17_25 : ChainAt false policyextraL575k17h17 17 17 87114 0 111655 :=
  ChainAt.split (mid:=55827) (ChainAt.cons partextraL575k17h17_26 (chainextraL575k17h17_27)) (ChainAt.cons partextraL575k17h17_55 (chainextraL575k17h17_56))

private theorem partextraL575k17h17_113 : entry false policyextraL575k17h17 17 17 99188 95195 4 1089655 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_114 : entry false policyextraL575k17h17 17 17 95195 92336 4 1051779 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_115 : entry false policyextraL575k17h17 17 17 92336 90228 5 1023555 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_116 : entry false policyextraL575k17h17 17 17 90228 88352 5 1002087 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_117 : entry false policyextraL575k17h17 17 17 88352 86710 5 982467 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_118 : entry false policyextraL575k17h17 17 17 86710 85031 5 964867 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_119 : entry false policyextraL575k17h17 17 17 85031 83525 5 946425 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_120 : entry false policyextraL575k17h17 17 17 83525 82113 5 929471 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_121 : entry false policyextraL575k17h17 17 17 82113 80816 5 913195 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_122 : entry false policyextraL575k17h17 17 17 80816 79657 5 897897 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_123 : entry false policyextraL575k17h17 17 17 79657 78516 5 883925 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_124 : entry false policyextraL575k17h17 17 17 78516 77416 5 869873 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_125 : entry false policyextraL575k17h17 17 17 77416 76420 5 856027 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_126 : entry false policyextraL575k17h17 17 17 76420 75500 5 843223 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_127 : entry false policyextraL575k17h17 17 17 75500 74490 5 831155 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_128 : entry false policyextraL575k17h17 17 17 74490 73512 5 817623 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_129 : entry false policyextraL575k17h17 17 17 73512 72559 5 804217 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_130 : entry false policyextraL575k17h17 17 17 72559 71671 5 790847 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_131 : entry false policyextraL575k17h17 17 17 71671 70678 5 778097 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_132 : entry false policyextraL575k17h17 17 17 70678 69675 5 763479 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_133 : entry false policyextraL575k17h17 17 17 69675 68593 5 748299 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_134 : entry false policyextraL575k17h17 17 17 68593 67494 5 731411 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_135 : entry false policyextraL575k17h17 17 17 67494 66312 5 713657 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_136 : entry false policyextraL575k17h17 17 17 66312 65049 5 693809 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_137 : entry false policyextraL575k17h17 17 17 65049 63705 5 671621 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_138 : entry false policyextraL575k17h17 17 17 63705 61921 4 646724 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_139 : entry false policyextraL575k17h17 17 17 61921 58441 4 611190 111655 1000000 = true := by
  decide +kernel

private theorem partextraL575k17h17_140 : entry false policyextraL575k17h17 17 17 58441 50715 4 411830941934 111655 1000000 = true := by
  decide +kernel

private theorem chainextraL575k17h17_141 : ChainAt false policyextraL575k17h17 17 17 50715 111655 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 50715) < 111655)

private theorem chainextraL575k17h17_134 : ChainAt false policyextraL575k17h17 17 17 68593 111655 1000000 :=
  ChainAt.cons partextraL575k17h17_134 (ChainAt.cons partextraL575k17h17_135 (ChainAt.cons partextraL575k17h17_136 (ChainAt.cons partextraL575k17h17_137 (ChainAt.cons partextraL575k17h17_138 (ChainAt.cons partextraL575k17h17_139 (ChainAt.cons partextraL575k17h17_140 (chainextraL575k17h17_141)))))))

private theorem chainextraL575k17h17_120 : ChainAt false policyextraL575k17h17 17 17 83525 111655 1000000 :=
  ChainAt.cons partextraL575k17h17_120 (ChainAt.cons partextraL575k17h17_121 (ChainAt.cons partextraL575k17h17_122 (ChainAt.cons partextraL575k17h17_123 (ChainAt.cons partextraL575k17h17_124 (ChainAt.cons partextraL575k17h17_125 (ChainAt.cons partextraL575k17h17_126 (ChainAt.cons partextraL575k17h17_127 (ChainAt.cons partextraL575k17h17_128 (ChainAt.cons partextraL575k17h17_129 (ChainAt.cons partextraL575k17h17_130 (ChainAt.cons partextraL575k17h17_131 (ChainAt.cons partextraL575k17h17_132 (ChainAt.cons partextraL575k17h17_133 (chainextraL575k17h17_134))))))))))))))

private theorem chainextraL575k17h17_19 : ChainAt false policyextraL575k17h17 17 17 99188 0 1000000 :=
  ChainAt.split (mid:=111655) (ChainAt.cons partextraL575k17h17_20 (ChainAt.cons partextraL575k17h17_21 (ChainAt.cons partextraL575k17h17_22 (ChainAt.cons partextraL575k17h17_23 (ChainAt.cons partextraL575k17h17_24 (chainextraL575k17h17_25)))))) (ChainAt.cons partextraL575k17h17_113 (ChainAt.cons partextraL575k17h17_114 (ChainAt.cons partextraL575k17h17_115 (ChainAt.cons partextraL575k17h17_116 (ChainAt.cons partextraL575k17h17_117 (ChainAt.cons partextraL575k17h17_118 (ChainAt.cons partextraL575k17h17_119 (chainextraL575k17h17_120))))))))

private theorem chainextraL575k17h17_13 : ChainAt false policyextraL575k17h17 17 17 105126 0 1000000 :=
  ChainAt.cons partextraL575k17h17_13 (ChainAt.cons partextraL575k17h17_14 (ChainAt.cons partextraL575k17h17_15 (ChainAt.cons partextraL575k17h17_16 (ChainAt.cons partextraL575k17h17_17 (ChainAt.cons partextraL575k17h17_18 (chainextraL575k17h17_19))))))

private theorem coverextraL575k17h17 : Covers false policyextraL575k17h17 17 17 :=
  ChainAt.cons partextraL575k17h17_0 (ChainAt.cons partextraL575k17h17_1 (ChainAt.cons partextraL575k17h17_2 (ChainAt.cons partextraL575k17h17_3 (ChainAt.cons partextraL575k17h17_4 (ChainAt.cons partextraL575k17h17_5 (ChainAt.cons partextraL575k17h17_6 (ChainAt.cons partextraL575k17h17_7 (ChainAt.cons partextraL575k17h17_8 (ChainAt.cons partextraL575k17h17_9 (ChainAt.cons partextraL575k17h17_10 (ChainAt.cons partextraL575k17h17_11 (ChainAt.cons partextraL575k17h17_12 (chainextraL575k17h17_13)))))))))))))

theorem rangeextraL575k17h17 : Section 575 578 17 17 :=
  section_of (k:=17) (H:=17) (N:=575) (M:=578) (p:=10138) (u:=102315) (P:=39172) coverextraL575k17h17 tollextraL575k17h17 gainextraL575k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
