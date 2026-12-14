module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 537, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k15h15 : Mid.Policy := ⟨500, 537, 37, 15, 11412, 97429, false⟩

private theorem gainP500k15h15 : WorstPoint.Gram.checkGain false 15 29751 500 38 = true := by
  decide +kernel

private theorem tollP500k15h15 : WorstPoint.crestToll policyP500k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k15h15_1 : entry false policyP500k15h15 15 15 254000 234366 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP500k15h15_2 : entry false policyP500k15h15 15 15 234366 227183 3 1941457 0 500000 = true := by
  decide +kernel

private theorem partP500k15h15_3 : entry false policyP500k15h15 15 15 227183 223645 3 1911551 0 500000 = true := by
  decide +kernel

private theorem partP500k15h15_4 : entry false policyP500k15h15 15 15 223645 221445 3 1896647 0 500000 = true := by
  decide +kernel

private theorem partP500k15h15_6 : entry false policyP500k15h15 15 15 221445 206259 3 1887319 0 250000 = true := by
  decide +kernel

private theorem partP500k15h15_7 : entry false policyP500k15h15 15 15 206259 198764 3 1821631 0 250000 = true := by
  decide +kernel

private theorem partP500k15h15_8 : entry false policyP500k15h15 15 15 198764 195401 3 1788321 0 250000 = true := by
  decide +kernel

private theorem partP500k15h15_9 : entry false policyP500k15h15 15 15 195401 193448 3 1773169 0 250000 = true := by
  decide +kernel

private theorem partP500k15h15_11 : entry false policyP500k15h15 15 15 193448 181449 3 1764311 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_12 : entry false policyP500k15h15 15 15 181449 170909 3 1708875 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_13 : entry false policyP500k15h15 15 15 170909 163264 3 1658647 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_14 : entry false policyP500k15h15 15 15 163264 158459 3 1621239 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_15 : entry false policyP500k15h15 15 15 158459 154596 3 1597279 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_16 : entry false policyP500k15h15 15 15 154596 151827 3 1577749 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_17 : entry false policyP500k15h15 15 15 151827 149524 3 1563601 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_18 : entry false policyP500k15h15 15 15 149524 147011 4 1551735 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_19 : entry false policyP500k15h15 15 15 147011 145426 4 1538683 0 125000 = true := by
  decide +kernel

private theorem partP500k15h15_21 : entry false policyP500k15h15 15 15 145426 133157 4 1530393 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_22 : entry false policyP500k15h15 15 15 133157 122905 4 1464629 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_23 : entry false policyP500k15h15 15 15 122905 111566 4 1407315 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_24 : entry false policyP500k15h15 15 15 111566 99175 4 1341061 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_25 : entry false policyP500k15h15 15 15 99175 89685 4 1264685 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_26 : entry false policyP500k15h15 15 15 89685 82950 4 1202901 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_27 : entry false policyP500k15h15 15 15 82950 78181 4 1157043 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_28 : entry false policyP500k15h15 15 15 78181 75050 4 1123437 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_29 : entry false policyP500k15h15 15 15 75050 72965 4 1100813 0 62500 = true := by
  decide +kernel

private theorem partP500k15h15_31 : entry false policyP500k15h15 15 15 72965 69144 5 1085483 0 31250 = true := by
  decide +kernel

private theorem partP500k15h15_32 : entry false policyP500k15h15 15 15 69144 65929 5 1056811 0 31250 = true := by
  decide +kernel

private theorem partP500k15h15_33 : entry false policyP500k15h15 15 15 65929 62984 5 1032067 0 31250 = true := by
  decide +kernel

private theorem partP500k15h15_34 : entry false policyP500k15h15 15 15 62984 60863 5 1008867 0 31250 = true := by
  decide +kernel

private theorem partP500k15h15_35 : entry false policyP500k15h15 15 15 60863 58807 5 991819 0 31250 = true := by
  decide +kernel

private theorem partP500k15h15_36 : entry false policyP500k15h15 15 15 58807 57292 5 975009 0 31250 = true := by
  decide +kernel

private theorem partP500k15h15_38 : entry false policyP500k15h15 15 15 57292 54982 5 962431 0 15625 = true := by
  decide +kernel

private theorem partP500k15h15_39 : entry false policyP500k15h15 15 15 54982 52804 5 942931 0 15625 = true := by
  decide +kernel

private theorem partP500k15h15_41 : entry false policyP500k15h15 15 15 52804 50824 5 924167 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_42 : entry false policyP500k15h15 15 15 50824 49083 5 906769 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_43 : entry false policyP500k15h15 15 15 49083 47926 5 891189 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_44 : entry false policyP500k15h15 15 15 47926 47026 5 880683 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_45 : entry false policyP500k15h15 15 15 47026 45712 4 860967733386 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_46 : entry false policyP500k15h15 15 15 45712 43493 4 866797727012 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_47 : entry false policyP500k15h15 15 15 43493 39449 4 876687715886 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_48 : entry false policyP500k15h15 15 15 39449 32224 4 894853694324 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_49 : entry false policyP500k15h15 15 15 32224 19194 4 927781650822 0 7812 = true := by
  decide +kernel

private theorem partP500k15h15_50 : entry false policyP500k15h15 15 15 19194 0 3 1044121603290 0 7812 = true := by
  decide +kernel

private theorem chainP500k15h15_41 : ChainAt false policyP500k15h15 15 15 52804 0 7812 :=
  ChainAt.cons partP500k15h15_41 (ChainAt.cons partP500k15h15_42 (ChainAt.cons partP500k15h15_43 (ChainAt.cons partP500k15h15_44 (ChainAt.cons partP500k15h15_45 (ChainAt.cons partP500k15h15_46 (ChainAt.cons partP500k15h15_47 (ChainAt.cons partP500k15h15_48 (ChainAt.cons partP500k15h15_49 (ChainAt.endAt partP500k15h15_50)))))))))

private theorem partP500k15h15_51 : entry false policyP500k15h15 15 15 52804 50396 5 905279 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_52 : entry false policyP500k15h15 15 15 50396 48629 5 883229 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_53 : entry false policyP500k15h15 15 15 48629 47213 5 866683 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_54 : entry false policyP500k15h15 15 15 47213 46186 5 853185 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_55 : entry false policyP500k15h15 15 15 46186 44864 4 834289677546 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_56 : entry false policyP500k15h15 15 15 44864 42515 4 840137670436 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_57 : entry false policyP500k15h15 15 15 42515 38348 4 850575657322 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_58 : entry false policyP500k15h15 15 15 38348 30943 4 869241632372 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_59 : entry false policyP500k15h15 15 15 30943 17573 4 902905581432 7812 15625 = true := by
  decide +kernel

private theorem partP500k15h15_60 : entry false policyP500k15h15 15 15 17573 0 3 1020629509138 7812 15625 = true := by
  decide +kernel

private theorem chainP500k15h15_51 : ChainAt false policyP500k15h15 15 15 52804 7812 15625 :=
  ChainAt.cons partP500k15h15_51 (ChainAt.cons partP500k15h15_52 (ChainAt.cons partP500k15h15_53 (ChainAt.cons partP500k15h15_54 (ChainAt.cons partP500k15h15_55 (ChainAt.cons partP500k15h15_56 (ChainAt.cons partP500k15h15_57 (ChainAt.cons partP500k15h15_58 (ChainAt.cons partP500k15h15_59 (ChainAt.endAt partP500k15h15_60)))))))))

private theorem chainP500k15h15_40 : ChainAt false policyP500k15h15 15 15 52804 0 15625 :=
  ChainAt.split (mid:=7812) (chainP500k15h15_41) (chainP500k15h15_51)

private theorem partP500k15h15_61 : entry false policyP500k15h15 15 15 57292 54438 5 926561 15625 31250 = true := by
  decide +kernel

private theorem partP500k15h15_62 : entry false policyP500k15h15 15 15 54438 51956 5 900535 15625 31250 = true := by
  decide +kernel

private theorem partP500k15h15_63 : entry false policyP500k15h15 15 15 51956 49962 5 877247 15625 31250 = true := by
  decide +kernel

private theorem partP500k15h15_65 : entry false policyP500k15h15 15 15 49962 47881 5 858061 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_66 : entry false policyP500k15h15 15 15 47881 46194 5 837547 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_67 : entry false policyP500k15h15 15 15 46194 45077 5 820523 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_68 : entry false policyP500k15h15 15 15 45077 43482 4 808887617930 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_69 : entry false policyP500k15h15 15 15 43482 40626 4 815927608278 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_70 : entry false policyP500k15h15 15 15 40626 35601 4 828601590104 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_71 : entry false policyP500k15h15 15 15 35601 26643 4 851121554898 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_72 : entry false policyP500k15h15 15 15 26643 10309 4 891991478026 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_73 : entry false policyP500k15h15 15 15 10309 0 2 238540 15625 23437 = true := by
  decide +kernel

private theorem partP500k15h15_74 : entry false policyP500k15h15 15 15 49962 46246 5 835517 23437 31250 = true := by
  decide +kernel

private theorem partP500k15h15_75 : entry false policyP500k15h15 15 15 46246 43501 5 796615 23437 31250 = true := by
  decide +kernel

private theorem partP500k15h15_76 : entry false policyP500k15h15 15 15 43501 40454 4 785625552144 23437 31250 = true := by
  decide +kernel

private theorem partP500k15h15_77 : entry false policyP500k15h15 15 15 40454 35075 4 799079530634 23437 31250 = true := by
  decide +kernel

private theorem partP500k15h15_78 : entry false policyP500k15h15 15 15 35075 25445 4 823079488060 23437 31250 = true := by
  decide +kernel

private theorem partP500k15h15_79 : entry false policyP500k15h15 15 15 25445 7868 4 866871389724 23437 31250 = true := by
  decide +kernel

private theorem chainP500k15h15_80 : ChainAt false policyP500k15h15 15 15 7868 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 7868) < 23437)

private theorem chainP500k15h15_64 : ChainAt false policyP500k15h15 15 15 49962 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partP500k15h15_65 (ChainAt.cons partP500k15h15_66 (ChainAt.cons partP500k15h15_67 (ChainAt.cons partP500k15h15_68 (ChainAt.cons partP500k15h15_69 (ChainAt.cons partP500k15h15_70 (ChainAt.cons partP500k15h15_71 (ChainAt.cons partP500k15h15_72 (ChainAt.endAt partP500k15h15_73))))))))) (ChainAt.cons partP500k15h15_74 (ChainAt.cons partP500k15h15_75 (ChainAt.cons partP500k15h15_76 (ChainAt.cons partP500k15h15_77 (ChainAt.cons partP500k15h15_78 (ChainAt.cons partP500k15h15_79 (chainP500k15h15_80)))))))

private theorem chainP500k15h15_37 : ChainAt false policyP500k15h15 15 15 57292 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP500k15h15_38 (ChainAt.cons partP500k15h15_39 (chainP500k15h15_40))) (ChainAt.cons partP500k15h15_61 (ChainAt.cons partP500k15h15_62 (ChainAt.cons partP500k15h15_63 (chainP500k15h15_64))))

private theorem partP500k15h15_81 : entry false policyP500k15h15 15 15 72965 66513 5 1027369 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_82 : entry false policyP500k15h15 15 15 66513 61128 5 971999 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_83 : entry false policyP500k15h15 15 15 61128 56649 5 923045 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_84 : entry false policyP500k15h15 15 15 56649 53107 5 880085 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_85 : entry false policyP500k15h15 15 15 53107 50135 5 844431 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_86 : entry false policyP500k15h15 15 15 50135 47701 5 813201 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_87 : entry false policyP500k15h15 15 15 47701 45870 5 786615 31250 62500 = true := by
  decide +kernel

private theorem partP500k15h15_89 : entry false policyP500k15h15 15 15 45870 43229 5 765947 31250 46875 = true := by
  decide +kernel

private theorem partP500k15h15_90 : entry false policyP500k15h15 15 15 43229 41080 5 735013 31250 46875 = true := by
  decide +kernel

private theorem partP500k15h15_91 : entry false policyP500k15h15 15 15 41080 39128 4 766157474896 31250 46875 = true := by
  decide +kernel

private theorem partP500k15h15_92 : entry false policyP500k15h15 15 15 39128 35692 4 774771458676 31250 46875 = true := by
  decide +kernel

private theorem partP500k15h15_93 : entry false policyP500k15h15 15 15 35692 29726 4 790033427602 31250 46875 = true := by
  decide +kernel

private theorem partP500k15h15_94 : entry false policyP500k15h15 15 15 29726 18527 4 546586 31250 46875 = true := by
  decide +kernel

private theorem partP500k15h15_95 : entry false policyP500k15h15 15 15 18527 0 3 291862 31250 46875 = true := by
  decide +kernel

private theorem chainP500k15h15_91 : ChainAt false policyP500k15h15 15 15 41080 31250 46875 :=
  ChainAt.cons partP500k15h15_91 (ChainAt.cons partP500k15h15_92 (ChainAt.cons partP500k15h15_93 (ChainAt.cons partP500k15h15_94 (ChainAt.endAt partP500k15h15_95))))

private theorem partP500k15h15_96 : entry false policyP500k15h15 15 15 45870 41046 5 705143 46875 62500 = true := by
  decide +kernel

private theorem partP500k15h15_97 : entry false policyP500k15h15 15 15 41046 37155 5 637755 46875 62500 = true := by
  decide +kernel

private theorem partP500k15h15_98 : entry false policyP500k15h15 15 15 37155 32563 4 723407299932 46875 62500 = true := by
  decide +kernel

private theorem partP500k15h15_99 : entry false policyP500k15h15 15 15 32563 23065 4 492194 46875 62500 = true := by
  decide +kernel

private theorem partP500k15h15_100 : entry false policyP500k15h15 15 15 23065 0 4 786494938434 46875 62500 = true := by
  decide +kernel

private theorem chainP500k15h15_98 : ChainAt false policyP500k15h15 15 15 37155 46875 62500 :=
  ChainAt.cons partP500k15h15_98 (ChainAt.cons partP500k15h15_99 (ChainAt.endAt partP500k15h15_100))

private theorem chainP500k15h15_88 : ChainAt false policyP500k15h15 15 15 45870 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP500k15h15_89 (ChainAt.cons partP500k15h15_90 (chainP500k15h15_91))) (ChainAt.cons partP500k15h15_96 (ChainAt.cons partP500k15h15_97 (chainP500k15h15_98)))

private theorem chainP500k15h15_30 : ChainAt false policyP500k15h15 15 15 72965 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP500k15h15_31 (ChainAt.cons partP500k15h15_32 (ChainAt.cons partP500k15h15_33 (ChainAt.cons partP500k15h15_34 (ChainAt.cons partP500k15h15_35 (ChainAt.cons partP500k15h15_36 (chainP500k15h15_37))))))) (ChainAt.cons partP500k15h15_81 (ChainAt.cons partP500k15h15_82 (ChainAt.cons partP500k15h15_83 (ChainAt.cons partP500k15h15_84 (ChainAt.cons partP500k15h15_85 (ChainAt.cons partP500k15h15_86 (ChainAt.cons partP500k15h15_87 (chainP500k15h15_88))))))))

private theorem chainP500k15h15_27 : ChainAt false policyP500k15h15 15 15 82950 0 62500 :=
  ChainAt.cons partP500k15h15_27 (ChainAt.cons partP500k15h15_28 (ChainAt.cons partP500k15h15_29 (chainP500k15h15_30)))

private theorem partP500k15h15_101 : entry false policyP500k15h15 15 15 145426 129474 4 1487367 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_102 : entry false policyP500k15h15 15 15 129474 111543 4 1389847 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_103 : entry false policyP500k15h15 15 15 111543 96489 4 1270315 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_104 : entry false policyP500k15h15 15 15 96489 84868 4 1159297 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_105 : entry false policyP500k15h15 15 15 84868 76753 4 1064621 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_106 : entry false policyP500k15h15 15 15 76753 71098 4 992367 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_107 : entry false policyP500k15h15 15 15 71098 67453 4 938205 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_108 : entry false policyP500k15h15 15 15 67453 64818 5 901283 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_109 : entry false policyP500k15h15 15 15 64818 62570 5 873449 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_110 : entry false policyP500k15h15 15 15 62570 60852 5 848851 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_111 : entry false policyP500k15h15 15 15 60852 58872 5 829471 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_112 : entry false policyP500k15h15 15 15 58872 57278 5 806447 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_113 : entry false policyP500k15h15 15 15 57278 55679 5 787325 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_114 : entry false policyP500k15h15 15 15 55679 53713 5 767567 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_115 : entry false policyP500k15h15 15 15 53713 51517 5 742401 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_116 : entry false policyP500k15h15 15 15 51517 48873 5 713009 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_117 : entry false policyP500k15h15 15 15 48873 46125 5 675523 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_118 : entry false policyP500k15h15 15 15 46125 42865 5 633613 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_119 : entry false policyP500k15h15 15 15 42865 38950 5 578851 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_120 : entry false policyP500k15h15 15 15 38950 34068 5 502595 62500 125000 = true := by
  decide +kernel

private theorem partP500k15h15_121 : entry false policyP500k15h15 15 15 34068 23787 4 376402 62500 125000 = true := by
  decide +kernel

private theorem chainP500k15h15_122 : ChainAt false policyP500k15h15 15 15 23787 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 23787) < 62500)

private theorem chainP500k15h15_121 : ChainAt false policyP500k15h15 15 15 34068 62500 125000 :=
  ChainAt.cons partP500k15h15_121 (chainP500k15h15_122)

private theorem chainP500k15h15_107 : ChainAt false policyP500k15h15 15 15 71098 62500 125000 :=
  ChainAt.cons partP500k15h15_107 (ChainAt.cons partP500k15h15_108 (ChainAt.cons partP500k15h15_109 (ChainAt.cons partP500k15h15_110 (ChainAt.cons partP500k15h15_111 (ChainAt.cons partP500k15h15_112 (ChainAt.cons partP500k15h15_113 (ChainAt.cons partP500k15h15_114 (ChainAt.cons partP500k15h15_115 (ChainAt.cons partP500k15h15_116 (ChainAt.cons partP500k15h15_117 (ChainAt.cons partP500k15h15_118 (ChainAt.cons partP500k15h15_119 (ChainAt.cons partP500k15h15_120 (chainP500k15h15_121))))))))))))))

private theorem chainP500k15h15_20 : ChainAt false policyP500k15h15 15 15 145426 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP500k15h15_21 (ChainAt.cons partP500k15h15_22 (ChainAt.cons partP500k15h15_23 (ChainAt.cons partP500k15h15_24 (ChainAt.cons partP500k15h15_25 (ChainAt.cons partP500k15h15_26 (chainP500k15h15_27))))))) (ChainAt.cons partP500k15h15_101 (ChainAt.cons partP500k15h15_102 (ChainAt.cons partP500k15h15_103 (ChainAt.cons partP500k15h15_104 (ChainAt.cons partP500k15h15_105 (ChainAt.cons partP500k15h15_106 (chainP500k15h15_107)))))))

private theorem chainP500k15h15_13 : ChainAt false policyP500k15h15 15 15 170909 0 125000 :=
  ChainAt.cons partP500k15h15_13 (ChainAt.cons partP500k15h15_14 (ChainAt.cons partP500k15h15_15 (ChainAt.cons partP500k15h15_16 (ChainAt.cons partP500k15h15_17 (ChainAt.cons partP500k15h15_18 (ChainAt.cons partP500k15h15_19 (chainP500k15h15_20)))))))

private theorem partP500k15h15_123 : entry false policyP500k15h15 15 15 193448 176826 3 1723903 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_124 : entry false policyP500k15h15 15 15 176826 163126 3 1630399 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_125 : entry false policyP500k15h15 15 15 163126 153103 4 1548259 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_126 : entry false policyP500k15h15 15 15 153103 141780 4 1484697 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_127 : entry false policyP500k15h15 15 15 141780 127768 4 1408683 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_128 : entry false policyP500k15h15 15 15 127768 114733 4 1307041 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_129 : entry false policyP500k15h15 15 15 114733 103477 4 1202751 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_130 : entry false policyP500k15h15 15 15 103477 92514 4 1102429 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_131 : entry false policyP500k15h15 15 15 92514 81773 4 991701 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_132 : entry false policyP500k15h15 15 15 81773 71505 4 863991 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_133 : entry false policyP500k15h15 15 15 71505 59040 5 709513 125000 250000 = true := by
  decide +kernel

private theorem partP500k15h15_134 : entry false policyP500k15h15 15 15 59040 38682 5 339501 125000 250000 = true := by
  decide +kernel

private theorem chainP500k15h15_135 : ChainAt false policyP500k15h15 15 15 38682 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 38682) < 125000)

private theorem chainP500k15h15_125 : ChainAt false policyP500k15h15 15 15 163126 125000 250000 :=
  ChainAt.cons partP500k15h15_125 (ChainAt.cons partP500k15h15_126 (ChainAt.cons partP500k15h15_127 (ChainAt.cons partP500k15h15_128 (ChainAt.cons partP500k15h15_129 (ChainAt.cons partP500k15h15_130 (ChainAt.cons partP500k15h15_131 (ChainAt.cons partP500k15h15_132 (ChainAt.cons partP500k15h15_133 (ChainAt.cons partP500k15h15_134 (chainP500k15h15_135))))))))))

private theorem chainP500k15h15_10 : ChainAt false policyP500k15h15 15 15 193448 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP500k15h15_11 (ChainAt.cons partP500k15h15_12 (chainP500k15h15_13))) (ChainAt.cons partP500k15h15_123 (ChainAt.cons partP500k15h15_124 (chainP500k15h15_125)))

private theorem partP500k15h15_136 : entry false policyP500k15h15 15 15 221445 194998 3 1844077 250000 500000 = true := by
  decide +kernel

private theorem partP500k15h15_137 : entry false policyP500k15h15 15 15 194998 183831 3 1675459 250000 500000 = true := by
  decide +kernel

private theorem partP500k15h15_138 : entry false policyP500k15h15 15 15 183831 172079 3 1596467 250000 500000 = true := by
  decide +kernel

private theorem partP500k15h15_139 : entry false policyP500k15h15 15 15 172079 154055 4 1506633 250000 500000 = true := by
  decide +kernel

private theorem partP500k15h15_140 : entry false policyP500k15h15 15 15 154055 131926 4 1350507 250000 500000 = true := by
  decide +kernel

private theorem partP500k15h15_141 : entry false policyP500k15h15 15 15 131926 105215 4 1105681 250000 500000 = true := by
  decide +kernel

private theorem chainP500k15h15_142 : ChainAt false policyP500k15h15 15 15 105215 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 105215) < 250000)

private theorem chainP500k15h15_5 : ChainAt false policyP500k15h15 15 15 221445 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP500k15h15_6 (ChainAt.cons partP500k15h15_7 (ChainAt.cons partP500k15h15_8 (ChainAt.cons partP500k15h15_9 (chainP500k15h15_10))))) (ChainAt.cons partP500k15h15_136 (ChainAt.cons partP500k15h15_137 (ChainAt.cons partP500k15h15_138 (ChainAt.cons partP500k15h15_139 (ChainAt.cons partP500k15h15_140 (ChainAt.cons partP500k15h15_141 (chainP500k15h15_142)))))))

private theorem partP500k15h15_143 : entry false policyP500k15h15 15 15 254000 213106 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP500k15h15_144 : entry false policyP500k15h15 15 15 213106 167709 4 1645077 500000 1000000 = true := by
  decide +kernel

private theorem chainP500k15h15_145 : ChainAt false policyP500k15h15 15 15 167709 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167709) < 500000)

private theorem chainP500k15h15_0 : ChainAt false policyP500k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP500k15h15_1 (ChainAt.cons partP500k15h15_2 (ChainAt.cons partP500k15h15_3 (ChainAt.cons partP500k15h15_4 (chainP500k15h15_5))))) (ChainAt.cons partP500k15h15_143 (ChainAt.cons partP500k15h15_144 (chainP500k15h15_145)))

private theorem coverP500k15h15 : Covers false policyP500k15h15 15 15 :=
  chainP500k15h15_0

theorem rangeP500k15h15 : Section false 500 537 15 15 :=
  section_of (N:=500) (M:=537) (k:=15) (H:=15) (p:=11412) (u:=97429) (P:=29751) coverP500k15h15 tollP500k15h15 gainP500k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
