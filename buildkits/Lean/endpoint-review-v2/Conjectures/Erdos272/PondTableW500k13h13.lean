module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 509, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k13h13 : Mid.Policy := ⟨500, 509, 37, 13, 9906, 95906, false⟩

private theorem gainW500k13h13 : WorstPoint.Gram.checkGain false 13 25369 500 10 = true := by
  decide +kernel

private theorem tollW500k13h13 : WorstPoint.crestToll policyW500k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k13h13_0 : entry false policyW500k13h13 13 13 254000 246327 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_1 : entry false policyW500k13h13 13 13 246327 239989 2 1990255 0 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_2 : entry false policyW500k13h13 13 13 239989 233591 2 1964549 0 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_3 : entry false policyW500k13h13 13 13 233591 229155 2 1938253 0 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_4 : entry false policyW500k13h13 13 13 229155 224818 2 1919807 0 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_5 : entry false policyW500k13h13 13 13 224818 221909 2 1901601 0 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_7 : entry false policyW500k13h13 13 13 221909 205385 2 1889291 0 332397 = true := by
  decide +kernel

private theorem partW500k13h13_8 : entry false policyW500k13h13 13 13 205385 198197 2 1817779 0 332397 = true := by
  decide +kernel

private theorem partW500k13h13_9 : entry false policyW500k13h13 13 13 198197 195259 2 1785775 0 332397 = true := by
  decide +kernel

private theorem partW500k13h13_11 : entry false policyW500k13h13 13 13 195259 183882 2 1772527 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_12 : entry false policyW500k13h13 13 13 183882 175158 3 1720261 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_13 : entry false policyW500k13h13 13 13 175158 168071 3 1679077 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_14 : entry false policyW500k13h13 13 13 168071 162807 3 1644861 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_15 : entry false policyW500k13h13 13 13 162807 159007 3 1618975 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_16 : entry false policyW500k13h13 13 13 159007 155978 3 1600029 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_17 : entry false policyW500k13h13 13 13 155978 153242 3 1584765 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_18 : entry false policyW500k13h13 13 13 153242 151697 3 1570847 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_19 : entry false policyW500k13h13 13 13 151697 149790 3 1562933 0 166198 = true := by
  decide +kernel

private theorem partW500k13h13_21 : entry false policyW500k13h13 13 13 149790 136995 3 1553111 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_22 : entry false policyW500k13h13 13 13 136995 125657 3 1485515 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_23 : entry false policyW500k13h13 13 13 125657 116019 3 1422927 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_24 : entry false policyW500k13h13 13 13 116019 103462 3 1367465 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_25 : entry false policyW500k13h13 13 13 103462 92677 3 1291623 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_26 : entry false policyW500k13h13 13 13 92677 84891 4 1222717 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_27 : entry false policyW500k13h13 13 13 84891 78205 4 1170445 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_28 : entry false policyW500k13h13 13 13 78205 72693 4 1123609 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_29 : entry false policyW500k13h13 13 13 72693 68529 4 1083467 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_30 : entry false policyW500k13h13 13 13 68529 64932 4 1052123 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_31 : entry false policyW500k13h13 13 13 64932 62066 4 1024273 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_32 : entry false policyW500k13h13 13 13 62066 59465 4 1001523 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_33 : entry false policyW500k13h13 13 13 59465 57742 4 980419 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_34 : entry false policyW500k13h13 13 13 57742 56148 4 966185 0 83099 = true := by
  decide +kernel

private theorem partW500k13h13_36 : entry false policyW500k13h13 13 13 56148 50729 4 952825 0 41549 = true := by
  decide +kernel

private theorem partW500k13h13_37 : entry false policyW500k13h13 13 13 50729 46400 4 905925 0 41549 = true := by
  decide +kernel

private theorem partW500k13h13_38 : entry false policyW500k13h13 13 13 46400 43344 4 866629 0 41549 = true := by
  decide +kernel

private theorem partW500k13h13_39 : entry false policyW500k13h13 13 13 43344 41183 4 837771 0 41549 = true := by
  decide +kernel

private theorem partW500k13h13_40 : entry false policyW500k13h13 13 13 41183 39616 4 816745 0 41549 = true := by
  decide +kernel

private theorem partW500k13h13_42 : entry false policyW500k13h13 13 13 39616 36786 4 801153 0 20774 = true := by
  decide +kernel

private theorem partW500k13h13_43 : entry false policyW500k13h13 13 13 36786 34624 4 772189 0 20774 = true := by
  decide +kernel

private theorem partW500k13h13_44 : entry false policyW500k13h13 13 13 34624 33141 4 749303 0 20774 = true := by
  decide +kernel

private theorem partW500k13h13_46 : entry false policyW500k13h13 13 13 33141 31437 4 733189 0 10387 = true := by
  decide +kernel

private theorem partW500k13h13_48 : entry false policyW500k13h13 13 13 31437 29901 4 714221 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_49 : entry false policyW500k13h13 13 13 29901 28848 4 696679 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_50 : entry false policyW500k13h13 13 13 28848 28148 4 684389 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_51 : entry false policyW500k13h13 13 13 28148 27681 4 676097 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_52 : entry false policyW500k13h13 13 13 27681 27411 4 670507 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_53 : entry false policyW500k13h13 13 13 27411 27280 4 667253 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_54 : entry false policyW500k13h13 13 13 27280 27215 4 665669 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_55 : entry false policyW500k13h13 13 13 27215 27169 4 664881 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_56 : entry false policyW500k13h13 13 13 27169 27131 4 664323 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_57 : entry false policyW500k13h13 13 13 27131 26957 4 663861 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_58 : entry false policyW500k13h13 13 13 26957 26871 4 661745 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_59 : entry false policyW500k13h13 13 13 26871 26833 4 660697 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_60 : entry false policyW500k13h13 13 13 26833 26813 4 660233 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_61 : entry false policyW500k13h13 13 13 26813 26798 4 659989 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_62 : entry false policyW500k13h13 13 13 26798 26786 4 659805 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_63 : entry false policyW500k13h13 13 13 26786 26780 4 659659 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_64 : entry false policyW500k13h13 13 13 26780 26778 4 659585 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_65 : entry false policyW500k13h13 13 13 26778 26777 4 659561 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_66 : entry false policyW500k13h13 13 13 26777 26776 4 659549 0 5193 = true := by
  decide +kernel

private theorem partW500k13h13_68 : entry false policyW500k13h13 13 13 26776 26151 4 981385640920 0 2596 = true := by
  decide +kernel

private theorem partW500k13h13_69 : entry false policyW500k13h13 13 13 26151 24740 4 984355636206 0 2596 = true := by
  decide +kernel

private theorem partW500k13h13_70 : entry false policyW500k13h13 13 13 24740 21524 4 991079625238 0 2596 = true := by
  decide +kernel

private theorem partW500k13h13_71 : entry false policyW500k13h13 13 13 21524 14014 4 1006505598348 0 2596 = true := by
  decide +kernel

private theorem partW500k13h13_72 : entry false policyW500k13h13 13 13 14014 0 3 1092665571188 0 2596 = true := by
  decide +kernel

private theorem chainW500k13h13_69 : ChainAt false policyW500k13h13 13 13 26151 0 2596 :=
  ChainAt.cons partW500k13h13_69 (ChainAt.cons partW500k13h13_70 (ChainAt.cons partW500k13h13_71 (ChainAt.endAt partW500k13h13_72)))

private theorem partW500k13h13_73 : entry false policyW500k13h13 13 13 26776 25727 4 971049619736 2596 5193 = true := by
  decide +kernel

private theorem partW500k13h13_74 : entry false policyW500k13h13 13 13 25727 23394 4 976027611432 2596 5193 = true := by
  decide +kernel

private theorem partW500k13h13_75 : entry false policyW500k13h13 13 13 23394 18001 4 987149591952 2596 5193 = true := by
  decide +kernel

private theorem partW500k13h13_76 : entry false policyW500k13h13 13 13 18001 5172 4 1013145540324 2596 5193 = true := by
  decide +kernel

private theorem partW500k13h13_77 : entry false policyW500k13h13 13 13 5172 0 2 259212 2596 5193 = true := by
  decide +kernel

private theorem chainW500k13h13_74 : ChainAt false policyW500k13h13 13 13 25727 2596 5193 :=
  ChainAt.cons partW500k13h13_74 (ChainAt.cons partW500k13h13_75 (ChainAt.cons partW500k13h13_76 (ChainAt.endAt partW500k13h13_77)))

private theorem chainW500k13h13_67 : ChainAt false policyW500k13h13 13 13 26776 0 5193 :=
  ChainAt.split (mid:=2596) (ChainAt.cons partW500k13h13_68 (chainW500k13h13_69)) (ChainAt.cons partW500k13h13_73 (chainW500k13h13_74))

private theorem chainW500k13h13_55 : ChainAt false policyW500k13h13 13 13 27215 0 5193 :=
  ChainAt.cons partW500k13h13_55 (ChainAt.cons partW500k13h13_56 (ChainAt.cons partW500k13h13_57 (ChainAt.cons partW500k13h13_58 (ChainAt.cons partW500k13h13_59 (ChainAt.cons partW500k13h13_60 (ChainAt.cons partW500k13h13_61 (ChainAt.cons partW500k13h13_62 (ChainAt.cons partW500k13h13_63 (ChainAt.cons partW500k13h13_64 (ChainAt.cons partW500k13h13_65 (ChainAt.cons partW500k13h13_66 (chainW500k13h13_67))))))))))))

private theorem partW500k13h13_78 : entry false policyW500k13h13 13 13 31437 29824 4 694767 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_79 : entry false policyW500k13h13 13 13 29824 28691 4 675501 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_80 : entry false policyW500k13h13 13 13 28691 27926 4 661623 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_81 : entry false policyW500k13h13 13 13 27926 27414 4 652083 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_82 : entry false policyW500k13h13 13 13 27414 27112 4 645617 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_83 : entry false policyW500k13h13 13 13 27112 26785 4 641771 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_84 : entry false policyW500k13h13 13 13 26785 26114 4 960681598260 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_85 : entry false policyW500k13h13 13 13 26114 24630 4 963855592746 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_86 : entry false policyW500k13h13 13 13 24630 21200 4 970899580124 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_87 : entry false policyW500k13h13 13 13 21200 13219 4 987295548358 5193 10387 = true := by
  decide +kernel

private theorem partW500k13h13_88 : entry false policyW500k13h13 13 13 13219 0 3 1075549503328 5193 10387 = true := by
  decide +kernel

private theorem chainW500k13h13_85 : ChainAt false policyW500k13h13 13 13 26114 5193 10387 :=
  ChainAt.cons partW500k13h13_85 (ChainAt.cons partW500k13h13_86 (ChainAt.cons partW500k13h13_87 (ChainAt.endAt partW500k13h13_88)))

private theorem chainW500k13h13_47 : ChainAt false policyW500k13h13 13 13 31437 0 10387 :=
  ChainAt.split (mid:=5193) (ChainAt.cons partW500k13h13_48 (ChainAt.cons partW500k13h13_49 (ChainAt.cons partW500k13h13_50 (ChainAt.cons partW500k13h13_51 (ChainAt.cons partW500k13h13_52 (ChainAt.cons partW500k13h13_53 (ChainAt.cons partW500k13h13_54 (chainW500k13h13_55)))))))) (ChainAt.cons partW500k13h13_78 (ChainAt.cons partW500k13h13_79 (ChainAt.cons partW500k13h13_80 (ChainAt.cons partW500k13h13_81 (ChainAt.cons partW500k13h13_82 (ChainAt.cons partW500k13h13_83 (ChainAt.cons partW500k13h13_84 (chainW500k13h13_85))))))))

private theorem partW500k13h13_89 : entry false policyW500k13h13 13 13 33141 31264 4 694799 10387 20774 = true := by
  decide +kernel

private theorem partW500k13h13_91 : entry false policyW500k13h13 13 13 31264 29479 4 671965 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_92 : entry false policyW500k13h13 13 13 29479 28271 4 649475 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_93 : entry false policyW500k13h13 13 13 28271 27491 4 633783 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_94 : entry false policyW500k13h13 13 13 27491 27017 4 623431 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_95 : entry false policyW500k13h13 13 13 27017 25811 4 938983556034 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_96 : entry false policyW500k13h13 13 13 25811 23111 4 944667545168 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_97 : entry false policyW500k13h13 13 13 23111 16813 4 957465519066 10387 15580 = true := by
  decide +kernel

private theorem partW500k13h13_98 : entry false policyW500k13h13 13 13 16813 1696 4 987699445148 10387 15580 = true := by
  decide +kernel

private theorem chainW500k13h13_99 : ChainAt false policyW500k13h13 13 13 1696 10387 15580 :=
  ChainAt.close (by decide +kernel : min 15580 (Maple.exteriorCost 1696) < 10387)

private theorem chainW500k13h13_98 : ChainAt false policyW500k13h13 13 13 16813 10387 15580 :=
  ChainAt.cons partW500k13h13_98 (chainW500k13h13_99)

private theorem partW500k13h13_100 : entry false policyW500k13h13 13 13 31264 29281 4 649803 15580 20774 = true := by
  decide +kernel

private theorem partW500k13h13_101 : entry false policyW500k13h13 13 13 29281 27995 4 623381 15580 20774 = true := by
  decide +kernel

private theorem partW500k13h13_102 : entry false policyW500k13h13 13 13 27995 27135 4 605593 15580 20774 = true := by
  decide +kernel

private theorem partW500k13h13_103 : entry false policyW500k13h13 13 13 27135 25289 4 917895511272 15580 20774 = true := by
  decide +kernel

private theorem partW500k13h13_104 : entry false policyW500k13h13 13 13 25289 20960 4 926567492778 15580 20774 = true := by
  decide +kernel

private theorem partW500k13h13_105 : entry false policyW500k13h13 13 13 20960 10717 4 947081443340 15580 20774 = true := by
  decide +kernel

private theorem partW500k13h13_106 : entry false policyW500k13h13 13 13 10717 0 2 254800 15580 20774 = true := by
  decide +kernel

private theorem chainW500k13h13_90 : ChainAt false policyW500k13h13 13 13 31264 10387 20774 :=
  ChainAt.split (mid:=15580) (ChainAt.cons partW500k13h13_91 (ChainAt.cons partW500k13h13_92 (ChainAt.cons partW500k13h13_93 (ChainAt.cons partW500k13h13_94 (ChainAt.cons partW500k13h13_95 (ChainAt.cons partW500k13h13_96 (ChainAt.cons partW500k13h13_97 (chainW500k13h13_98)))))))) (ChainAt.cons partW500k13h13_100 (ChainAt.cons partW500k13h13_101 (ChainAt.cons partW500k13h13_102 (ChainAt.cons partW500k13h13_103 (ChainAt.cons partW500k13h13_104 (ChainAt.cons partW500k13h13_105 (ChainAt.endAt partW500k13h13_106)))))))

private theorem chainW500k13h13_45 : ChainAt false policyW500k13h13 13 13 33141 0 20774 :=
  ChainAt.split (mid:=10387) (ChainAt.cons partW500k13h13_46 (chainW500k13h13_47)) (ChainAt.cons partW500k13h13_89 (chainW500k13h13_90))

private theorem partW500k13h13_107 : entry false policyW500k13h13 13 13 39616 34924 4 731671 20774 41549 = true := by
  decide +kernel

private theorem partW500k13h13_108 : entry false policyW500k13h13 13 13 34924 31400 4 674497 20774 41549 = true := by
  decide +kernel

private theorem partW500k13h13_109 : entry false policyW500k13h13 13 13 31400 29100 4 627871 20774 41549 = true := by
  decide +kernel

private theorem partW500k13h13_110 : entry false policyW500k13h13 13 13 29100 27504 4 595307 20774 41549 = true := by
  decide +kernel

private theorem partW500k13h13_112 : entry false policyW500k13h13 13 13 27504 25556 4 571525 20774 31161 = true := by
  decide +kernel

private theorem partW500k13h13_113 : entry false policyW500k13h13 13 13 25556 21227 4 904805445752 20774 31161 = true := by
  decide +kernel

private theorem partW500k13h13_114 : entry false policyW500k13h13 13 13 21227 10928 4 925223390300 20774 31161 = true := by
  decide +kernel

private theorem partW500k13h13_115 : entry false policyW500k13h13 13 13 10928 0 2 1074721223162 20774 31161 = true := by
  decide +kernel

private theorem partW500k13h13_116 : entry false policyW500k13h13 13 13 27504 24016 4 854943363468 31161 41549 = true := by
  decide +kernel

private theorem partW500k13h13_117 : entry false policyW500k13h13 13 13 24016 15652 4 871163311114 31161 41549 = true := by
  decide +kernel

private theorem partW500k13h13_118 : entry false policyW500k13h13 13 13 15652 0 2 1008285146516 31161 41549 = true := by
  decide +kernel

private theorem chainW500k13h13_111 : ChainAt false policyW500k13h13 13 13 27504 20774 41549 :=
  ChainAt.split (mid:=31161) (ChainAt.cons partW500k13h13_112 (ChainAt.cons partW500k13h13_113 (ChainAt.cons partW500k13h13_114 (ChainAt.endAt partW500k13h13_115)))) (ChainAt.cons partW500k13h13_116 (ChainAt.cons partW500k13h13_117 (ChainAt.endAt partW500k13h13_118)))

private theorem chainW500k13h13_41 : ChainAt false policyW500k13h13 13 13 39616 0 41549 :=
  ChainAt.split (mid:=20774) (ChainAt.cons partW500k13h13_42 (ChainAt.cons partW500k13h13_43 (ChainAt.cons partW500k13h13_44 (chainW500k13h13_45)))) (ChainAt.cons partW500k13h13_107 (ChainAt.cons partW500k13h13_108 (ChainAt.cons partW500k13h13_109 (ChainAt.cons partW500k13h13_110 (chainW500k13h13_111)))))

private theorem partW500k13h13_119 : entry false policyW500k13h13 13 13 56148 47589 4 844989 41549 83099 = true := by
  decide +kernel

private theorem partW500k13h13_120 : entry false policyW500k13h13 13 13 47589 41415 4 748355 41549 83099 = true := by
  decide +kernel

private theorem partW500k13h13_121 : entry false policyW500k13h13 13 13 41415 37062 4 668749 41549 83099 = true := by
  decide +kernel

private theorem partW500k13h13_122 : entry false policyW500k13h13 13 13 37062 33088 4 605309 41549 83099 = true := by
  decide +kernel

private theorem partW500k13h13_123 : entry false policyW500k13h13 13 13 33088 28735 4 539677 41549 83099 = true := by
  decide +kernel

private theorem partW500k13h13_124 : entry false policyW500k13h13 13 13 28735 24574 4 454533 41549 83099 = true := by
  decide +kernel

private theorem partW500k13h13_125 : entry false policyW500k13h13 13 13 24574 13181 4 827935176220 41549 83099 = true := by
  decide +kernel

private theorem chainW500k13h13_126 : ChainAt false policyW500k13h13 13 13 13181 41549 83099 :=
  ChainAt.close (by decide +kernel : min 83099 (Maple.exteriorCost 13181) < 41549)

private theorem chainW500k13h13_124 : ChainAt false policyW500k13h13 13 13 28735 41549 83099 :=
  ChainAt.cons partW500k13h13_124 (ChainAt.cons partW500k13h13_125 (chainW500k13h13_126))

private theorem chainW500k13h13_35 : ChainAt false policyW500k13h13 13 13 56148 0 83099 :=
  ChainAt.split (mid:=41549) (ChainAt.cons partW500k13h13_36 (ChainAt.cons partW500k13h13_37 (ChainAt.cons partW500k13h13_38 (ChainAt.cons partW500k13h13_39 (ChainAt.cons partW500k13h13_40 (chainW500k13h13_41)))))) (ChainAt.cons partW500k13h13_119 (ChainAt.cons partW500k13h13_120 (ChainAt.cons partW500k13h13_121 (ChainAt.cons partW500k13h13_122 (ChainAt.cons partW500k13h13_123 (chainW500k13h13_124))))))

private theorem chainW500k13h13_27 : ChainAt false policyW500k13h13 13 13 84891 0 83099 :=
  ChainAt.cons partW500k13h13_27 (ChainAt.cons partW500k13h13_28 (ChainAt.cons partW500k13h13_29 (ChainAt.cons partW500k13h13_30 (ChainAt.cons partW500k13h13_31 (ChainAt.cons partW500k13h13_32 (ChainAt.cons partW500k13h13_33 (ChainAt.cons partW500k13h13_34 (chainW500k13h13_35))))))))

private theorem partW500k13h13_127 : entry false policyW500k13h13 13 13 149790 133168 3 1497651 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_128 : entry false policyW500k13h13 13 13 133168 113280 3 1393295 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_129 : entry false policyW500k13h13 13 13 113280 97031 3 1255317 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_130 : entry false policyW500k13h13 13 13 97031 85669 4 1127927 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_131 : entry false policyW500k13h13 13 13 85669 75433 4 1027665 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_132 : entry false policyW500k13h13 13 13 75433 66390 4 926023 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_133 : entry false policyW500k13h13 13 13 66390 56314 4 823173 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_134 : entry false policyW500k13h13 13 13 56314 45106 4 684867 83099 166198 = true := by
  decide +kernel

private theorem partW500k13h13_135 : entry false policyW500k13h13 13 13 45106 32000 4 461933 83099 166198 = true := by
  decide +kernel

private theorem chainW500k13h13_136 : ChainAt false policyW500k13h13 13 13 32000 83099 166198 :=
  ChainAt.close (by decide +kernel : min 166198 (Maple.exteriorCost 32000) < 83099)

private theorem chainW500k13h13_133 : ChainAt false policyW500k13h13 13 13 66390 83099 166198 :=
  ChainAt.cons partW500k13h13_133 (ChainAt.cons partW500k13h13_134 (ChainAt.cons partW500k13h13_135 (chainW500k13h13_136)))

private theorem chainW500k13h13_20 : ChainAt false policyW500k13h13 13 13 149790 0 166198 :=
  ChainAt.split (mid:=83099) (ChainAt.cons partW500k13h13_21 (ChainAt.cons partW500k13h13_22 (ChainAt.cons partW500k13h13_23 (ChainAt.cons partW500k13h13_24 (ChainAt.cons partW500k13h13_25 (ChainAt.cons partW500k13h13_26 (chainW500k13h13_27))))))) (ChainAt.cons partW500k13h13_127 (ChainAt.cons partW500k13h13_128 (ChainAt.cons partW500k13h13_129 (ChainAt.cons partW500k13h13_130 (ChainAt.cons partW500k13h13_131 (ChainAt.cons partW500k13h13_132 (chainW500k13h13_133)))))))

private theorem chainW500k13h13_13 : ChainAt false policyW500k13h13 13 13 175158 0 166198 :=
  ChainAt.cons partW500k13h13_13 (ChainAt.cons partW500k13h13_14 (ChainAt.cons partW500k13h13_15 (ChainAt.cons partW500k13h13_16 (ChainAt.cons partW500k13h13_17 (ChainAt.cons partW500k13h13_18 (ChainAt.cons partW500k13h13_19 (chainW500k13h13_20)))))))

private theorem partW500k13h13_137 : entry false policyW500k13h13 13 13 195259 178406 3 1717633 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_138 : entry false policyW500k13h13 13 13 178406 163544 3 1616225 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_139 : entry false policyW500k13h13 13 13 163544 150784 3 1519603 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_140 : entry false policyW500k13h13 13 13 150784 132952 3 1429849 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_141 : entry false policyW500k13h13 13 13 132952 115228 3 1290359 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_142 : entry false policyW500k13h13 13 13 115228 98022 3 1127683 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_143 : entry false policyW500k13h13 13 13 98022 78758 4 928377 166198 332397 = true := by
  decide +kernel

private theorem partW500k13h13_144 : entry false policyW500k13h13 13 13 78758 50246 4 539959 166198 332397 = true := by
  decide +kernel

private theorem chainW500k13h13_145 : ChainAt false policyW500k13h13 13 13 50246 166198 332397 :=
  ChainAt.close (by decide +kernel : min 332397 (Maple.exteriorCost 50246) < 166198)

private theorem chainW500k13h13_139 : ChainAt false policyW500k13h13 13 13 163544 166198 332397 :=
  ChainAt.cons partW500k13h13_139 (ChainAt.cons partW500k13h13_140 (ChainAt.cons partW500k13h13_141 (ChainAt.cons partW500k13h13_142 (ChainAt.cons partW500k13h13_143 (ChainAt.cons partW500k13h13_144 (chainW500k13h13_145))))))

private theorem chainW500k13h13_10 : ChainAt false policyW500k13h13 13 13 195259 0 332397 :=
  ChainAt.split (mid:=166198) (ChainAt.cons partW500k13h13_11 (ChainAt.cons partW500k13h13_12 (chainW500k13h13_13))) (ChainAt.cons partW500k13h13_137 (ChainAt.cons partW500k13h13_138 (chainW500k13h13_139)))

private theorem partW500k13h13_146 : entry false policyW500k13h13 13 13 221909 192417 3 1824491 332397 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_147 : entry false policyW500k13h13 13 13 192417 167061 3 1597937 332397 1000000 = true := by
  decide +kernel

private theorem partW500k13h13_148 : entry false policyW500k13h13 13 13 167061 132105 3 1344889 332397 1000000 = true := by
  decide +kernel

private theorem chainW500k13h13_149 : ChainAt false policyW500k13h13 13 13 132105 332397 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 132105) < 332397)

private theorem chainW500k13h13_6 : ChainAt false policyW500k13h13 13 13 221909 0 1000000 :=
  ChainAt.split (mid:=332397) (ChainAt.cons partW500k13h13_7 (ChainAt.cons partW500k13h13_8 (ChainAt.cons partW500k13h13_9 (chainW500k13h13_10)))) (ChainAt.cons partW500k13h13_146 (ChainAt.cons partW500k13h13_147 (ChainAt.cons partW500k13h13_148 (chainW500k13h13_149))))

private theorem coverW500k13h13 : Covers false policyW500k13h13 13 13 :=
  ChainAt.cons partW500k13h13_0 (ChainAt.cons partW500k13h13_1 (ChainAt.cons partW500k13h13_2 (ChainAt.cons partW500k13h13_3 (ChainAt.cons partW500k13h13_4 (ChainAt.cons partW500k13h13_5 (chainW500k13h13_6))))))

theorem rangeW500k13h13 : Section false 500 509 13 13 :=
  section_of (N:=500) (M:=509) (k:=13) (H:=13) (p:=9906) (u:=95906) (P:=25369) coverW500k13h13 tollW500k13h13 gainW500k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
