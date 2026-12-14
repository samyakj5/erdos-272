module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 744 to 747, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW744k19h19 : Mid.Policy := ⟨744, 747, 8, 5, 8884, 98179, false⟩

private theorem gainW744k19h19 : WorstPoint.Gram.checkGain false 19 41593 744 4 = true := by
  decide +kernel

private theorem tollW744k19h19 : WorstPoint.hitToll policyW744k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW744k19h19_0 : entry false policyW744k19h19 19 19 254000 137463 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_1 : entry false policyW744k19h19 19 19 137463 118151 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_2 : entry false policyW744k19h19 19 19 118151 103041 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_3 : entry false policyW744k19h19 19 19 103041 93558 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_4 : entry false policyW744k19h19 19 19 93558 87836 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_5 : entry false policyW744k19h19 19 19 87836 84637 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_6 : entry false policyW744k19h19 19 19 84637 82411 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_7 : entry false policyW744k19h19 19 19 82411 79428 5 1295987 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_8 : entry false policyW744k19h19 19 19 79428 77065 5 1199757 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_9 : entry false policyW744k19h19 19 19 77065 75329 5 1158183 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_10 : entry false policyW744k19h19 19 19 75329 74261 5 1133141 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_11 : entry false policyW744k19h19 19 19 74261 73619 5 1119205 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_12 : entry false policyW744k19h19 19 19 73619 73154 5 1111255 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_13 : entry false policyW744k19h19 19 19 73154 72856 5 1105671 0 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_15 : entry false policyW744k19h19 19 19 72856 68605 5 1102163 0 79115 = true := by
  decide +kernel

private theorem partW744k19h19_16 : entry false policyW744k19h19 19 19 68605 66082 5 1056993 0 79115 = true := by
  decide +kernel

private theorem partW744k19h19_17 : entry false policyW744k19h19 19 19 66082 64612 5 1033413 0 79115 = true := by
  decide +kernel

private theorem partW744k19h19_18 : entry false policyW744k19h19 19 19 64612 63530 5 1020501 0 79115 = true := by
  decide +kernel

private theorem partW744k19h19_19 : entry false policyW744k19h19 19 19 63530 62959 5 1011329 0 79115 = true := by
  decide +kernel

private theorem partW744k19h19_20 : entry false policyW744k19h19 19 19 62959 62667 5 1006595 0 79115 = true := by
  decide +kernel

private theorem partW744k19h19_22 : entry false policyW744k19h19 19 19 62667 60369 5 1004199 0 39557 = true := by
  decide +kernel

private theorem partW744k19h19_23 : entry false policyW744k19h19 19 19 60369 59053 5 985607 0 39557 = true := by
  decide +kernel

private theorem partW744k19h19_24 : entry false policyW744k19h19 19 19 59053 58343 5 974835 0 39557 = true := by
  decide +kernel

private theorem partW744k19h19_25 : entry false policyW744k19h19 19 19 58343 57956 5 968973 0 39557 = true := by
  decide +kernel

private theorem partW744k19h19_26 : entry false policyW744k19h19 19 19 57956 57722 5 965765 0 39557 = true := by
  decide +kernel

private theorem partW744k19h19_28 : entry false policyW744k19h19 19 19 57722 56359 5 963819 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_29 : entry false policyW744k19h19 19 19 56359 54416 5 952404 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_30 : entry false policyW744k19h19 19 19 54416 51150 5 935890 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_31 : entry false policyW744k19h19 19 19 51150 45719 5 907456 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_32 : entry false policyW744k19h19 19 19 45719 36424 5 858082 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_33 : entry false policyW744k19h19 19 19 36424 19595 4 766204 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_34 : entry false policyW744k19h19 19 19 19595 0 3 562730 0 19778 = true := by
  decide +kernel

private theorem partW744k19h19_35 : entry false policyW744k19h19 19 19 57722 57160 5 963819 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_36 : entry false policyW744k19h19 19 19 57160 56481 5 959128 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_37 : entry false policyW744k19h19 19 19 56481 55371 5 953430 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_38 : entry false policyW744k19h19 19 19 55371 53506 5 944042 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_39 : entry false policyW744k19h19 19 19 53506 50390 5 928056 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_40 : entry false policyW744k19h19 19 19 50390 45096 5 900710 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_41 : entry false policyW744k19h19 19 19 45096 35965 5 852234 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_42 : entry false policyW744k19h19 19 19 35965 19228 4 761378 19778 39557 = true := by
  decide +kernel

private theorem partW744k19h19_43 : entry false policyW744k19h19 19 19 19228 0 3 557462 19778 39557 = true := by
  decide +kernel

private theorem chainW744k19h19_27 : ChainAt false policyW744k19h19 19 19 57722 0 39557 :=
  ChainAt.split (mid:=19778) (ChainAt.cons partW744k19h19_28 (ChainAt.cons partW744k19h19_29 (ChainAt.cons partW744k19h19_30 (ChainAt.cons partW744k19h19_31 (ChainAt.cons partW744k19h19_32 (ChainAt.cons partW744k19h19_33 (ChainAt.endAt partW744k19h19_34))))))) (ChainAt.cons partW744k19h19_35 (ChainAt.cons partW744k19h19_36 (ChainAt.cons partW744k19h19_37 (ChainAt.cons partW744k19h19_38 (ChainAt.cons partW744k19h19_39 (ChainAt.cons partW744k19h19_40 (ChainAt.cons partW744k19h19_41 (ChainAt.cons partW744k19h19_42 (ChainAt.endAt partW744k19h19_43)))))))))

private theorem partW744k19h19_44 : entry false policyW744k19h19 19 19 62667 61864 5 1004199 39557 79115 = true := by
  decide +kernel

private theorem partW744k19h19_45 : entry false policyW744k19h19 19 19 61864 61372 5 997701 39557 79115 = true := by
  decide +kernel

private theorem partW744k19h19_46 : entry false policyW744k19h19 19 19 61372 61103 5 993737 39557 79115 = true := by
  decide +kernel

private theorem partW744k19h19_48 : entry false policyW744k19h19 19 19 61103 59695 5 991563 39557 59336 = true := by
  decide +kernel

private theorem partW744k19h19_49 : entry false policyW744k19h19 19 19 59695 58878 5 980105 39557 59336 = true := by
  decide +kernel

private theorem partW744k19h19_50 : entry false policyW744k19h19 19 19 58878 58402 5 973393 39557 59336 = true := by
  decide +kernel

private theorem partW744k19h19_51 : entry false policyW744k19h19 19 19 58402 58143 5 969463 39557 59336 = true := by
  decide +kernel

private theorem partW744k19h19_53 : entry false policyW744k19h19 19 19 58143 57188 5 967317 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_54 : entry false policyW744k19h19 19 19 57188 56338 5 959362 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_55 : entry false policyW744k19h19 19 19 56338 54976 5 952226 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_56 : entry false policyW744k19h19 19 19 54976 52682 5 940680 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_57 : entry false policyW744k19h19 19 19 52682 48796 5 920904 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_58 : entry false policyW744k19h19 19 19 48796 42146 5 886394 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_59 : entry false policyW744k19h19 19 19 42146 30441 5 823980 39557 49446 = true := by
  decide +kernel

private theorem partW744k19h19_60 : entry false policyW744k19h19 19 19 30441 8044 4 700694 39557 49446 = true := by
  decide +kernel

private theorem chainW744k19h19_61 : ChainAt false policyW744k19h19 19 19 8044 39557 49446 :=
  ChainAt.close (by decide +kernel : min 49446 (Maple.exteriorCost 8044) < 39557)

private theorem partW744k19h19_62 : entry false policyW744k19h19 19 19 58143 57416 5 967317 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_63 : entry false policyW744k19h19 19 19 57416 56918 5 961266 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_64 : entry false policyW744k19h19 19 19 56918 56120 5 957100 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_65 : entry false policyW744k19h19 19 19 56120 54769 5 950388 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_66 : entry false policyW744k19h19 19 19 54769 52504 5 938912 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_67 : entry false policyW744k19h19 19 19 52504 48639 5 919352 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_68 : entry false policyW744k19h19 19 19 48639 41927 5 884972 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_69 : entry false policyW744k19h19 19 19 41927 30057 5 821844 49446 59336 = true := by
  decide +kernel

private theorem partW744k19h19_70 : entry false policyW744k19h19 19 19 30057 6930 4 696280 49446 59336 = true := by
  decide +kernel

private theorem chainW744k19h19_71 : ChainAt false policyW744k19h19 19 19 6930 49446 59336 :=
  ChainAt.close (by decide +kernel : min 59336 (Maple.exteriorCost 6930) < 49446)

private theorem chainW744k19h19_52 : ChainAt false policyW744k19h19 19 19 58143 39557 59336 :=
  ChainAt.split (mid:=49446) (ChainAt.cons partW744k19h19_53 (ChainAt.cons partW744k19h19_54 (ChainAt.cons partW744k19h19_55 (ChainAt.cons partW744k19h19_56 (ChainAt.cons partW744k19h19_57 (ChainAt.cons partW744k19h19_58 (ChainAt.cons partW744k19h19_59 (ChainAt.cons partW744k19h19_60 (chainW744k19h19_61))))))))) (ChainAt.cons partW744k19h19_62 (ChainAt.cons partW744k19h19_63 (ChainAt.cons partW744k19h19_64 (ChainAt.cons partW744k19h19_65 (ChainAt.cons partW744k19h19_66 (ChainAt.cons partW744k19h19_67 (ChainAt.cons partW744k19h19_68 (ChainAt.cons partW744k19h19_69 (ChainAt.cons partW744k19h19_70 (chainW744k19h19_71))))))))))

private theorem chainW744k19h19_49 : ChainAt false policyW744k19h19 19 19 59695 39557 59336 :=
  ChainAt.cons partW744k19h19_49 (ChainAt.cons partW744k19h19_50 (ChainAt.cons partW744k19h19_51 (chainW744k19h19_52)))

private theorem partW744k19h19_72 : entry false policyW744k19h19 19 19 61103 60144 5 991563 59336 79115 = true := by
  decide +kernel

private theorem partW744k19h19_73 : entry false policyW744k19h19 19 19 60144 59567 5 983773 59336 79115 = true := by
  decide +kernel

private theorem partW744k19h19_74 : entry false policyW744k19h19 19 19 59567 59210 5 979057 59336 79115 = true := by
  decide +kernel

private theorem partW744k19h19_76 : entry false policyW744k19h19 19 19 59210 58204 5 976127 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_77 : entry false policyW744k19h19 19 19 58204 57599 5 967823 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_78 : entry false policyW744k19h19 19 19 57599 57213 5 962793 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_79 : entry false policyW744k19h19 19 19 57213 56719 5 959570 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_80 : entry false policyW744k19h19 19 19 56719 55913 5 955432 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_81 : entry false policyW744k19h19 19 19 55913 54546 5 948638 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_82 : entry false policyW744k19h19 19 19 54546 52196 5 937004 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_83 : entry false policyW744k19h19 19 19 52196 48191 5 916658 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_84 : entry false policyW744k19h19 19 19 48191 41170 5 880898 59336 69225 = true := by
  decide +kernel

private theorem partW744k19h19_85 : entry false policyW744k19h19 19 19 41170 28389 5 814416 59336 69225 = true := by
  decide +kernel

private theorem chainW744k19h19_86 : ChainAt false policyW744k19h19 19 19 28389 59336 69225 :=
  ChainAt.close (by decide +kernel : min 69225 (Maple.exteriorCost 28389) < 59336)

private theorem partW744k19h19_87 : entry false policyW744k19h19 19 19 59210 58309 5 976127 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_88 : entry false policyW744k19h19 19 19 58309 57722 5 968693 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_89 : entry false policyW744k19h19 19 19 57722 57367 5 963819 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_90 : entry false policyW744k19h19 19 19 57367 57054 5 960858 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_91 : entry false policyW744k19h19 19 19 57054 56507 5 958240 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_92 : entry false policyW744k19h19 19 19 56507 55596 5 953650 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_93 : entry false policyW744k19h19 19 19 55596 54045 5 945954 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_94 : entry false policyW744k19h19 19 19 54045 51349 5 932704 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_95 : entry false policyW744k19h19 19 19 51349 46638 5 909214 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_96 : entry false policyW744k19h19 19 19 46638 38250 5 866634 69225 79115 = true := by
  decide +kernel

private theorem partW744k19h19_97 : entry false policyW744k19h19 19 19 38250 21821 5 785106 69225 79115 = true := by
  decide +kernel

private theorem chainW744k19h19_98 : ChainAt false policyW744k19h19 19 19 21821 69225 79115 :=
  ChainAt.close (by decide +kernel : min 79115 (Maple.exteriorCost 21821) < 69225)

private theorem chainW744k19h19_75 : ChainAt false policyW744k19h19 19 19 59210 59336 79115 :=
  ChainAt.split (mid:=69225) (ChainAt.cons partW744k19h19_76 (ChainAt.cons partW744k19h19_77 (ChainAt.cons partW744k19h19_78 (ChainAt.cons partW744k19h19_79 (ChainAt.cons partW744k19h19_80 (ChainAt.cons partW744k19h19_81 (ChainAt.cons partW744k19h19_82 (ChainAt.cons partW744k19h19_83 (ChainAt.cons partW744k19h19_84 (ChainAt.cons partW744k19h19_85 (chainW744k19h19_86))))))))))) (ChainAt.cons partW744k19h19_87 (ChainAt.cons partW744k19h19_88 (ChainAt.cons partW744k19h19_89 (ChainAt.cons partW744k19h19_90 (ChainAt.cons partW744k19h19_91 (ChainAt.cons partW744k19h19_92 (ChainAt.cons partW744k19h19_93 (ChainAt.cons partW744k19h19_94 (ChainAt.cons partW744k19h19_95 (ChainAt.cons partW744k19h19_96 (ChainAt.cons partW744k19h19_97 (chainW744k19h19_98))))))))))))

private theorem chainW744k19h19_73 : ChainAt false policyW744k19h19 19 19 60144 59336 79115 :=
  ChainAt.cons partW744k19h19_73 (ChainAt.cons partW744k19h19_74 (chainW744k19h19_75))

private theorem chainW744k19h19_47 : ChainAt false policyW744k19h19 19 19 61103 39557 79115 :=
  ChainAt.split (mid:=59336) (ChainAt.cons partW744k19h19_48 (chainW744k19h19_49)) (ChainAt.cons partW744k19h19_72 (chainW744k19h19_73))

private theorem chainW744k19h19_21 : ChainAt false policyW744k19h19 19 19 62667 0 79115 :=
  ChainAt.split (mid:=39557) (ChainAt.cons partW744k19h19_22 (ChainAt.cons partW744k19h19_23 (ChainAt.cons partW744k19h19_24 (ChainAt.cons partW744k19h19_25 (ChainAt.cons partW744k19h19_26 (chainW744k19h19_27)))))) (ChainAt.cons partW744k19h19_44 (ChainAt.cons partW744k19h19_45 (ChainAt.cons partW744k19h19_46 (chainW744k19h19_47))))

private theorem partW744k19h19_99 : entry false policyW744k19h19 19 19 72856 71417 5 1102163 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_100 : entry false policyW744k19h19 19 19 71417 70197 5 1085937 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_101 : entry false policyW744k19h19 19 19 70197 69297 5 1072979 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_102 : entry false policyW744k19h19 19 19 69297 68573 5 1063823 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_103 : entry false policyW744k19h19 19 19 68573 68057 5 1056681 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_104 : entry false policyW744k19h19 19 19 68057 67604 5 1051701 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_105 : entry false policyW744k19h19 19 19 67604 67292 5 1047403 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_106 : entry false policyW744k19h19 19 19 67292 67069 5 1044479 79115 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_108 : entry false policyW744k19h19 19 19 67069 65217 5 1042407 79115 111853 = true := by
  decide +kernel

private theorem partW744k19h19_109 : entry false policyW744k19h19 19 19 65217 63968 5 1025749 79115 111853 = true := by
  decide +kernel

private theorem partW744k19h19_110 : entry false policyW744k19h19 19 19 63968 62985 5 1015009 79115 111853 = true := by
  decide +kernel

private theorem partW744k19h19_111 : entry false policyW744k19h19 19 19 62985 62367 5 1006809 79115 111853 = true := by
  decide +kernel

private theorem partW744k19h19_112 : entry false policyW744k19h19 19 19 62367 61991 5 1001757 79115 111853 = true := by
  decide +kernel

private theorem partW744k19h19_113 : entry false policyW744k19h19 19 19 61991 61737 5 998721 79115 111853 = true := by
  decide +kernel

private theorem partW744k19h19_115 : entry false policyW744k19h19 19 19 61737 60435 5 996679 79115 95484 = true := by
  decide +kernel

private theorem partW744k19h19_116 : entry false policyW744k19h19 19 19 60435 59667 5 986143 79115 95484 = true := by
  decide +kernel

private theorem partW744k19h19_117 : entry false policyW744k19h19 19 19 59667 59122 5 979875 79115 95484 = true := by
  decide +kernel

private theorem partW744k19h19_118 : entry false policyW744k19h19 19 19 59122 58805 5 975403 79115 95484 = true := by
  decide +kernel

private theorem partW744k19h19_119 : entry false policyW744k19h19 19 19 58805 58578 5 972791 79115 95484 = true := by
  decide +kernel

private theorem partW744k19h19_121 : entry false policyW744k19h19 19 19 58578 57705 5 970917 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_122 : entry false policyW744k19h19 19 19 57705 57111 5 963677 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_123 : entry false policyW744k19h19 19 19 57111 56436 5 958718 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_124 : entry false policyW744k19h19 19 19 56436 55286 5 953052 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_125 : entry false policyW744k19h19 19 19 55286 53296 5 943320 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_126 : entry false policyW744k19h19 19 19 53296 49820 5 926238 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_127 : entry false policyW744k19h19 19 19 49820 43545 5 895616 79115 87299 = true := by
  decide +kernel

private theorem partW744k19h19_128 : entry false policyW744k19h19 19 19 43545 31407 5 837498 79115 87299 = true := by
  decide +kernel

private theorem chainW744k19h19_129 : ChainAt false policyW744k19h19 19 19 31407 79115 87299 :=
  ChainAt.close (by decide +kernel : min 87299 (Maple.exteriorCost 31407) < 79115)

private theorem chainW744k19h19_125 : ChainAt false policyW744k19h19 19 19 55286 79115 87299 :=
  ChainAt.cons partW744k19h19_125 (ChainAt.cons partW744k19h19_126 (ChainAt.cons partW744k19h19_127 (ChainAt.cons partW744k19h19_128 (chainW744k19h19_129))))

private theorem partW744k19h19_130 : entry false policyW744k19h19 19 19 58578 57556 5 970917 87299 95484 = true := by
  decide +kernel

private theorem partW744k19h19_131 : entry false policyW744k19h19 19 19 57556 56846 5 962435 87299 95484 = true := by
  decide +kernel

private theorem partW744k19h19_132 : entry false policyW744k19h19 19 19 56846 55851 5 956496 87299 95484 = true := by
  decide +kernel

private theorem partW744k19h19_133 : entry false policyW744k19h19 19 19 55851 54110 5 948114 87299 95484 = true := by
  decide +kernel

private theorem partW744k19h19_134 : entry false policyW744k19h19 19 19 54110 51008 5 933264 87299 95484 = true := by
  decide +kernel

private theorem partW744k19h19_135 : entry false policyW744k19h19 19 19 51008 45349 5 906200 87299 95484 = true := by
  decide +kernel

private theorem partW744k19h19_136 : entry false policyW744k19h19 19 19 45349 34062 5 854614 87299 95484 = true := by
  decide +kernel

private theorem chainW744k19h19_137 : ChainAt false policyW744k19h19 19 19 34062 87299 95484 :=
  ChainAt.close (by decide +kernel : min 95484 (Maple.exteriorCost 34062) < 87299)

private theorem chainW744k19h19_134 : ChainAt false policyW744k19h19 19 19 54110 87299 95484 :=
  ChainAt.cons partW744k19h19_134 (ChainAt.cons partW744k19h19_135 (ChainAt.cons partW744k19h19_136 (chainW744k19h19_137)))

private theorem chainW744k19h19_120 : ChainAt false policyW744k19h19 19 19 58578 79115 95484 :=
  ChainAt.split (mid:=87299) (ChainAt.cons partW744k19h19_121 (ChainAt.cons partW744k19h19_122 (ChainAt.cons partW744k19h19_123 (ChainAt.cons partW744k19h19_124 (chainW744k19h19_125))))) (ChainAt.cons partW744k19h19_130 (ChainAt.cons partW744k19h19_131 (ChainAt.cons partW744k19h19_132 (ChainAt.cons partW744k19h19_133 (chainW744k19h19_134)))))

private theorem partW744k19h19_138 : entry false policyW744k19h19 19 19 61737 60280 5 996679 95484 111853 = true := by
  decide +kernel

private theorem partW744k19h19_139 : entry false policyW744k19h19 19 19 60280 59311 5 984881 95484 111853 = true := by
  decide +kernel

private theorem partW744k19h19_140 : entry false policyW744k19h19 19 19 59311 58574 5 976955 95484 111853 = true := by
  decide +kernel

private theorem partW744k19h19_141 : entry false policyW744k19h19 19 19 58574 58048 5 970885 95484 111853 = true := by
  decide +kernel

private theorem partW744k19h19_142 : entry false policyW744k19h19 19 19 58048 57681 5 966529 95484 111853 = true := by
  decide +kernel

private theorem partW744k19h19_143 : entry false policyW744k19h19 19 19 57681 57451 5 963477 95484 111853 = true := by
  decide +kernel

private theorem partW744k19h19_145 : entry false policyW744k19h19 19 19 57451 56474 5 961559 95484 103668 = true := by
  decide +kernel

private theorem partW744k19h19_146 : entry false policyW744k19h19 19 19 56474 54925 5 953372 95484 103668 = true := by
  decide +kernel

private theorem partW744k19h19_147 : entry false policyW744k19h19 19 19 54925 52117 5 940244 95484 103668 = true := by
  decide +kernel

private theorem partW744k19h19_148 : entry false policyW744k19h19 19 19 52117 46860 5 915966 95484 103668 = true := by
  decide +kernel

private theorem partW744k19h19_149 : entry false policyW744k19h19 19 19 46860 35606 5 868688 95484 103668 = true := by
  decide +kernel

private theorem chainW744k19h19_150 : ChainAt false policyW744k19h19 19 19 35606 95484 103668 :=
  ChainAt.close (by decide +kernel : min 103668 (Maple.exteriorCost 35606) < 95484)

private theorem chainW744k19h19_148 : ChainAt false policyW744k19h19 19 19 52117 95484 103668 :=
  ChainAt.cons partW744k19h19_148 (ChainAt.cons partW744k19h19_149 (chainW744k19h19_150))

private theorem partW744k19h19_151 : entry false policyW744k19h19 19 19 57451 56051 5 961559 103668 111853 = true := by
  decide +kernel

private theorem partW744k19h19_152 : entry false policyW744k19h19 19 19 56051 53647 5 949804 103668 111853 = true := by
  decide +kernel

private theorem partW744k19h19_153 : entry false policyW744k19h19 19 19 53647 49062 5 929274 103668 111853 = true := by
  decide +kernel

private theorem chainW744k19h19_154 : ChainAt false policyW744k19h19 19 19 49062 103668 111853 :=
  ChainAt.close (by decide +kernel : min 111853 (Maple.exteriorCost 49062) < 103668)

private theorem chainW744k19h19_144 : ChainAt false policyW744k19h19 19 19 57451 95484 111853 :=
  ChainAt.split (mid:=103668) (ChainAt.cons partW744k19h19_145 (ChainAt.cons partW744k19h19_146 (ChainAt.cons partW744k19h19_147 (chainW744k19h19_148)))) (ChainAt.cons partW744k19h19_151 (ChainAt.cons partW744k19h19_152 (ChainAt.cons partW744k19h19_153 (chainW744k19h19_154))))

private theorem chainW744k19h19_114 : ChainAt false policyW744k19h19 19 19 61737 79115 111853 :=
  ChainAt.split (mid:=95484) (ChainAt.cons partW744k19h19_115 (ChainAt.cons partW744k19h19_116 (ChainAt.cons partW744k19h19_117 (ChainAt.cons partW744k19h19_118 (ChainAt.cons partW744k19h19_119 (chainW744k19h19_120)))))) (ChainAt.cons partW744k19h19_138 (ChainAt.cons partW744k19h19_139 (ChainAt.cons partW744k19h19_140 (ChainAt.cons partW744k19h19_141 (ChainAt.cons partW744k19h19_142 (ChainAt.cons partW744k19h19_143 (chainW744k19h19_144)))))))

private theorem chainW744k19h19_111 : ChainAt false policyW744k19h19 19 19 62985 79115 111853 :=
  ChainAt.cons partW744k19h19_111 (ChainAt.cons partW744k19h19_112 (ChainAt.cons partW744k19h19_113 (chainW744k19h19_114)))

private theorem partW744k19h19_155 : entry false policyW744k19h19 19 19 67069 64941 5 1042407 111853 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_156 : entry false policyW744k19h19 19 19 64941 62963 5 1023343 111853 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_157 : entry false policyW744k19h19 19 19 62963 61015 5 1006627 111853 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_158 : entry false policyW744k19h19 19 19 61015 59166 5 990851 111853 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_159 : entry false policyW744k19h19 19 19 59166 57214 5 975765 111853 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_160 : entry false policyW744k19h19 19 19 57214 55132 5 959579 111853 1000000 = true := by
  decide +kernel

private theorem partW744k19h19_161 : entry false policyW744k19h19 19 19 55132 50672 5 942010 111853 1000000 = true := by
  decide +kernel

private theorem chainW744k19h19_162 : ChainAt false policyW744k19h19 19 19 50672 111853 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 50672) < 111853)

private theorem chainW744k19h19_158 : ChainAt false policyW744k19h19 19 19 61015 111853 1000000 :=
  ChainAt.cons partW744k19h19_158 (ChainAt.cons partW744k19h19_159 (ChainAt.cons partW744k19h19_160 (ChainAt.cons partW744k19h19_161 (chainW744k19h19_162))))

private theorem chainW744k19h19_107 : ChainAt false policyW744k19h19 19 19 67069 79115 1000000 :=
  ChainAt.split (mid:=111853) (ChainAt.cons partW744k19h19_108 (ChainAt.cons partW744k19h19_109 (ChainAt.cons partW744k19h19_110 (chainW744k19h19_111)))) (ChainAt.cons partW744k19h19_155 (ChainAt.cons partW744k19h19_156 (ChainAt.cons partW744k19h19_157 (chainW744k19h19_158))))

private theorem chainW744k19h19_14 : ChainAt false policyW744k19h19 19 19 72856 0 1000000 :=
  ChainAt.split (mid:=79115) (ChainAt.cons partW744k19h19_15 (ChainAt.cons partW744k19h19_16 (ChainAt.cons partW744k19h19_17 (ChainAt.cons partW744k19h19_18 (ChainAt.cons partW744k19h19_19 (ChainAt.cons partW744k19h19_20 (chainW744k19h19_21))))))) (ChainAt.cons partW744k19h19_99 (ChainAt.cons partW744k19h19_100 (ChainAt.cons partW744k19h19_101 (ChainAt.cons partW744k19h19_102 (ChainAt.cons partW744k19h19_103 (ChainAt.cons partW744k19h19_104 (ChainAt.cons partW744k19h19_105 (ChainAt.cons partW744k19h19_106 (chainW744k19h19_107)))))))))

private theorem chainW744k19h19_13 : ChainAt false policyW744k19h19 19 19 73154 0 1000000 :=
  ChainAt.cons partW744k19h19_13 (chainW744k19h19_14)

private theorem coverW744k19h19 : Covers false policyW744k19h19 19 19 :=
  ChainAt.cons partW744k19h19_0 (ChainAt.cons partW744k19h19_1 (ChainAt.cons partW744k19h19_2 (ChainAt.cons partW744k19h19_3 (ChainAt.cons partW744k19h19_4 (ChainAt.cons partW744k19h19_5 (ChainAt.cons partW744k19h19_6 (ChainAt.cons partW744k19h19_7 (ChainAt.cons partW744k19h19_8 (ChainAt.cons partW744k19h19_9 (ChainAt.cons partW744k19h19_10 (ChainAt.cons partW744k19h19_11 (ChainAt.cons partW744k19h19_12 (chainW744k19h19_13)))))))))))))

theorem rangeW744k19h19 : Section false 744 747 19 19 :=
  section_of (p:=8884) (u:=98179) (P:=41593) coverW744k19h19 tollW744k19h19 gainW744k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
