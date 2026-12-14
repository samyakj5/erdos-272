module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 740, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k19h19 : Mid.Policy := ⟨740, 740, 8, 5, 8921, 98772, false⟩

private theorem gainW740k19h19 : WorstPoint.Gram.checkGain false 19 43007 740 1 = true := by
  decide +kernel

private theorem tollW740k19h19 : WorstPoint.hitToll policyW740k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k19h19_0 : entry false policyW740k19h19 19 19 254000 137860 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_1 : entry false policyW740k19h19 19 19 137860 118414 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_2 : entry false policyW740k19h19 19 19 118414 103101 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_3 : entry false policyW740k19h19 19 19 103101 93582 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_4 : entry false policyW740k19h19 19 19 93582 87646 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_5 : entry false policyW740k19h19 19 19 87646 84260 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_6 : entry false policyW740k19h19 19 19 84260 82032 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_7 : entry false policyW740k19h19 19 19 82032 79068 5 1273835 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_8 : entry false policyW740k19h19 19 19 79068 76780 5 1192611 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_9 : entry false policyW740k19h19 19 19 76780 75152 5 1153827 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_10 : entry false policyW740k19h19 19 19 75152 74159 5 1130765 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_11 : entry false policyW740k19h19 19 19 74159 73439 5 1117923 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_12 : entry false policyW740k19h19 19 19 73439 72993 5 1109075 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_13 : entry false policyW740k19h19 19 19 72993 72692 5 1103769 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_14 : entry false policyW740k19h19 19 19 72692 72304 5 1100257 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_15 : entry false policyW740k19h19 19 19 72304 72055 5 1095807 0 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_17 : entry false policyW740k19h19 19 19 72055 67903 5 1092995 0 78165 = true := by
  decide +kernel

private theorem partW740k19h19_18 : entry false policyW740k19h19 19 19 67903 65535 5 1050233 0 78165 = true := by
  decide +kernel

private theorem partW740k19h19_19 : entry false policyW740k19h19 19 19 65535 64159 5 1028543 0 78165 = true := by
  decide +kernel

private theorem partW740k19h19_20 : entry false policyW740k19h19 19 19 64159 63211 5 1016629 0 78165 = true := by
  decide +kernel

private theorem partW740k19h19_21 : entry false policyW740k19h19 19 19 63211 62704 5 1008675 0 78165 = true := by
  decide +kernel

private theorem partW740k19h19_22 : entry false policyW740k19h19 19 19 62704 62349 5 1004503 0 78165 = true := by
  decide +kernel

private theorem partW740k19h19_24 : entry false policyW740k19h19 19 19 62349 60073 5 1001611 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_25 : entry false policyW740k19h19 19 19 60073 58794 5 983193 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_26 : entry false policyW740k19h19 19 19 58794 58088 5 972701 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_27 : entry false policyW740k19h19 19 19 58088 57299 5 966860 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_28 : entry false policyW740k19h19 19 19 57299 55950 5 960290 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_29 : entry false policyW740k19h19 19 19 55950 53733 5 948952 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_30 : entry false policyW740k19h19 19 19 53733 50097 5 930016 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_31 : entry false policyW740k19h19 19 19 50097 43968 5 898096 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_32 : entry false policyW740k19h19 19 19 43968 33298 4 841542 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_33 : entry false policyW740k19h19 19 19 33298 13660 4 732710 0 39082 = true := by
  decide +kernel

private theorem partW740k19h19_34 : entry false policyW740k19h19 19 19 13660 0 2 470306 0 39082 = true := by
  decide +kernel

private theorem chainW740k19h19_27 : ChainAt false policyW740k19h19 19 19 58088 0 39082 :=
  ChainAt.cons partW740k19h19_27 (ChainAt.cons partW740k19h19_28 (ChainAt.cons partW740k19h19_29 (ChainAt.cons partW740k19h19_30 (ChainAt.cons partW740k19h19_31 (ChainAt.cons partW740k19h19_32 (ChainAt.cons partW740k19h19_33 (ChainAt.endAt partW740k19h19_34)))))))

private theorem partW740k19h19_35 : entry false policyW740k19h19 19 19 62349 61532 5 1001611 39082 78165 = true := by
  decide +kernel

private theorem partW740k19h19_36 : entry false policyW740k19h19 19 19 61532 61074 5 995027 39082 78165 = true := by
  decide +kernel

private theorem partW740k19h19_37 : entry false policyW740k19h19 19 19 61074 60848 5 991329 39082 78165 = true := by
  decide +kernel

private theorem partW740k19h19_39 : entry false policyW740k19h19 19 19 60848 59456 5 989497 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_40 : entry false policyW740k19h19 19 19 59456 58659 5 978147 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_41 : entry false policyW740k19h19 19 19 58659 58191 5 971587 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_42 : entry false policyW740k19h19 19 19 58191 57603 5 967714 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_43 : entry false policyW740k19h19 19 19 57603 56621 5 962826 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_44 : entry false policyW740k19h19 19 19 56621 55040 5 954608 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_45 : entry false policyW740k19h19 19 19 55040 52358 5 941226 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_46 : entry false policyW740k19h19 19 19 52358 47866 5 918076 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_47 : entry false policyW740k19h19 19 19 47866 40211 5 877932 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_48 : entry false policyW740k19h19 19 19 40211 26674 4 804908 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_49 : entry false policyW740k19h19 19 19 26674 0 4 656088 39082 58623 = true := by
  decide +kernel

private theorem partW740k19h19_50 : entry false policyW740k19h19 19 19 60848 59897 5 989497 58623 78165 = true := by
  decide +kernel

private theorem partW740k19h19_51 : entry false policyW740k19h19 19 19 59897 59344 5 981757 58623 78165 = true := by
  decide +kernel

private theorem partW740k19h19_52 : entry false policyW740k19h19 19 19 59344 59009 5 977227 58623 78165 = true := by
  decide +kernel

private theorem partW740k19h19_54 : entry false policyW740k19h19 19 19 59009 57992 5 974473 58623 68394 = true := by
  decide +kernel

private theorem partW740k19h19_55 : entry false policyW740k19h19 19 19 57992 56878 5 966062 58623 68394 = true := by
  decide +kernel

private theorem partW740k19h19_56 : entry false policyW740k19h19 19 19 56878 55056 5 956766 58623 68394 = true := by
  decide +kernel

private theorem partW740k19h19_57 : entry false policyW740k19h19 19 19 55056 51985 5 941362 58623 68394 = true := by
  decide +kernel

private theorem partW740k19h19_58 : entry false policyW740k19h19 19 19 51985 46737 5 914810 58623 68394 = true := by
  decide +kernel

private theorem partW740k19h19_59 : entry false policyW740k19h19 19 19 46737 37602 5 867550 58623 68394 = true := by
  decide +kernel

private theorem partW740k19h19_60 : entry false policyW740k19h19 19 19 37602 20491 5 778450 58623 68394 = true := by
  decide +kernel

private theorem chainW740k19h19_61 : ChainAt false policyW740k19h19 19 19 20491 58623 68394 :=
  ChainAt.close (by decide +kernel : min 68394 (Maple.exteriorCost 20491) < 58623)

private theorem partW740k19h19_62 : entry false policyW740k19h19 19 19 59009 58079 5 974473 68394 78165 = true := by
  decide +kernel

private theorem partW740k19h19_63 : entry false policyW740k19h19 19 19 58079 57150 5 966784 68394 78165 = true := by
  decide +kernel

private theorem partW740k19h19_64 : entry false policyW740k19h19 19 19 57150 55583 5 959044 68394 78165 = true := by
  decide +kernel

private theorem partW740k19h19_65 : entry false policyW740k19h19 19 19 55583 52938 5 945842 68394 78165 = true := by
  decide +kernel

private theorem partW740k19h19_66 : entry false policyW740k19h19 19 19 52938 48401 5 923132 68394 78165 = true := by
  decide +kernel

private theorem partW740k19h19_67 : entry false policyW740k19h19 19 19 48401 40452 5 882810 68394 78165 = true := by
  decide +kernel

private theorem partW740k19h19_68 : entry false policyW740k19h19 19 19 40452 25437 5 807308 68394 78165 = true := by
  decide +kernel

private theorem chainW740k19h19_69 : ChainAt false policyW740k19h19 19 19 25437 68394 78165 :=
  ChainAt.close (by decide +kernel : min 78165 (Maple.exteriorCost 25437) < 68394)

private theorem chainW740k19h19_53 : ChainAt false policyW740k19h19 19 19 59009 58623 78165 :=
  ChainAt.split (mid:=68394) (ChainAt.cons partW740k19h19_54 (ChainAt.cons partW740k19h19_55 (ChainAt.cons partW740k19h19_56 (ChainAt.cons partW740k19h19_57 (ChainAt.cons partW740k19h19_58 (ChainAt.cons partW740k19h19_59 (ChainAt.cons partW740k19h19_60 (chainW740k19h19_61)))))))) (ChainAt.cons partW740k19h19_62 (ChainAt.cons partW740k19h19_63 (ChainAt.cons partW740k19h19_64 (ChainAt.cons partW740k19h19_65 (ChainAt.cons partW740k19h19_66 (ChainAt.cons partW740k19h19_67 (ChainAt.cons partW740k19h19_68 (chainW740k19h19_69))))))))

private theorem chainW740k19h19_38 : ChainAt false policyW740k19h19 19 19 60848 39082 78165 :=
  ChainAt.split (mid:=58623) (ChainAt.cons partW740k19h19_39 (ChainAt.cons partW740k19h19_40 (ChainAt.cons partW740k19h19_41 (ChainAt.cons partW740k19h19_42 (ChainAt.cons partW740k19h19_43 (ChainAt.cons partW740k19h19_44 (ChainAt.cons partW740k19h19_45 (ChainAt.cons partW740k19h19_46 (ChainAt.cons partW740k19h19_47 (ChainAt.cons partW740k19h19_48 (ChainAt.endAt partW740k19h19_49))))))))))) (ChainAt.cons partW740k19h19_50 (ChainAt.cons partW740k19h19_51 (ChainAt.cons partW740k19h19_52 (chainW740k19h19_53))))

private theorem chainW740k19h19_23 : ChainAt false policyW740k19h19 19 19 62349 0 78165 :=
  ChainAt.split (mid:=39082) (ChainAt.cons partW740k19h19_24 (ChainAt.cons partW740k19h19_25 (ChainAt.cons partW740k19h19_26 (chainW740k19h19_27)))) (ChainAt.cons partW740k19h19_35 (ChainAt.cons partW740k19h19_36 (ChainAt.cons partW740k19h19_37 (chainW740k19h19_38))))

private theorem partW740k19h19_70 : entry false policyW740k19h19 19 19 72055 70655 5 1092995 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_71 : entry false policyW740k19h19 19 19 70655 69635 5 1077767 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_72 : entry false policyW740k19h19 19 19 69635 68791 5 1067225 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_73 : entry false policyW740k19h19 19 19 68791 68113 5 1058811 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_74 : entry false policyW740k19h19 19 19 68113 67657 5 1052237 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_75 : entry false policyW740k19h19 19 19 67657 67337 5 1047901 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_76 : entry false policyW740k19h19 19 19 67337 66991 5 1044899 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_77 : entry false policyW740k19h19 19 19 66991 66750 5 1041687 78165 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_79 : entry false policyW740k19h19 19 19 66750 64869 5 1039471 78165 111006 = true := by
  decide +kernel

private theorem partW740k19h19_80 : entry false policyW740k19h19 19 19 64869 63482 5 1022719 78165 111006 = true := by
  decide +kernel

private theorem partW740k19h19_81 : entry false policyW740k19h19 19 19 63482 62648 5 1010929 78165 111006 = true := by
  decide +kernel

private theorem partW740k19h19_82 : entry false policyW740k19h19 19 19 62648 62086 5 1004045 78165 111006 = true := by
  decide +kernel

private theorem partW740k19h19_83 : entry false policyW740k19h19 19 19 62086 61777 5 999487 78165 111006 = true := by
  decide +kernel

private theorem partW740k19h19_84 : entry false policyW740k19h19 19 19 61777 61552 5 997001 78165 111006 = true := by
  decide +kernel

private theorem partW740k19h19_86 : entry false policyW740k19h19 19 19 61552 60307 5 995189 78165 94585 = true := by
  decide +kernel

private theorem partW740k19h19_87 : entry false policyW740k19h19 19 19 60307 59496 5 985101 78165 94585 = true := by
  decide +kernel

private theorem partW740k19h19_88 : entry false policyW740k19h19 19 19 59496 59028 5 978475 78165 94585 = true := by
  decide +kernel

private theorem partW740k19h19_89 : entry false policyW740k19h19 19 19 59028 58692 5 974629 78165 94585 = true := by
  decide +kernel

private theorem partW740k19h19_91 : entry false policyW740k19h19 19 19 58692 57729 5 971859 78165 86375 = true := by
  decide +kernel

private theorem partW740k19h19_92 : entry false policyW740k19h19 19 19 57729 56419 5 963876 78165 86375 = true := by
  decide +kernel

private theorem partW740k19h19_93 : entry false policyW740k19h19 19 19 56419 54203 5 952908 78165 86375 = true := by
  decide +kernel

private theorem partW740k19h19_94 : entry false policyW740k19h19 19 19 54203 50343 5 934062 78165 86375 = true := by
  decide +kernel

private theorem partW740k19h19_95 : entry false policyW740k19h19 19 19 50343 43508 5 900290 78165 86375 = true := by
  decide +kernel

private theorem partW740k19h19_96 : entry false policyW740k19h19 19 19 43508 30460 5 837144 78165 86375 = true := by
  decide +kernel

private theorem chainW740k19h19_97 : ChainAt false policyW740k19h19 19 19 30460 78165 86375 :=
  ChainAt.close (by decide +kernel : min 86375 (Maple.exteriorCost 30460) < 78165)

private theorem chainW740k19h19_94 : ChainAt false policyW740k19h19 19 19 54203 78165 86375 :=
  ChainAt.cons partW740k19h19_94 (ChainAt.cons partW740k19h19_95 (ChainAt.cons partW740k19h19_96 (chainW740k19h19_97)))

private theorem partW740k19h19_98 : entry false policyW740k19h19 19 19 58692 57588 5 971859 86375 94585 = true := by
  decide +kernel

private theorem partW740k19h19_99 : entry false policyW740k19h19 19 19 57588 56060 5 962700 86375 94585 = true := by
  decide +kernel

private theorem partW740k19h19_100 : entry false policyW740k19h19 19 19 56060 53434 5 949880 86375 94585 = true := by
  decide +kernel

private theorem partW740k19h19_101 : entry false policyW740k19h19 19 19 53434 48817 5 927432 86375 94585 = true := by
  decide +kernel

private theorem partW740k19h19_102 : entry false policyW740k19h19 19 19 48817 40141 5 886584 86375 94585 = true := by
  decide +kernel

private theorem chainW740k19h19_103 : ChainAt false policyW740k19h19 19 19 40141 86375 94585 :=
  ChainAt.close (by decide +kernel : min 94585 (Maple.exteriorCost 40141) < 86375)

private theorem chainW740k19h19_101 : ChainAt false policyW740k19h19 19 19 53434 86375 94585 :=
  ChainAt.cons partW740k19h19_101 (ChainAt.cons partW740k19h19_102 (chainW740k19h19_103))

private theorem chainW740k19h19_90 : ChainAt false policyW740k19h19 19 19 58692 78165 94585 :=
  ChainAt.split (mid:=86375) (ChainAt.cons partW740k19h19_91 (ChainAt.cons partW740k19h19_92 (ChainAt.cons partW740k19h19_93 (chainW740k19h19_94)))) (ChainAt.cons partW740k19h19_98 (ChainAt.cons partW740k19h19_99 (ChainAt.cons partW740k19h19_100 (chainW740k19h19_101))))

private theorem partW740k19h19_104 : entry false policyW740k19h19 19 19 61552 60163 5 995189 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_105 : entry false policyW740k19h19 19 19 60163 59150 5 983927 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_106 : entry false policyW740k19h19 19 19 59150 58461 5 975633 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_107 : entry false policyW740k19h19 19 19 58461 57991 5 969951 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_108 : entry false policyW740k19h19 19 19 57991 57305 5 966054 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_109 : entry false policyW740k19h19 19 19 57305 56002 5 960340 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_110 : entry false policyW740k19h19 19 19 56002 53652 5 949390 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_111 : entry false policyW740k19h19 19 19 53652 49393 5 929318 94585 111006 = true := by
  decide +kernel

private theorem partW740k19h19_112 : entry false policyW740k19h19 19 19 49393 40465 5 891782 94585 111006 = true := by
  decide +kernel

private theorem chainW740k19h19_113 : ChainAt false policyW740k19h19 19 19 40465 94585 111006 :=
  ChainAt.close (by decide +kernel : min 111006 (Maple.exteriorCost 40465) < 94585)

private theorem chainW740k19h19_112 : ChainAt false policyW740k19h19 19 19 49393 94585 111006 :=
  ChainAt.cons partW740k19h19_112 (chainW740k19h19_113)

private theorem chainW740k19h19_85 : ChainAt false policyW740k19h19 19 19 61552 78165 111006 :=
  ChainAt.split (mid:=94585) (ChainAt.cons partW740k19h19_86 (ChainAt.cons partW740k19h19_87 (ChainAt.cons partW740k19h19_88 (ChainAt.cons partW740k19h19_89 (chainW740k19h19_90))))) (ChainAt.cons partW740k19h19_104 (ChainAt.cons partW740k19h19_105 (ChainAt.cons partW740k19h19_106 (ChainAt.cons partW740k19h19_107 (ChainAt.cons partW740k19h19_108 (ChainAt.cons partW740k19h19_109 (ChainAt.cons partW740k19h19_110 (ChainAt.cons partW740k19h19_111 (chainW740k19h19_112)))))))))

private theorem chainW740k19h19_80 : ChainAt false policyW740k19h19 19 19 64869 78165 111006 :=
  ChainAt.cons partW740k19h19_80 (ChainAt.cons partW740k19h19_81 (ChainAt.cons partW740k19h19_82 (ChainAt.cons partW740k19h19_83 (ChainAt.cons partW740k19h19_84 (chainW740k19h19_85)))))

private theorem partW740k19h19_114 : entry false policyW740k19h19 19 19 66750 64540 5 1039471 111006 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_115 : entry false policyW740k19h19 19 19 64540 62416 5 1019881 111006 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_116 : entry false policyW740k19h19 19 19 62416 60574 5 1002155 111006 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_117 : entry false policyW740k19h19 19 19 60574 58754 5 987273 111006 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_118 : entry false policyW740k19h19 19 19 58754 56937 5 972371 111006 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_119 : entry false policyW740k19h19 19 19 56937 53665 5 957260 111006 1000000 = true := by
  decide +kernel

private theorem partW740k19h19_120 : entry false policyW740k19h19 19 19 53665 46328 5 929430 111006 1000000 = true := by
  decide +kernel

private theorem chainW740k19h19_121 : ChainAt false policyW740k19h19 19 19 46328 111006 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46328) < 111006)

private theorem chainW740k19h19_115 : ChainAt false policyW740k19h19 19 19 64540 111006 1000000 :=
  ChainAt.cons partW740k19h19_115 (ChainAt.cons partW740k19h19_116 (ChainAt.cons partW740k19h19_117 (ChainAt.cons partW740k19h19_118 (ChainAt.cons partW740k19h19_119 (ChainAt.cons partW740k19h19_120 (chainW740k19h19_121))))))

private theorem chainW740k19h19_78 : ChainAt false policyW740k19h19 19 19 66750 78165 1000000 :=
  ChainAt.split (mid:=111006) (ChainAt.cons partW740k19h19_79 (chainW740k19h19_80)) (ChainAt.cons partW740k19h19_114 (chainW740k19h19_115))

private theorem chainW740k19h19_16 : ChainAt false policyW740k19h19 19 19 72055 0 1000000 :=
  ChainAt.split (mid:=78165) (ChainAt.cons partW740k19h19_17 (ChainAt.cons partW740k19h19_18 (ChainAt.cons partW740k19h19_19 (ChainAt.cons partW740k19h19_20 (ChainAt.cons partW740k19h19_21 (ChainAt.cons partW740k19h19_22 (chainW740k19h19_23))))))) (ChainAt.cons partW740k19h19_70 (ChainAt.cons partW740k19h19_71 (ChainAt.cons partW740k19h19_72 (ChainAt.cons partW740k19h19_73 (ChainAt.cons partW740k19h19_74 (ChainAt.cons partW740k19h19_75 (ChainAt.cons partW740k19h19_76 (ChainAt.cons partW740k19h19_77 (chainW740k19h19_78)))))))))

private theorem chainW740k19h19_13 : ChainAt false policyW740k19h19 19 19 72993 0 1000000 :=
  ChainAt.cons partW740k19h19_13 (ChainAt.cons partW740k19h19_14 (ChainAt.cons partW740k19h19_15 (chainW740k19h19_16)))

private theorem coverW740k19h19 : Covers false policyW740k19h19 19 19 :=
  ChainAt.cons partW740k19h19_0 (ChainAt.cons partW740k19h19_1 (ChainAt.cons partW740k19h19_2 (ChainAt.cons partW740k19h19_3 (ChainAt.cons partW740k19h19_4 (ChainAt.cons partW740k19h19_5 (ChainAt.cons partW740k19h19_6 (ChainAt.cons partW740k19h19_7 (ChainAt.cons partW740k19h19_8 (ChainAt.cons partW740k19h19_9 (ChainAt.cons partW740k19h19_10 (ChainAt.cons partW740k19h19_11 (ChainAt.cons partW740k19h19_12 (chainW740k19h19_13)))))))))))))

theorem rangeW740k19h19 : Section false 740 740 19 19 :=
  section_of (p:=8921) (u:=98772) (P:=43007) coverW740k19h19 tollW740k19h19 gainW740k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
