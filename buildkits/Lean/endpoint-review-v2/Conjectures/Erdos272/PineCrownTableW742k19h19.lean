module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 742 to 743, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW742k19h19 : Mid.Policy := ⟨742, 743, 8, 5, 8904, 98429, false⟩

private theorem gainW742k19h19 : WorstPoint.Gram.checkGain false 19 42141 742 2 = true := by
  decide +kernel

private theorem tollW742k19h19 : WorstPoint.hitToll policyW742k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW742k19h19_0 : entry false policyW742k19h19 19 19 254000 137865 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_1 : entry false policyW742k19h19 19 19 137865 118450 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_2 : entry false policyW742k19h19 19 19 118450 103243 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_3 : entry false policyW742k19h19 19 19 103243 93666 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_4 : entry false policyW742k19h19 19 19 93666 87727 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_5 : entry false policyW742k19h19 19 19 87727 84575 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_6 : entry false policyW742k19h19 19 19 84575 82397 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_7 : entry false policyW742k19h19 19 19 82397 79424 5 1294923 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_8 : entry false policyW742k19h19 19 19 79424 77046 5 1199675 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_9 : entry false policyW742k19h19 19 19 77046 75354 5 1157889 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_10 : entry false policyW742k19h19 19 19 75354 74308 5 1133479 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_11 : entry false policyW742k19h19 19 19 74308 73697 5 1119799 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_12 : entry false policyW742k19h19 19 19 73697 73206 5 1112205 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_13 : entry false policyW742k19h19 19 19 73206 72903 5 1106287 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_14 : entry false policyW742k19h19 19 19 72903 72680 5 1102713 0 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_16 : entry false policyW742k19h19 19 19 72680 68484 5 1100117 0 78906 = true := by
  decide +kernel

private theorem partW742k19h19_17 : entry false policyW742k19h19 19 19 68484 65916 5 1055815 0 78906 = true := by
  decide +kernel

private theorem partW742k19h19_18 : entry false policyW742k19h19 19 19 65916 64450 5 1031927 0 78906 = true := by
  decide +kernel

private theorem partW742k19h19_19 : entry false policyW742k19h19 19 19 64450 63434 5 1019111 0 78906 = true := by
  decide +kernel

private theorem partW742k19h19_20 : entry false policyW742k19h19 19 19 63434 62925 5 1010529 0 78906 = true := by
  decide +kernel

private theorem partW742k19h19_21 : entry false policyW742k19h19 19 19 62925 62632 5 1006315 0 78906 = true := by
  decide +kernel

private theorem partW742k19h19_23 : entry false policyW742k19h19 19 19 62632 60321 5 1003913 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_24 : entry false policyW742k19h19 19 19 60321 58985 5 985215 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_25 : entry false policyW742k19h19 19 19 58985 58303 5 974275 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_26 : entry false policyW742k19h19 19 19 58303 57904 5 968643 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_27 : entry false policyW742k19h19 19 19 57904 57568 5 965330 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_28 : entry false policyW742k19h19 19 19 57568 57039 5 962534 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_29 : entry false policyW742k19h19 19 19 57039 56100 5 958114 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_30 : entry false policyW742k19h19 19 19 56100 54555 5 950218 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_31 : entry false policyW742k19h19 19 19 54555 51973 5 937082 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_32 : entry false policyW742k19h19 19 19 51973 47672 5 914704 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_33 : entry false policyW742k19h19 19 19 47672 40429 5 876158 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_34 : entry false policyW742k19h19 19 19 40429 27491 4 807080 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_35 : entry false policyW742k19h19 19 19 27491 2783 4 666018 0 39453 = true := by
  decide +kernel

private theorem partW742k19h19_36 : entry false policyW742k19h19 19 19 2783 0 2 213818 0 39453 = true := by
  decide +kernel

private theorem chainW742k19h19_27 : ChainAt false policyW742k19h19 19 19 57904 0 39453 :=
  ChainAt.cons partW742k19h19_27 (ChainAt.cons partW742k19h19_28 (ChainAt.cons partW742k19h19_29 (ChainAt.cons partW742k19h19_30 (ChainAt.cons partW742k19h19_31 (ChainAt.cons partW742k19h19_32 (ChainAt.cons partW742k19h19_33 (ChainAt.cons partW742k19h19_34 (ChainAt.cons partW742k19h19_35 (ChainAt.endAt partW742k19h19_36)))))))))

private theorem partW742k19h19_37 : entry false policyW742k19h19 19 19 62632 61814 5 1003913 39453 78906 = true := by
  decide +kernel

private theorem partW742k19h19_38 : entry false policyW742k19h19 19 19 61814 61331 5 997299 39453 78906 = true := by
  decide +kernel

private theorem partW742k19h19_39 : entry false policyW742k19h19 19 19 61331 61055 5 993405 39453 78906 = true := by
  decide +kernel

private theorem partW742k19h19_41 : entry false policyW742k19h19 19 19 61055 59663 5 991175 39453 59179 = true := by
  decide +kernel

private theorem partW742k19h19_42 : entry false policyW742k19h19 19 19 59663 58862 5 979843 39453 59179 = true := by
  decide +kernel

private theorem partW742k19h19_43 : entry false policyW742k19h19 19 19 58862 58405 5 973261 39453 59179 = true := by
  decide +kernel

private theorem partW742k19h19_44 : entry false policyW742k19h19 19 19 58405 58117 5 969487 39453 59179 = true := by
  decide +kernel

private theorem partW742k19h19_46 : entry false policyW742k19h19 19 19 58117 57181 5 967101 39453 49316 = true := by
  decide +kernel

private theorem partW742k19h19_47 : entry false policyW742k19h19 19 19 57181 55797 5 959302 39453 49316 = true := by
  decide +kernel

private theorem partW742k19h19_48 : entry false policyW742k19h19 19 19 55797 53519 5 947656 39453 49316 = true := by
  decide +kernel

private theorem partW742k19h19_49 : entry false policyW742k19h19 19 19 53519 49692 5 928168 39453 49316 = true := by
  decide +kernel

private theorem partW742k19h19_50 : entry false policyW742k19h19 19 19 49692 43150 5 894470 39453 49316 = true := by
  decide +kernel

private theorem partW742k19h19_51 : entry false policyW742k19h19 19 19 43150 31761 5 833704 39453 49316 = true := by
  decide +kernel

private theorem partW742k19h19_52 : entry false policyW742k19h19 19 19 31761 10335 4 715666 39453 49316 = true := by
  decide +kernel

private theorem chainW742k19h19_53 : ChainAt false policyW742k19h19 19 19 10335 39453 49316 :=
  ChainAt.close (by decide +kernel : min 49316 (Maple.exteriorCost 10335) < 39453)

private theorem partW742k19h19_54 : entry false policyW742k19h19 19 19 58117 57400 5 967101 49316 59179 = true := by
  decide +kernel

private theorem partW742k19h19_55 : entry false policyW742k19h19 19 19 57400 56346 5 961132 49316 59179 = true := by
  decide +kernel

private theorem partW742k19h19_56 : entry false policyW742k19h19 19 19 56346 54622 5 952294 49316 59179 = true := by
  decide +kernel

private theorem partW742k19h19_57 : entry false policyW742k19h19 19 19 54622 51705 5 937654 49316 59179 = true := by
  decide +kernel

private theorem partW742k19h19_58 : entry false policyW742k19h19 19 19 51705 46709 5 912350 49316 59179 = true := by
  decide +kernel

private theorem partW742k19h19_59 : entry false policyW742k19h19 19 19 46709 38088 5 867292 49316 59179 = true := by
  decide +kernel

private theorem partW742k19h19_60 : entry false policyW742k19h19 19 19 38088 22370 5 783446 49316 59179 = true := by
  decide +kernel

private theorem chainW742k19h19_61 : ChainAt false policyW742k19h19 19 19 22370 49316 59179 :=
  ChainAt.close (by decide +kernel : min 59179 (Maple.exteriorCost 22370) < 49316)

private theorem chainW742k19h19_45 : ChainAt false policyW742k19h19 19 19 58117 39453 59179 :=
  ChainAt.split (mid:=49316) (ChainAt.cons partW742k19h19_46 (ChainAt.cons partW742k19h19_47 (ChainAt.cons partW742k19h19_48 (ChainAt.cons partW742k19h19_49 (ChainAt.cons partW742k19h19_50 (ChainAt.cons partW742k19h19_51 (ChainAt.cons partW742k19h19_52 (chainW742k19h19_53)))))))) (ChainAt.cons partW742k19h19_54 (ChainAt.cons partW742k19h19_55 (ChainAt.cons partW742k19h19_56 (ChainAt.cons partW742k19h19_57 (ChainAt.cons partW742k19h19_58 (ChainAt.cons partW742k19h19_59 (ChainAt.cons partW742k19h19_60 (chainW742k19h19_61))))))))

private theorem chainW742k19h19_41 : ChainAt false policyW742k19h19 19 19 61055 39453 59179 :=
  ChainAt.cons partW742k19h19_41 (ChainAt.cons partW742k19h19_42 (ChainAt.cons partW742k19h19_43 (ChainAt.cons partW742k19h19_44 (chainW742k19h19_45))))

private theorem partW742k19h19_62 : entry false policyW742k19h19 19 19 61055 60123 5 991175 59179 78906 = true := by
  decide +kernel

private theorem partW742k19h19_63 : entry false policyW742k19h19 19 19 60123 59538 5 983601 59179 78906 = true := by
  decide +kernel

private theorem partW742k19h19_64 : entry false policyW742k19h19 19 19 59538 59211 5 978819 59179 78906 = true := by
  decide +kernel

private theorem partW742k19h19_66 : entry false policyW742k19h19 19 19 59211 58178 5 976135 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_67 : entry false policyW742k19h19 19 19 58178 57563 5 967607 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_68 : entry false policyW742k19h19 19 19 57563 56742 5 962492 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_69 : entry false policyW742k19h19 19 19 56742 55378 5 955624 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_70 : entry false policyW742k19h19 19 19 55378 53088 5 944102 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_71 : entry false policyW742k19h19 19 19 53088 49222 5 924434 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_72 : entry false policyW742k19h19 19 19 49222 42494 5 890242 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_73 : entry false policyW742k19h19 19 19 42494 30395 5 827364 59179 69042 = true := by
  decide +kernel

private theorem partW742k19h19_74 : entry false policyW742k19h19 19 19 30395 6039 5 700168 59179 69042 = true := by
  decide +kernel

private theorem chainW742k19h19_75 : ChainAt false policyW742k19h19 19 19 6039 59179 69042 :=
  ChainAt.close (by decide +kernel : min 69042 (Maple.exteriorCost 6039) < 59179)

private theorem partW742k19h19_76 : entry false policyW742k19h19 19 19 59211 58319 5 976135 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_77 : entry false policyW742k19h19 19 19 58319 57716 5 968775 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_78 : entry false policyW742k19h19 19 19 57716 57074 5 963768 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_79 : entry false policyW742k19h19 19 19 57074 56015 5 958408 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_80 : entry false policyW742k19h19 19 19 56015 54230 5 949500 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_81 : entry false policyW742k19h19 19 19 54230 51148 5 934294 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_82 : entry false policyW742k19h19 19 19 51148 45823 5 907438 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_83 : entry false policyW742k19h19 19 19 45823 36176 5 859054 69042 78906 = true := by
  decide +kernel

private theorem partW742k19h19_84 : entry false policyW742k19h19 19 19 36176 16932 5 763600 69042 78906 = true := by
  decide +kernel

private theorem chainW742k19h19_85 : ChainAt false policyW742k19h19 19 19 16932 69042 78906 :=
  ChainAt.close (by decide +kernel : min 78906 (Maple.exteriorCost 16932) < 69042)

private theorem chainW742k19h19_65 : ChainAt false policyW742k19h19 19 19 59211 59179 78906 :=
  ChainAt.split (mid:=69042) (ChainAt.cons partW742k19h19_66 (ChainAt.cons partW742k19h19_67 (ChainAt.cons partW742k19h19_68 (ChainAt.cons partW742k19h19_69 (ChainAt.cons partW742k19h19_70 (ChainAt.cons partW742k19h19_71 (ChainAt.cons partW742k19h19_72 (ChainAt.cons partW742k19h19_73 (ChainAt.cons partW742k19h19_74 (chainW742k19h19_75)))))))))) (ChainAt.cons partW742k19h19_76 (ChainAt.cons partW742k19h19_77 (ChainAt.cons partW742k19h19_78 (ChainAt.cons partW742k19h19_79 (ChainAt.cons partW742k19h19_80 (ChainAt.cons partW742k19h19_81 (ChainAt.cons partW742k19h19_82 (ChainAt.cons partW742k19h19_83 (ChainAt.cons partW742k19h19_84 (chainW742k19h19_85))))))))))

private theorem chainW742k19h19_62 : ChainAt false policyW742k19h19 19 19 61055 59179 78906 :=
  ChainAt.cons partW742k19h19_62 (ChainAt.cons partW742k19h19_63 (ChainAt.cons partW742k19h19_64 (chainW742k19h19_65)))

private theorem chainW742k19h19_40 : ChainAt false policyW742k19h19 19 19 61055 39453 78906 :=
  ChainAt.split (mid:=59179) (chainW742k19h19_41) (chainW742k19h19_62)

private theorem chainW742k19h19_22 : ChainAt false policyW742k19h19 19 19 62632 0 78906 :=
  ChainAt.split (mid:=39453) (ChainAt.cons partW742k19h19_23 (ChainAt.cons partW742k19h19_24 (ChainAt.cons partW742k19h19_25 (ChainAt.cons partW742k19h19_26 (chainW742k19h19_27))))) (ChainAt.cons partW742k19h19_37 (ChainAt.cons partW742k19h19_38 (ChainAt.cons partW742k19h19_39 (chainW742k19h19_40))))

private theorem partW742k19h19_86 : entry false policyW742k19h19 19 19 72680 71313 5 1100117 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_87 : entry false policyW742k19h19 19 19 71313 70110 5 1084805 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_88 : entry false policyW742k19h19 19 19 70110 69246 5 1072081 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_89 : entry false policyW742k19h19 19 19 69246 68532 5 1063315 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_90 : entry false policyW742k19h19 19 19 68532 67957 5 1056281 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_91 : entry false policyW742k19h19 19 19 67957 67562 5 1050747 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_92 : entry false policyW742k19h19 19 19 67562 67287 5 1047007 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_93 : entry false policyW742k19h19 19 19 67287 66966 5 1044433 78906 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_95 : entry false policyW742k19h19 19 19 66966 65039 5 1041455 78906 111629 = true := by
  decide +kernel

private theorem partW742k19h19_96 : entry false policyW742k19h19 19 19 65039 63616 5 1024195 78906 111629 = true := by
  decide +kernel

private theorem partW742k19h19_97 : entry false policyW742k19h19 19 19 63616 62763 5 1012049 78906 111629 = true := by
  decide +kernel

private theorem partW742k19h19_98 : entry false policyW742k19h19 19 19 62763 62249 5 1004985 78906 111629 = true := by
  decide +kernel

private theorem partW742k19h19_99 : entry false policyW742k19h19 19 19 62249 61886 5 1000801 78906 111629 = true := by
  decide +kernel

private theorem partW742k19h19_101 : entry false policyW742k19h19 19 19 61886 60558 5 997877 78906 95267 = true := by
  decide +kernel

private theorem partW742k19h19_102 : entry false policyW742k19h19 19 19 60558 59741 5 987143 78906 95267 = true := by
  decide +kernel

private theorem partW742k19h19_103 : entry false policyW742k19h19 19 19 59741 59194 5 980481 78906 95267 = true := by
  decide +kernel

private theorem partW742k19h19_104 : entry false policyW742k19h19 19 19 59194 58842 5 975995 78906 95267 = true := by
  decide +kernel

private theorem partW742k19h19_106 : entry false policyW742k19h19 19 19 58842 57883 5 973097 78906 87086 = true := by
  decide +kernel

private theorem partW742k19h19_107 : entry false policyW742k19h19 19 19 57883 57233 5 965156 78906 87086 = true := by
  decide +kernel

private theorem partW742k19h19_108 : entry false policyW742k19h19 19 19 57233 56130 5 959738 78906 87086 = true := by
  decide +kernel

private theorem partW742k19h19_109 : entry false policyW742k19h19 19 19 56130 54251 5 950472 78906 87086 = true := by
  decide +kernel

private theorem partW742k19h19_110 : entry false policyW742k19h19 19 19 54251 50949 5 934474 78906 87086 = true := by
  decide +kernel

private theorem partW742k19h19_111 : entry false policyW742k19h19 19 19 50949 45129 5 905676 78906 87086 = true := by
  decide +kernel

private theorem partW742k19h19_112 : entry false policyW742k19h19 19 19 45129 34134 5 852544 78906 87086 = true := by
  decide +kernel

private theorem chainW742k19h19_113 : ChainAt false policyW742k19h19 19 19 34134 78906 87086 :=
  ChainAt.close (by decide +kernel : min 87086 (Maple.exteriorCost 34134) < 78906)

private theorem chainW742k19h19_111 : ChainAt false policyW742k19h19 19 19 50949 78906 87086 :=
  ChainAt.cons partW742k19h19_111 (ChainAt.cons partW742k19h19_112 (chainW742k19h19_113))

private theorem partW742k19h19_114 : entry false policyW742k19h19 19 19 58842 57747 5 973097 87086 95267 = true := by
  decide +kernel

private theorem partW742k19h19_115 : entry false policyW742k19h19 19 19 57747 56904 5 964026 87086 95267 = true := by
  decide +kernel

private theorem partW742k19h19_116 : entry false policyW742k19h19 19 19 56904 55450 5 956984 87086 95267 = true := by
  decide +kernel

private theorem partW742k19h19_117 : entry false policyW742k19h19 19 19 55450 52893 5 944714 87086 95267 = true := by
  decide +kernel

private theorem partW742k19h19_118 : entry false policyW742k19h19 19 19 52893 48344 5 922740 87086 95267 = true := by
  decide +kernel

private theorem partW742k19h19_119 : entry false policyW742k19h19 19 19 48344 39675 5 882292 87086 95267 = true := by
  decide +kernel

private theorem chainW742k19h19_120 : ChainAt false policyW742k19h19 19 19 39675 87086 95267 :=
  ChainAt.close (by decide +kernel : min 95267 (Maple.exteriorCost 39675) < 87086)

private theorem chainW742k19h19_119 : ChainAt false policyW742k19h19 19 19 48344 87086 95267 :=
  ChainAt.cons partW742k19h19_119 (chainW742k19h19_120)

private theorem chainW742k19h19_105 : ChainAt false policyW742k19h19 19 19 58842 78906 95267 :=
  ChainAt.split (mid:=87086) (ChainAt.cons partW742k19h19_106 (ChainAt.cons partW742k19h19_107 (ChainAt.cons partW742k19h19_108 (ChainAt.cons partW742k19h19_109 (ChainAt.cons partW742k19h19_110 (chainW742k19h19_111)))))) (ChainAt.cons partW742k19h19_114 (ChainAt.cons partW742k19h19_115 (ChainAt.cons partW742k19h19_116 (ChainAt.cons partW742k19h19_117 (ChainAt.cons partW742k19h19_118 (chainW742k19h19_119))))))

private theorem partW742k19h19_121 : entry false policyW742k19h19 19 19 61886 60408 5 997877 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_122 : entry false policyW742k19h19 19 19 60408 59339 5 985923 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_123 : entry false policyW742k19h19 19 19 59339 58622 5 977185 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_124 : entry false policyW742k19h19 19 19 58622 58110 5 971281 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_125 : entry false policyW742k19h19 19 19 58110 57775 5 967043 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_126 : entry false policyW742k19h19 19 19 57775 57443 5 964258 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_127 : entry false policyW742k19h19 19 19 57443 56734 5 961492 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_128 : entry false policyW742k19h19 19 19 56734 55467 5 955558 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_129 : entry false policyW742k19h19 19 19 55467 53159 5 944858 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_130 : entry false policyW742k19h19 19 19 53159 48897 5 925050 95267 111629 = true := by
  decide +kernel

private theorem partW742k19h19_131 : entry false policyW742k19h19 19 19 48897 39766 5 887308 95267 111629 = true := by
  decide +kernel

private theorem chainW742k19h19_132 : ChainAt false policyW742k19h19 19 19 39766 95267 111629 :=
  ChainAt.close (by decide +kernel : min 111629 (Maple.exteriorCost 39766) < 95267)

private theorem chainW742k19h19_131 : ChainAt false policyW742k19h19 19 19 48897 95267 111629 :=
  ChainAt.cons partW742k19h19_131 (chainW742k19h19_132)

private theorem chainW742k19h19_100 : ChainAt false policyW742k19h19 19 19 61886 78906 111629 :=
  ChainAt.split (mid:=95267) (ChainAt.cons partW742k19h19_101 (ChainAt.cons partW742k19h19_102 (ChainAt.cons partW742k19h19_103 (ChainAt.cons partW742k19h19_104 (chainW742k19h19_105))))) (ChainAt.cons partW742k19h19_121 (ChainAt.cons partW742k19h19_122 (ChainAt.cons partW742k19h19_123 (ChainAt.cons partW742k19h19_124 (ChainAt.cons partW742k19h19_125 (ChainAt.cons partW742k19h19_126 (ChainAt.cons partW742k19h19_127 (ChainAt.cons partW742k19h19_128 (ChainAt.cons partW742k19h19_129 (ChainAt.cons partW742k19h19_130 (chainW742k19h19_131)))))))))))

private theorem chainW742k19h19_97 : ChainAt false policyW742k19h19 19 19 63616 78906 111629 :=
  ChainAt.cons partW742k19h19_97 (ChainAt.cons partW742k19h19_98 (ChainAt.cons partW742k19h19_99 (chainW742k19h19_100)))

private theorem partW742k19h19_133 : entry false policyW742k19h19 19 19 66966 64694 5 1041455 111629 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_134 : entry false policyW742k19h19 19 19 64694 62532 5 1021207 111629 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_135 : entry false policyW742k19h19 19 19 62532 60643 5 1003099 111629 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_136 : entry false policyW742k19h19 19 19 60643 58860 5 987833 111629 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_137 : entry false policyW742k19h19 19 19 58860 56977 5 973245 111629 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_138 : entry false policyW742k19h19 19 19 56977 54268 5 957596 111629 1000000 = true := by
  decide +kernel

private theorem partW742k19h19_139 : entry false policyW742k19h19 19 19 54268 48091 5 934620 111629 1000000 = true := by
  decide +kernel

private theorem chainW742k19h19_140 : ChainAt false policyW742k19h19 19 19 48091 111629 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48091) < 111629)

private theorem chainW742k19h19_135 : ChainAt false policyW742k19h19 19 19 62532 111629 1000000 :=
  ChainAt.cons partW742k19h19_135 (ChainAt.cons partW742k19h19_136 (ChainAt.cons partW742k19h19_137 (ChainAt.cons partW742k19h19_138 (ChainAt.cons partW742k19h19_139 (chainW742k19h19_140)))))

private theorem chainW742k19h19_94 : ChainAt false policyW742k19h19 19 19 66966 78906 1000000 :=
  ChainAt.split (mid:=111629) (ChainAt.cons partW742k19h19_95 (ChainAt.cons partW742k19h19_96 (chainW742k19h19_97))) (ChainAt.cons partW742k19h19_133 (ChainAt.cons partW742k19h19_134 (chainW742k19h19_135)))

private theorem chainW742k19h19_15 : ChainAt false policyW742k19h19 19 19 72680 0 1000000 :=
  ChainAt.split (mid:=78906) (ChainAt.cons partW742k19h19_16 (ChainAt.cons partW742k19h19_17 (ChainAt.cons partW742k19h19_18 (ChainAt.cons partW742k19h19_19 (ChainAt.cons partW742k19h19_20 (ChainAt.cons partW742k19h19_21 (chainW742k19h19_22))))))) (ChainAt.cons partW742k19h19_86 (ChainAt.cons partW742k19h19_87 (ChainAt.cons partW742k19h19_88 (ChainAt.cons partW742k19h19_89 (ChainAt.cons partW742k19h19_90 (ChainAt.cons partW742k19h19_91 (ChainAt.cons partW742k19h19_92 (ChainAt.cons partW742k19h19_93 (chainW742k19h19_94)))))))))

private theorem chainW742k19h19_13 : ChainAt false policyW742k19h19 19 19 73206 0 1000000 :=
  ChainAt.cons partW742k19h19_13 (ChainAt.cons partW742k19h19_14 (chainW742k19h19_15))

private theorem coverW742k19h19 : Covers false policyW742k19h19 19 19 :=
  ChainAt.cons partW742k19h19_0 (ChainAt.cons partW742k19h19_1 (ChainAt.cons partW742k19h19_2 (ChainAt.cons partW742k19h19_3 (ChainAt.cons partW742k19h19_4 (ChainAt.cons partW742k19h19_5 (ChainAt.cons partW742k19h19_6 (ChainAt.cons partW742k19h19_7 (ChainAt.cons partW742k19h19_8 (ChainAt.cons partW742k19h19_9 (ChainAt.cons partW742k19h19_10 (ChainAt.cons partW742k19h19_11 (ChainAt.cons partW742k19h19_12 (chainW742k19h19_13)))))))))))))

theorem rangeW742k19h19 : Section false 742 743 19 19 :=
  section_of (p:=8904) (u:=98429) (P:=42141) coverW742k19h19 tollW742k19h19 gainW742k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
