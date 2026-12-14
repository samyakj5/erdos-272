module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 741 to 741, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW741k19h19 : Mid.Policy := ⟨741, 741, 8, 5, 8914, 98423, false⟩

private theorem gainW741k19h19 : WorstPoint.Gram.checkGain false 19 42024 741 1 = true := by
  decide +kernel

private theorem tollW741k19h19 : WorstPoint.hitToll policyW741k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW741k19h19_0 : entry false policyW741k19h19 19 19 254000 137978 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_1 : entry false policyW741k19h19 19 19 137978 118636 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_2 : entry false policyW741k19h19 19 19 118636 103412 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_3 : entry false policyW741k19h19 19 19 103412 93870 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_4 : entry false policyW741k19h19 19 19 93870 87921 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_5 : entry false policyW741k19h19 19 19 87921 84755 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_6 : entry false policyW741k19h19 19 19 84755 82567 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_7 : entry false policyW741k19h19 19 19 82567 79712 5 1311519 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_8 : entry false policyW741k19h19 19 19 79712 77329 5 1205683 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_9 : entry false policyW741k19h19 19 19 77329 75619 5 1162317 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_10 : entry false policyW741k19h19 19 19 75619 74577 5 1137099 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_11 : entry false policyW741k19h19 19 19 74577 73946 5 1123231 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_12 : entry false policyW741k19h19 19 19 73946 73465 5 1115267 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_13 : entry false policyW741k19h19 19 19 73465 73160 5 1109389 0 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_15 : entry false policyW741k19h19 19 19 73160 68891 5 1105741 0 79477 = true := by
  decide +kernel

private theorem partW741k19h19_16 : entry false policyW741k19h19 19 19 68891 66356 5 1059795 0 79477 = true := by
  decide +kernel

private theorem partW741k19h19_17 : entry false policyW741k19h19 19 19 66356 64885 5 1035883 0 79477 = true := by
  decide +kernel

private theorem partW741k19h19_18 : entry false policyW741k19h19 19 19 64885 63784 5 1022857 0 79477 = true := by
  decide +kernel

private theorem partW741k19h19_19 : entry false policyW741k19h19 19 19 63784 63241 5 1013459 0 79477 = true := by
  decide +kernel

private theorem partW741k19h19_20 : entry false policyW741k19h19 19 19 63241 62937 5 1008925 0 79477 = true := by
  decide +kernel

private theorem partW741k19h19_22 : entry false policyW741k19h19 19 19 62937 60624 5 1006413 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_23 : entry false policyW741k19h19 19 19 60624 59327 5 987679 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_24 : entry false policyW741k19h19 19 19 59327 58607 5 977087 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_25 : entry false policyW741k19h19 19 19 58607 58193 5 971157 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_26 : entry false policyW741k19h19 19 19 58193 57873 5 967730 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_27 : entry false policyW741k19h19 19 19 57873 57362 5 965074 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_28 : entry false policyW741k19h19 19 19 57362 56453 5 960816 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_29 : entry false policyW741k19h19 19 19 56453 54967 5 953194 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_30 : entry false policyW741k19h19 19 19 54967 52483 5 940602 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_31 : entry false policyW741k19h19 19 19 52483 48425 5 919168 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_32 : entry false policyW741k19h19 19 19 48425 41553 5 883028 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_33 : entry false policyW741k19h19 19 19 41553 29404 4 818184 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_34 : entry false policyW741k19h19 19 19 29404 6492 4 688704 0 39738 = true := by
  decide +kernel

private theorem partW741k19h19_35 : entry false policyW741k19h19 19 19 6492 0 2 325092 0 39738 = true := by
  decide +kernel

private theorem chainW741k19h19_27 : ChainAt false policyW741k19h19 19 19 57873 0 39738 :=
  ChainAt.cons partW741k19h19_27 (ChainAt.cons partW741k19h19_28 (ChainAt.cons partW741k19h19_29 (ChainAt.cons partW741k19h19_30 (ChainAt.cons partW741k19h19_31 (ChainAt.cons partW741k19h19_32 (ChainAt.cons partW741k19h19_33 (ChainAt.cons partW741k19h19_34 (ChainAt.endAt partW741k19h19_35))))))))

private theorem partW741k19h19_36 : entry false policyW741k19h19 19 19 62937 62143 5 1006413 39738 79477 = true := by
  decide +kernel

private theorem partW741k19h19_37 : entry false policyW741k19h19 19 19 62143 61638 5 999945 39738 79477 = true := by
  decide +kernel

private theorem partW741k19h19_38 : entry false policyW741k19h19 19 19 61638 61350 5 995883 39738 79477 = true := by
  decide +kernel

private theorem partW741k19h19_40 : entry false policyW741k19h19 19 19 61350 59944 5 993559 39738 59607 = true := by
  decide +kernel

private theorem partW741k19h19_41 : entry false policyW741k19h19 19 19 59944 59141 5 982141 39738 59607 = true := by
  decide +kernel

private theorem partW741k19h19_42 : entry false policyW741k19h19 19 19 59141 58684 5 975559 39738 59607 = true := by
  decide +kernel

private theorem partW741k19h19_43 : entry false policyW741k19h19 19 19 58684 58403 5 971793 39738 59607 = true := by
  decide +kernel

private theorem partW741k19h19_45 : entry false policyW741k19h19 19 19 58403 57468 5 969471 39738 49672 = true := by
  decide +kernel

private theorem partW741k19h19_46 : entry false policyW741k19h19 19 19 57468 56103 5 961700 39738 49672 = true := by
  decide +kernel

private theorem partW741k19h19_47 : entry false policyW741k19h19 19 19 56103 53890 5 950244 39738 49672 = true := by
  decide +kernel

private theorem partW741k19h19_48 : entry false policyW741k19h19 19 19 53890 50158 5 931370 39738 49672 = true := by
  decide +kernel

private theorem partW741k19h19_49 : entry false policyW741k19h19 19 19 50158 43789 5 898640 39738 49672 = true := by
  decide +kernel

private theorem partW741k19h19_50 : entry false policyW741k19h19 19 19 43789 32744 5 839834 39738 49672 = true := by
  decide +kernel

private theorem partW741k19h19_51 : entry false policyW741k19h19 19 19 32744 12247 4 726614 39738 49672 = true := by
  decide +kernel

private theorem chainW741k19h19_52 : ChainAt false policyW741k19h19 19 19 12247 39738 49672 :=
  ChainAt.close (by decide +kernel : min 49672 (Maple.exteriorCost 12247) < 39738)

private theorem partW741k19h19_53 : entry false policyW741k19h19 19 19 58403 57687 5 969471 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_54 : entry false policyW741k19h19 19 19 57687 56672 5 963526 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_55 : entry false policyW741k19h19 19 19 56672 55004 5 955036 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_56 : entry false policyW741k19h19 19 19 55004 52190 5 940918 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_57 : entry false policyW741k19h19 19 19 52190 47421 5 916606 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_58 : entry false policyW741k19h19 19 19 47421 39213 5 873856 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_59 : entry false policyW741k19h19 19 19 39213 24415 5 794892 49672 59607 = true := by
  decide +kernel

private theorem partW741k19h19_60 : entry false policyW741k19h19 19 19 24415 0 4 627812 49672 59607 = true := by
  decide +kernel

private theorem chainW741k19h19_44 : ChainAt false policyW741k19h19 19 19 58403 39738 59607 :=
  ChainAt.split (mid:=49672) (ChainAt.cons partW741k19h19_45 (ChainAt.cons partW741k19h19_46 (ChainAt.cons partW741k19h19_47 (ChainAt.cons partW741k19h19_48 (ChainAt.cons partW741k19h19_49 (ChainAt.cons partW741k19h19_50 (ChainAt.cons partW741k19h19_51 (chainW741k19h19_52)))))))) (ChainAt.cons partW741k19h19_53 (ChainAt.cons partW741k19h19_54 (ChainAt.cons partW741k19h19_55 (ChainAt.cons partW741k19h19_56 (ChainAt.cons partW741k19h19_57 (ChainAt.cons partW741k19h19_58 (ChainAt.cons partW741k19h19_59 (ChainAt.endAt partW741k19h19_60))))))))

private theorem chainW741k19h19_41 : ChainAt false policyW741k19h19 19 19 59944 39738 59607 :=
  ChainAt.cons partW741k19h19_41 (ChainAt.cons partW741k19h19_42 (ChainAt.cons partW741k19h19_43 (chainW741k19h19_44)))

private theorem partW741k19h19_61 : entry false policyW741k19h19 19 19 61350 60413 5 993559 59607 79477 = true := by
  decide +kernel

private theorem partW741k19h19_62 : entry false policyW741k19h19 19 19 60413 59829 5 985965 59607 79477 = true := by
  decide +kernel

private theorem partW741k19h19_63 : entry false policyW741k19h19 19 19 59829 59506 5 981201 59607 79477 = true := by
  decide +kernel

private theorem partW741k19h19_65 : entry false policyW741k19h19 19 19 59506 58501 5 978557 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_66 : entry false policyW741k19h19 19 19 58501 57879 5 970281 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_67 : entry false policyW741k19h19 19 19 57879 57097 5 965124 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_68 : entry false policyW741k19h19 19 19 57097 55839 5 958600 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_69 : entry false policyW741k19h19 19 19 55839 53726 5 948012 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_70 : entry false policyW741k19h19 19 19 53726 50165 5 929956 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_71 : entry false policyW741k19h19 19 19 50165 43974 5 898702 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_72 : entry false policyW741k19h19 19 19 43974 32967 5 841600 59607 69542 = true := by
  decide +kernel

private theorem partW741k19h19_73 : entry false policyW741k19h19 19 19 32967 11518 5 729074 59607 69542 = true := by
  decide +kernel

private theorem chainW741k19h19_74 : ChainAt false policyW741k19h19 19 19 11518 59607 69542 :=
  ChainAt.close (by decide +kernel : min 69542 (Maple.exteriorCost 11518) < 59607)

private theorem partW741k19h19_75 : entry false policyW741k19h19 19 19 59506 58639 5 978557 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_76 : entry false policyW741k19h19 19 19 58639 58031 5 971421 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_77 : entry false policyW741k19h19 19 19 58031 57442 5 966386 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_78 : entry false policyW741k19h19 19 19 57442 56464 5 961484 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_79 : entry false policyW741k19h19 19 19 56464 54832 5 953288 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_80 : entry false policyW741k19h19 19 19 54832 52026 5 939450 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_81 : entry false policyW741k19h19 19 19 52026 47161 5 915170 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_82 : entry false policyW741k19h19 19 19 47161 38574 5 871464 69542 79477 = true := by
  decide +kernel

private theorem partW741k19h19_83 : entry false policyW741k19h19 19 19 38574 21847 5 788412 69542 79477 = true := by
  decide +kernel

private theorem chainW741k19h19_84 : ChainAt false policyW741k19h19 19 19 21847 69542 79477 :=
  ChainAt.close (by decide +kernel : min 79477 (Maple.exteriorCost 21847) < 69542)

private theorem chainW741k19h19_64 : ChainAt false policyW741k19h19 19 19 59506 59607 79477 :=
  ChainAt.split (mid:=69542) (ChainAt.cons partW741k19h19_65 (ChainAt.cons partW741k19h19_66 (ChainAt.cons partW741k19h19_67 (ChainAt.cons partW741k19h19_68 (ChainAt.cons partW741k19h19_69 (ChainAt.cons partW741k19h19_70 (ChainAt.cons partW741k19h19_71 (ChainAt.cons partW741k19h19_72 (ChainAt.cons partW741k19h19_73 (chainW741k19h19_74)))))))))) (ChainAt.cons partW741k19h19_75 (ChainAt.cons partW741k19h19_76 (ChainAt.cons partW741k19h19_77 (ChainAt.cons partW741k19h19_78 (ChainAt.cons partW741k19h19_79 (ChainAt.cons partW741k19h19_80 (ChainAt.cons partW741k19h19_81 (ChainAt.cons partW741k19h19_82 (ChainAt.cons partW741k19h19_83 (chainW741k19h19_84))))))))))

private theorem chainW741k19h19_62 : ChainAt false policyW741k19h19 19 19 60413 59607 79477 :=
  ChainAt.cons partW741k19h19_62 (ChainAt.cons partW741k19h19_63 (chainW741k19h19_64))

private theorem chainW741k19h19_39 : ChainAt false policyW741k19h19 19 19 61350 39738 79477 :=
  ChainAt.split (mid:=59607) (ChainAt.cons partW741k19h19_40 (chainW741k19h19_41)) (ChainAt.cons partW741k19h19_61 (chainW741k19h19_62))

private theorem chainW741k19h19_21 : ChainAt false policyW741k19h19 19 19 62937 0 79477 :=
  ChainAt.split (mid:=39738) (ChainAt.cons partW741k19h19_22 (ChainAt.cons partW741k19h19_23 (ChainAt.cons partW741k19h19_24 (ChainAt.cons partW741k19h19_25 (ChainAt.cons partW741k19h19_26 (chainW741k19h19_27)))))) (ChainAt.cons partW741k19h19_36 (ChainAt.cons partW741k19h19_37 (ChainAt.cons partW741k19h19_38 (chainW741k19h19_39))))

private theorem partW741k19h19_85 : entry false policyW741k19h19 19 19 73160 71741 5 1105741 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_86 : entry false policyW741k19h19 19 19 71741 70529 5 1089495 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_87 : entry false policyW741k19h19 19 19 70529 69623 5 1076441 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_88 : entry false policyW741k19h19 19 19 69623 68876 5 1067103 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_89 : entry false policyW741k19h19 19 19 68876 68366 5 1059647 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_90 : entry false policyW741k19h19 19 19 68366 67932 5 1054673 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_91 : entry false policyW741k19h19 19 19 67932 67622 5 1050509 79477 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_93 : entry false policyW741k19h19 19 19 67622 65696 5 1047571 79477 112681 = true := by
  decide +kernel

private theorem partW741k19h19_94 : entry false policyW741k19h19 19 19 65696 64390 5 1029969 79477 112681 = true := by
  decide +kernel

private theorem partW741k19h19_95 : entry false policyW741k19h19 19 19 64390 63377 5 1018597 79477 112681 = true := by
  decide +kernel

private theorem partW741k19h19_96 : entry false policyW741k19h19 19 19 63377 62771 5 1010055 79477 112681 = true := by
  decide +kernel

private theorem partW741k19h19_97 : entry false policyW741k19h19 19 19 62771 62381 5 1005051 79477 112681 = true := by
  decide +kernel

private theorem partW741k19h19_98 : entry false policyW741k19h19 19 19 62381 62106 5 1001871 79477 112681 = true := by
  decide +kernel

private theorem partW741k19h19_100 : entry false policyW741k19h19 19 19 62106 60828 5 999647 79477 96079 = true := by
  decide +kernel

private theorem partW741k19h19_101 : entry false policyW741k19h19 19 19 60828 60062 5 989335 79477 96079 = true := by
  decide +kernel

private theorem partW741k19h19_102 : entry false policyW741k19h19 19 19 60062 59513 5 983103 79477 96079 = true := by
  decide +kernel

private theorem partW741k19h19_103 : entry false policyW741k19h19 19 19 59513 59196 5 978613 79477 96079 = true := by
  decide +kernel

private theorem partW741k19h19_104 : entry false policyW741k19h19 19 19 59196 58965 5 976011 79477 96079 = true := by
  decide +kernel

private theorem partW741k19h19_106 : entry false policyW741k19h19 19 19 58965 58080 5 974111 79477 87778 = true := by
  decide +kernel

private theorem partW741k19h19_107 : entry false policyW741k19h19 19 19 58080 57387 5 966792 79477 87778 = true := by
  decide +kernel

private theorem partW741k19h19_108 : entry false policyW741k19h19 19 19 57387 56225 5 961024 79477 87778 = true := by
  decide +kernel

private theorem partW741k19h19_109 : entry false policyW741k19h19 19 19 56225 54247 5 951274 79477 87778 = true := by
  decide +kernel

private theorem partW741k19h19_110 : entry false policyW741k19h19 19 19 54247 50790 5 934440 79477 87778 = true := by
  decide +kernel

private theorem partW741k19h19_111 : entry false policyW741k19h19 19 19 50790 44623 5 904266 79477 87778 = true := by
  decide +kernel

private theorem partW741k19h19_112 : entry false policyW741k19h19 19 19 44623 32851 5 847768 79477 87778 = true := by
  decide +kernel

private theorem chainW741k19h19_113 : ChainAt false policyW741k19h19 19 19 32851 79477 87778 :=
  ChainAt.close (by decide +kernel : min 87778 (Maple.exteriorCost 32851) < 79477)

private theorem chainW741k19h19_111 : ChainAt false policyW741k19h19 19 19 50790 79477 87778 :=
  ChainAt.cons partW741k19h19_111 (ChainAt.cons partW741k19h19_112 (chainW741k19h19_113))

private theorem partW741k19h19_114 : entry false policyW741k19h19 19 19 58965 57929 5 974111 87778 96079 = true := by
  decide +kernel

private theorem partW741k19h19_115 : entry false policyW741k19h19 19 19 57929 57028 5 965538 87778 96079 = true := by
  decide +kernel

private theorem partW741k19h19_116 : entry false policyW741k19h19 19 19 57028 55464 5 958022 87778 96079 = true := by
  decide +kernel

private theorem partW741k19h19_117 : entry false policyW741k19h19 19 19 55464 52746 5 944832 87778 96079 = true := by
  decide +kernel

private theorem partW741k19h19_118 : entry false policyW741k19h19 19 19 52746 47904 5 921460 87778 96079 = true := by
  decide +kernel

private theorem partW741k19h19_119 : entry false policyW741k19h19 19 19 47904 38637 5 878280 87778 96079 = true := by
  decide +kernel

private theorem chainW741k19h19_120 : ChainAt false policyW741k19h19 19 19 38637 87778 96079 :=
  ChainAt.close (by decide +kernel : min 96079 (Maple.exteriorCost 38637) < 87778)

private theorem chainW741k19h19_119 : ChainAt false policyW741k19h19 19 19 47904 87778 96079 :=
  ChainAt.cons partW741k19h19_119 (chainW741k19h19_120)

private theorem chainW741k19h19_105 : ChainAt false policyW741k19h19 19 19 58965 79477 96079 :=
  ChainAt.split (mid:=87778) (ChainAt.cons partW741k19h19_106 (ChainAt.cons partW741k19h19_107 (ChainAt.cons partW741k19h19_108 (ChainAt.cons partW741k19h19_109 (ChainAt.cons partW741k19h19_110 (chainW741k19h19_111)))))) (ChainAt.cons partW741k19h19_114 (ChainAt.cons partW741k19h19_115 (ChainAt.cons partW741k19h19_116 (ChainAt.cons partW741k19h19_117 (ChainAt.cons partW741k19h19_118 (chainW741k19h19_119))))))

private theorem partW741k19h19_121 : entry false policyW741k19h19 19 19 62106 60657 5 999647 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_122 : entry false policyW741k19h19 19 19 60657 59699 5 987947 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_123 : entry false policyW741k19h19 19 19 59699 58970 5 980137 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_124 : entry false policyW741k19h19 19 19 58970 58460 5 974151 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_125 : entry false policyW741k19h19 19 19 58460 58105 5 969943 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_126 : entry false policyW741k19h19 19 19 58105 57837 5 967000 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_127 : entry false policyW741k19h19 19 19 57837 57375 5 964774 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_128 : entry false policyW741k19h19 19 19 57375 56443 5 960924 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_129 : entry false policyW741k19h19 19 19 56443 54753 5 953110 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_130 : entry false policyW741k19h19 19 19 54753 51675 5 938776 96079 112681 = true := by
  decide +kernel

private theorem partW741k19h19_131 : entry false policyW741k19h19 19 19 51675 45689 5 912086 96079 112681 = true := by
  decide +kernel

private theorem chainW741k19h19_132 : ChainAt false policyW741k19h19 19 19 45689 96079 112681 :=
  ChainAt.close (by decide +kernel : min 112681 (Maple.exteriorCost 45689) < 96079)

private theorem chainW741k19h19_99 : ChainAt false policyW741k19h19 19 19 62106 79477 112681 :=
  ChainAt.split (mid:=96079) (ChainAt.cons partW741k19h19_100 (ChainAt.cons partW741k19h19_101 (ChainAt.cons partW741k19h19_102 (ChainAt.cons partW741k19h19_103 (ChainAt.cons partW741k19h19_104 (chainW741k19h19_105)))))) (ChainAt.cons partW741k19h19_121 (ChainAt.cons partW741k19h19_122 (ChainAt.cons partW741k19h19_123 (ChainAt.cons partW741k19h19_124 (ChainAt.cons partW741k19h19_125 (ChainAt.cons partW741k19h19_126 (ChainAt.cons partW741k19h19_127 (ChainAt.cons partW741k19h19_128 (ChainAt.cons partW741k19h19_129 (ChainAt.cons partW741k19h19_130 (ChainAt.cons partW741k19h19_131 (chainW741k19h19_132))))))))))))

private theorem chainW741k19h19_97 : ChainAt false policyW741k19h19 19 19 62771 79477 112681 :=
  ChainAt.cons partW741k19h19_97 (ChainAt.cons partW741k19h19_98 (chainW741k19h19_99))

private theorem partW741k19h19_133 : entry false policyW741k19h19 19 19 67622 65454 5 1047571 112681 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_134 : entry false policyW741k19h19 19 19 65454 63433 5 1027829 112681 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_135 : entry false policyW741k19h19 19 19 63433 61473 5 1010521 112681 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_136 : entry false policyW741k19h19 19 19 61473 59607 5 994551 112681 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_137 : entry false policyW741k19h19 19 19 59607 57658 5 979383 112681 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_138 : entry false policyW741k19h19 19 19 57658 55436 5 963284 112681 1000000 = true := by
  decide +kernel

private theorem partW741k19h19_139 : entry false policyW741k19h19 19 19 55436 50479 5 944596 112681 1000000 = true := by
  decide +kernel

private theorem chainW741k19h19_140 : ChainAt false policyW741k19h19 19 19 50479 112681 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 50479) < 112681)

private theorem chainW741k19h19_137 : ChainAt false policyW741k19h19 19 19 59607 112681 1000000 :=
  ChainAt.cons partW741k19h19_137 (ChainAt.cons partW741k19h19_138 (ChainAt.cons partW741k19h19_139 (chainW741k19h19_140)))

private theorem chainW741k19h19_92 : ChainAt false policyW741k19h19 19 19 67622 79477 1000000 :=
  ChainAt.split (mid:=112681) (ChainAt.cons partW741k19h19_93 (ChainAt.cons partW741k19h19_94 (ChainAt.cons partW741k19h19_95 (ChainAt.cons partW741k19h19_96 (chainW741k19h19_97))))) (ChainAt.cons partW741k19h19_133 (ChainAt.cons partW741k19h19_134 (ChainAt.cons partW741k19h19_135 (ChainAt.cons partW741k19h19_136 (chainW741k19h19_137)))))

private theorem chainW741k19h19_14 : ChainAt false policyW741k19h19 19 19 73160 0 1000000 :=
  ChainAt.split (mid:=79477) (ChainAt.cons partW741k19h19_15 (ChainAt.cons partW741k19h19_16 (ChainAt.cons partW741k19h19_17 (ChainAt.cons partW741k19h19_18 (ChainAt.cons partW741k19h19_19 (ChainAt.cons partW741k19h19_20 (chainW741k19h19_21))))))) (ChainAt.cons partW741k19h19_85 (ChainAt.cons partW741k19h19_86 (ChainAt.cons partW741k19h19_87 (ChainAt.cons partW741k19h19_88 (ChainAt.cons partW741k19h19_89 (ChainAt.cons partW741k19h19_90 (ChainAt.cons partW741k19h19_91 (chainW741k19h19_92))))))))

private theorem chainW741k19h19_13 : ChainAt false policyW741k19h19 19 19 73465 0 1000000 :=
  ChainAt.cons partW741k19h19_13 (chainW741k19h19_14)

private theorem coverW741k19h19 : Covers false policyW741k19h19 19 19 :=
  ChainAt.cons partW741k19h19_0 (ChainAt.cons partW741k19h19_1 (ChainAt.cons partW741k19h19_2 (ChainAt.cons partW741k19h19_3 (ChainAt.cons partW741k19h19_4 (ChainAt.cons partW741k19h19_5 (ChainAt.cons partW741k19h19_6 (ChainAt.cons partW741k19h19_7 (ChainAt.cons partW741k19h19_8 (ChainAt.cons partW741k19h19_9 (ChainAt.cons partW741k19h19_10 (ChainAt.cons partW741k19h19_11 (ChainAt.cons partW741k19h19_12 (chainW741k19h19_13)))))))))))))

theorem rangeW741k19h19 : Section false 741 741 19 19 :=
  section_of (p:=8914) (u:=98423) (P:=42024) coverW741k19h19 tollW741k19h19 gainW741k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
