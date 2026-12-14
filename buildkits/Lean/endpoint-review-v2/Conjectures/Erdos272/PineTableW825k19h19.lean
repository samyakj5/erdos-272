module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 825 to 849, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW825k19h19 : Mid.Policy := ⟨825, 849, 3, 2, 8109, 96873, false⟩

private theorem gainW825k19h19 : WorstPoint.Gram.checkGain false 19 42127 825 25 = true := by
  decide +kernel

private theorem tollW825k19h19 : WorstPoint.hitToll policyW825k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW825k19h19_0 : entry false policyW825k19h19 19 19 254000 127397 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_1 : entry false policyW825k19h19 19 19 127397 104691 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_2 : entry false policyW825k19h19 19 19 104691 84634 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_3 : entry false policyW825k19h19 19 19 84634 72517 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_4 : entry false policyW825k19h19 19 19 72517 65076 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_5 : entry false policyW825k19h19 19 19 65076 60389 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_6 : entry false policyW825k19h19 19 19 60389 57200 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_7 : entry false policyW825k19h19 19 19 57200 55157 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_8 : entry false policyW825k19h19 19 19 55157 53880 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_9 : entry false policyW825k19h19 19 19 53880 53066 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_10 : entry false policyW825k19h19 19 19 53066 52509 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_12 : entry false policyW825k19h19 19 19 52509 49184 5 1999 0 55601 = true := by
  decide +kernel

private theorem partW825k19h19_13 : entry false policyW825k19h19 19 19 49184 47545 5 1999 0 55601 = true := by
  decide +kernel

private theorem partW825k19h19_14 : entry false policyW825k19h19 19 19 47545 46661 5 1999 0 55601 = true := by
  decide +kernel

private theorem partW825k19h19_15 : entry false policyW825k19h19 19 19 46661 46170 5 1999 0 55601 = true := by
  decide +kernel

private theorem partW825k19h19_17 : entry false policyW825k19h19 19 19 46170 44433 5 1999 0 27800 = true := by
  decide +kernel

private theorem partW825k19h19_18 : entry false policyW825k19h19 19 19 44433 43485 5 1999 0 27800 = true := by
  decide +kernel

private theorem partW825k19h19_19 : entry false policyW825k19h19 19 19 43485 42934 5 1999 0 27800 = true := by
  decide +kernel

private theorem partW825k19h19_21 : entry false policyW825k19h19 19 19 42934 41950 5 1999 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_22 : entry false policyW825k19h19 19 19 41950 41192 5 1000 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_23 : entry false policyW825k19h19 19 19 41192 39889 5 1000 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_24 : entry false policyW825k19h19 19 19 39889 37552 5 1000 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_25 : entry false policyW825k19h19 19 19 37552 33430 5 1000 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_26 : entry false policyW825k19h19 19 19 33430 25836 4 1000 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_27 : entry false policyW825k19h19 19 19 25836 10278 4 1000 0 13900 = true := by
  decide +kernel

private theorem partW825k19h19_28 : entry false policyW825k19h19 19 19 10278 0 2 1000 0 13900 = true := by
  decide +kernel

private theorem chainW825k19h19_27 : ChainAt false policyW825k19h19 19 19 25836 0 13900 :=
  ChainAt.cons partW825k19h19_27 (ChainAt.endAt partW825k19h19_28)

private theorem partW825k19h19_29 : entry false policyW825k19h19 19 19 42934 42399 5 1999 13900 27800 = true := by
  decide +kernel

private theorem partW825k19h19_31 : entry false policyW825k19h19 19 19 42399 41749 5 1999 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_32 : entry false policyW825k19h19 19 19 41749 40941 5 1000 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_33 : entry false policyW825k19h19 19 19 40941 39539 5 1000 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_34 : entry false policyW825k19h19 19 19 39539 37010 5 1000 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_35 : entry false policyW825k19h19 19 19 37010 32542 5 1000 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_36 : entry false policyW825k19h19 19 19 32542 24257 4 1000 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_37 : entry false policyW825k19h19 19 19 24257 7128 4 1000 13900 20850 = true := by
  decide +kernel

private theorem partW825k19h19_38 : entry false policyW825k19h19 19 19 7128 0 2 1000 13900 20850 = true := by
  decide +kernel

private theorem chainW825k19h19_35 : ChainAt false policyW825k19h19 19 19 37010 13900 20850 :=
  ChainAt.cons partW825k19h19_35 (ChainAt.cons partW825k19h19_36 (ChainAt.cons partW825k19h19_37 (ChainAt.endAt partW825k19h19_38)))

private theorem partW825k19h19_39 : entry false policyW825k19h19 19 19 42399 41917 5 1999 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_40 : entry false policyW825k19h19 19 19 41917 41377 5 1000 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_41 : entry false policyW825k19h19 19 19 41377 40436 5 1000 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_42 : entry false policyW825k19h19 19 19 40436 38693 5 1000 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_43 : entry false policyW825k19h19 19 19 38693 35607 5 1000 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_44 : entry false policyW825k19h19 19 19 35607 30100 5 1000 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_45 : entry false policyW825k19h19 19 19 30100 19619 4 1000 20850 27800 = true := by
  decide +kernel

private theorem partW825k19h19_46 : entry false policyW825k19h19 19 19 19619 0 4 1000 20850 27800 = true := by
  decide +kernel

private theorem chainW825k19h19_43 : ChainAt false policyW825k19h19 19 19 38693 20850 27800 :=
  ChainAt.cons partW825k19h19_43 (ChainAt.cons partW825k19h19_44 (ChainAt.cons partW825k19h19_45 (ChainAt.endAt partW825k19h19_46)))

private theorem chainW825k19h19_30 : ChainAt false policyW825k19h19 19 19 42399 13900 27800 :=
  ChainAt.split (mid:=20850) (ChainAt.cons partW825k19h19_31 (ChainAt.cons partW825k19h19_32 (ChainAt.cons partW825k19h19_33 (ChainAt.cons partW825k19h19_34 (chainW825k19h19_35))))) (ChainAt.cons partW825k19h19_39 (ChainAt.cons partW825k19h19_40 (ChainAt.cons partW825k19h19_41 (ChainAt.cons partW825k19h19_42 (chainW825k19h19_43)))))

private theorem chainW825k19h19_20 : ChainAt false policyW825k19h19 19 19 42934 0 27800 :=
  ChainAt.split (mid:=13900) (ChainAt.cons partW825k19h19_21 (ChainAt.cons partW825k19h19_22 (ChainAt.cons partW825k19h19_23 (ChainAt.cons partW825k19h19_24 (ChainAt.cons partW825k19h19_25 (ChainAt.cons partW825k19h19_26 (chainW825k19h19_27))))))) (ChainAt.cons partW825k19h19_29 (chainW825k19h19_30))

private theorem partW825k19h19_47 : entry false policyW825k19h19 19 19 46170 45273 5 1999 27800 55601 = true := by
  decide +kernel

private theorem partW825k19h19_48 : entry false policyW825k19h19 19 19 45273 44793 5 1999 27800 55601 = true := by
  decide +kernel

private theorem partW825k19h19_50 : entry false policyW825k19h19 19 19 44793 43674 5 1999 27800 41700 = true := by
  decide +kernel

private theorem partW825k19h19_51 : entry false policyW825k19h19 19 19 43674 43118 5 1999 27800 41700 = true := by
  decide +kernel

private theorem partW825k19h19_53 : entry false policyW825k19h19 19 19 43118 42444 5 1999 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_54 : entry false policyW825k19h19 19 19 42444 42083 5 1999 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_55 : entry false policyW825k19h19 19 19 42083 41806 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_56 : entry false policyW825k19h19 19 19 41806 41341 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_57 : entry false policyW825k19h19 19 19 41341 40501 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_58 : entry false policyW825k19h19 19 19 40501 38951 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_59 : entry false policyW825k19h19 19 19 38951 36152 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_60 : entry false policyW825k19h19 19 19 36152 31143 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_61 : entry false policyW825k19h19 19 19 31143 21705 5 1000 27800 34750 = true := by
  decide +kernel

private theorem partW825k19h19_62 : entry false policyW825k19h19 19 19 21705 574 4 1000 27800 34750 = true := by
  decide +kernel

private theorem chainW825k19h19_63 : ChainAt false policyW825k19h19 19 19 574 27800 34750 :=
  ChainAt.close (by decide +kernel : min 34750 (Maple.exteriorCost 574) < 27800)

private theorem chainW825k19h19_57 : ChainAt false policyW825k19h19 19 19 41341 27800 34750 :=
  ChainAt.cons partW825k19h19_57 (ChainAt.cons partW825k19h19_58 (ChainAt.cons partW825k19h19_59 (ChainAt.cons partW825k19h19_60 (ChainAt.cons partW825k19h19_61 (ChainAt.cons partW825k19h19_62 (chainW825k19h19_63))))))

private theorem partW825k19h19_64 : entry false policyW825k19h19 19 19 43118 42531 5 1999 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_65 : entry false policyW825k19h19 19 19 42531 42231 5 1999 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_66 : entry false policyW825k19h19 19 19 42231 42068 5 1999 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_67 : entry false policyW825k19h19 19 19 42068 41861 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_68 : entry false policyW825k19h19 19 19 41861 41507 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_69 : entry false policyW825k19h19 19 19 41507 40877 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_70 : entry false policyW825k19h19 19 19 40877 39806 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_71 : entry false policyW825k19h19 19 19 39806 37800 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_72 : entry false policyW825k19h19 19 19 37800 34156 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_73 : entry false policyW825k19h19 19 19 34156 27476 5 1000 34750 41700 = true := by
  decide +kernel

private theorem partW825k19h19_74 : entry false policyW825k19h19 19 19 27476 14283 4 1000 34750 41700 = true := by
  decide +kernel

private theorem chainW825k19h19_75 : ChainAt false policyW825k19h19 19 19 14283 34750 41700 :=
  ChainAt.close (by decide +kernel : min 41700 (Maple.exteriorCost 14283) < 34750)

private theorem chainW825k19h19_68 : ChainAt false policyW825k19h19 19 19 41861 34750 41700 :=
  ChainAt.cons partW825k19h19_68 (ChainAt.cons partW825k19h19_69 (ChainAt.cons partW825k19h19_70 (ChainAt.cons partW825k19h19_71 (ChainAt.cons partW825k19h19_72 (ChainAt.cons partW825k19h19_73 (ChainAt.cons partW825k19h19_74 (chainW825k19h19_75)))))))

private theorem chainW825k19h19_52 : ChainAt false policyW825k19h19 19 19 43118 27800 41700 :=
  ChainAt.split (mid:=34750) (ChainAt.cons partW825k19h19_53 (ChainAt.cons partW825k19h19_54 (ChainAt.cons partW825k19h19_55 (ChainAt.cons partW825k19h19_56 (chainW825k19h19_57))))) (ChainAt.cons partW825k19h19_64 (ChainAt.cons partW825k19h19_65 (ChainAt.cons partW825k19h19_66 (ChainAt.cons partW825k19h19_67 (chainW825k19h19_68)))))

private theorem partW825k19h19_76 : entry false policyW825k19h19 19 19 44793 43830 5 1999 41700 55601 = true := by
  decide +kernel

private theorem partW825k19h19_77 : entry false policyW825k19h19 19 19 43830 43333 5 1999 41700 55601 = true := by
  decide +kernel

private theorem partW825k19h19_79 : entry false policyW825k19h19 19 19 43333 42688 5 1999 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_80 : entry false policyW825k19h19 19 19 42688 42337 5 1999 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_81 : entry false policyW825k19h19 19 19 42337 42130 5 1999 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_82 : entry false policyW825k19h19 19 19 42130 41987 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_83 : entry false policyW825k19h19 19 19 41987 41754 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_84 : entry false policyW825k19h19 19 19 41754 41359 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_85 : entry false policyW825k19h19 19 19 41359 40639 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_86 : entry false policyW825k19h19 19 19 40639 39368 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_87 : entry false policyW825k19h19 19 19 39368 36918 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_88 : entry false policyW825k19h19 19 19 36918 32490 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_89 : entry false policyW825k19h19 19 19 32490 24026 5 1000 41700 48650 = true := by
  decide +kernel

private theorem partW825k19h19_90 : entry false policyW825k19h19 19 19 24026 5615 4 1000 41700 48650 = true := by
  decide +kernel

private theorem chainW825k19h19_91 : ChainAt false policyW825k19h19 19 19 5615 41700 48650 :=
  ChainAt.close (by decide +kernel : min 48650 (Maple.exteriorCost 5615) < 41700)

private theorem chainW825k19h19_83 : ChainAt false policyW825k19h19 19 19 41987 41700 48650 :=
  ChainAt.cons partW825k19h19_83 (ChainAt.cons partW825k19h19_84 (ChainAt.cons partW825k19h19_85 (ChainAt.cons partW825k19h19_86 (ChainAt.cons partW825k19h19_87 (ChainAt.cons partW825k19h19_88 (ChainAt.cons partW825k19h19_89 (ChainAt.cons partW825k19h19_90 (chainW825k19h19_91))))))))

private theorem partW825k19h19_92 : entry false policyW825k19h19 19 19 43333 42622 5 1999 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_93 : entry false policyW825k19h19 19 19 42622 42213 5 1999 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_94 : entry false policyW825k19h19 19 19 42213 41970 5 1999 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_95 : entry false policyW825k19h19 19 19 41970 41679 5 1000 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_96 : entry false policyW825k19h19 19 19 41679 41124 5 1000 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_97 : entry false policyW825k19h19 19 19 41124 40172 5 1000 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_98 : entry false policyW825k19h19 19 19 40172 38336 5 1000 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_99 : entry false policyW825k19h19 19 19 38336 34905 5 1000 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_100 : entry false policyW825k19h19 19 19 34905 28419 5 1000 48650 55601 = true := by
  decide +kernel

private theorem partW825k19h19_101 : entry false policyW825k19h19 19 19 28419 15309 5 1000 48650 55601 = true := by
  decide +kernel

private theorem chainW825k19h19_102 : ChainAt false policyW825k19h19 19 19 15309 48650 55601 :=
  ChainAt.close (by decide +kernel : min 55601 (Maple.exteriorCost 15309) < 48650)

private theorem chainW825k19h19_96 : ChainAt false policyW825k19h19 19 19 41679 48650 55601 :=
  ChainAt.cons partW825k19h19_96 (ChainAt.cons partW825k19h19_97 (ChainAt.cons partW825k19h19_98 (ChainAt.cons partW825k19h19_99 (ChainAt.cons partW825k19h19_100 (ChainAt.cons partW825k19h19_101 (chainW825k19h19_102))))))

private theorem chainW825k19h19_78 : ChainAt false policyW825k19h19 19 19 43333 41700 55601 :=
  ChainAt.split (mid:=48650) (ChainAt.cons partW825k19h19_79 (ChainAt.cons partW825k19h19_80 (ChainAt.cons partW825k19h19_81 (ChainAt.cons partW825k19h19_82 (chainW825k19h19_83))))) (ChainAt.cons partW825k19h19_92 (ChainAt.cons partW825k19h19_93 (ChainAt.cons partW825k19h19_94 (ChainAt.cons partW825k19h19_95 (chainW825k19h19_96)))))

private theorem chainW825k19h19_49 : ChainAt false policyW825k19h19 19 19 44793 27800 55601 :=
  ChainAt.split (mid:=41700) (ChainAt.cons partW825k19h19_50 (ChainAt.cons partW825k19h19_51 (chainW825k19h19_52))) (ChainAt.cons partW825k19h19_76 (ChainAt.cons partW825k19h19_77 (chainW825k19h19_78)))

private theorem chainW825k19h19_16 : ChainAt false policyW825k19h19 19 19 46170 0 55601 :=
  ChainAt.split (mid:=27800) (ChainAt.cons partW825k19h19_17 (ChainAt.cons partW825k19h19_18 (ChainAt.cons partW825k19h19_19 (chainW825k19h19_20)))) (ChainAt.cons partW825k19h19_47 (ChainAt.cons partW825k19h19_48 (chainW825k19h19_49)))

private theorem chainW825k19h19_13 : ChainAt false policyW825k19h19 19 19 49184 0 55601 :=
  ChainAt.cons partW825k19h19_13 (ChainAt.cons partW825k19h19_14 (ChainAt.cons partW825k19h19_15 (chainW825k19h19_16)))

private theorem partW825k19h19_103 : entry false policyW825k19h19 19 19 52509 50604 5 1999 55601 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_104 : entry false policyW825k19h19 19 19 50604 49392 5 1999 55601 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_105 : entry false policyW825k19h19 19 19 49392 48510 5 1999 55601 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_106 : entry false policyW825k19h19 19 19 48510 47804 5 1999 55601 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_107 : entry false policyW825k19h19 19 19 47804 47349 5 1999 55601 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_109 : entry false policyW825k19h19 19 19 47349 45873 5 1999 55601 77633 = true := by
  decide +kernel

private theorem partW825k19h19_110 : entry false policyW825k19h19 19 19 45873 44919 5 1999 55601 77633 = true := by
  decide +kernel

private theorem partW825k19h19_111 : entry false policyW825k19h19 19 19 44919 44368 5 1999 55601 77633 = true := by
  decide +kernel

private theorem partW825k19h19_112 : entry false policyW825k19h19 19 19 44368 43917 5 1999 55601 77633 = true := by
  decide +kernel

private theorem partW825k19h19_114 : entry false policyW825k19h19 19 19 43917 43048 5 1999 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_115 : entry false policyW825k19h19 19 19 43048 42504 5 1999 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_116 : entry false policyW825k19h19 19 19 42504 42163 5 1999 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_117 : entry false policyW825k19h19 19 19 42163 41939 5 1999 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_118 : entry false policyW825k19h19 19 19 41939 41644 5 1000 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_119 : entry false policyW825k19h19 19 19 41644 41097 5 1000 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_120 : entry false policyW825k19h19 19 19 41097 40121 5 1000 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_121 : entry false policyW825k19h19 19 19 40121 38172 5 1000 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_122 : entry false policyW825k19h19 19 19 38172 34456 5 1000 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_123 : entry false policyW825k19h19 19 19 34456 27185 5 1000 55601 66617 = true := by
  decide +kernel

private theorem partW825k19h19_124 : entry false policyW825k19h19 19 19 27185 11069 5 1000 55601 66617 = true := by
  decide +kernel

private theorem chainW825k19h19_125 : ChainAt false policyW825k19h19 19 19 11069 55601 66617 :=
  ChainAt.close (by decide +kernel : min 66617 (Maple.exteriorCost 11069) < 55601)

private theorem chainW825k19h19_118 : ChainAt false policyW825k19h19 19 19 41939 55601 66617 :=
  ChainAt.cons partW825k19h19_118 (ChainAt.cons partW825k19h19_119 (ChainAt.cons partW825k19h19_120 (ChainAt.cons partW825k19h19_121 (ChainAt.cons partW825k19h19_122 (ChainAt.cons partW825k19h19_123 (ChainAt.cons partW825k19h19_124 (chainW825k19h19_125)))))))

private theorem partW825k19h19_126 : entry false policyW825k19h19 19 19 43917 42473 5 1999 66617 77633 = true := by
  decide +kernel

private theorem partW825k19h19_127 : entry false policyW825k19h19 19 19 42473 41442 5 1999 66617 77633 = true := by
  decide +kernel

private theorem partW825k19h19_128 : entry false policyW825k19h19 19 19 41442 40052 5 1000 66617 77633 = true := by
  decide +kernel

private theorem partW825k19h19_129 : entry false policyW825k19h19 19 19 40052 37255 5 1000 66617 77633 = true := by
  decide +kernel

private theorem partW825k19h19_130 : entry false policyW825k19h19 19 19 37255 31593 5 1000 66617 77633 = true := by
  decide +kernel

private theorem chainW825k19h19_131 : ChainAt false policyW825k19h19 19 19 31593 66617 77633 :=
  ChainAt.close (by decide +kernel : min 77633 (Maple.exteriorCost 31593) < 66617)

private theorem chainW825k19h19_130 : ChainAt false policyW825k19h19 19 19 37255 66617 77633 :=
  ChainAt.cons partW825k19h19_130 (chainW825k19h19_131)

private theorem chainW825k19h19_113 : ChainAt false policyW825k19h19 19 19 43917 55601 77633 :=
  ChainAt.split (mid:=66617) (ChainAt.cons partW825k19h19_114 (ChainAt.cons partW825k19h19_115 (ChainAt.cons partW825k19h19_116 (ChainAt.cons partW825k19h19_117 (chainW825k19h19_118))))) (ChainAt.cons partW825k19h19_126 (ChainAt.cons partW825k19h19_127 (ChainAt.cons partW825k19h19_128 (ChainAt.cons partW825k19h19_129 (chainW825k19h19_130)))))

private theorem partW825k19h19_132 : entry false policyW825k19h19 19 19 47349 44845 5 1999 77633 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_133 : entry false policyW825k19h19 19 19 44845 42381 5 1999 77633 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_134 : entry false policyW825k19h19 19 19 42381 39949 5 1999 77633 1000000 = true := by
  decide +kernel

private theorem partW825k19h19_135 : entry false policyW825k19h19 19 19 39949 35289 5 1000 77633 1000000 = true := by
  decide +kernel

private theorem chainW825k19h19_136 : ChainAt false policyW825k19h19 19 19 35289 77633 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35289) < 77633)

private theorem chainW825k19h19_108 : ChainAt false policyW825k19h19 19 19 47349 55601 1000000 :=
  ChainAt.split (mid:=77633) (ChainAt.cons partW825k19h19_109 (ChainAt.cons partW825k19h19_110 (ChainAt.cons partW825k19h19_111 (ChainAt.cons partW825k19h19_112 (chainW825k19h19_113))))) (ChainAt.cons partW825k19h19_132 (ChainAt.cons partW825k19h19_133 (ChainAt.cons partW825k19h19_134 (ChainAt.cons partW825k19h19_135 (chainW825k19h19_136)))))

private theorem chainW825k19h19_104 : ChainAt false policyW825k19h19 19 19 50604 55601 1000000 :=
  ChainAt.cons partW825k19h19_104 (ChainAt.cons partW825k19h19_105 (ChainAt.cons partW825k19h19_106 (ChainAt.cons partW825k19h19_107 (chainW825k19h19_108))))

private theorem chainW825k19h19_11 : ChainAt false policyW825k19h19 19 19 52509 0 1000000 :=
  ChainAt.split (mid:=55601) (ChainAt.cons partW825k19h19_12 (chainW825k19h19_13)) (ChainAt.cons partW825k19h19_103 (chainW825k19h19_104))

private theorem coverW825k19h19 : Covers false policyW825k19h19 19 19 :=
  ChainAt.cons partW825k19h19_0 (ChainAt.cons partW825k19h19_1 (ChainAt.cons partW825k19h19_2 (ChainAt.cons partW825k19h19_3 (ChainAt.cons partW825k19h19_4 (ChainAt.cons partW825k19h19_5 (ChainAt.cons partW825k19h19_6 (ChainAt.cons partW825k19h19_7 (ChainAt.cons partW825k19h19_8 (ChainAt.cons partW825k19h19_9 (ChainAt.cons partW825k19h19_10 (chainW825k19h19_11)))))))))))

theorem rangeW825k19h19 : Section false 825 849 19 19 :=
  section_of (p:=8109) (u:=96873) (P:=42127) coverW825k19h19 tollW825k19h19 gainW825k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
