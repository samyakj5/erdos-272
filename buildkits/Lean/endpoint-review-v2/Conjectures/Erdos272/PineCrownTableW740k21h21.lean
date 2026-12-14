module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 754, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k21h21 : Mid.Policy := ⟨740, 754, 8, 5, 9574, 99267, false⟩

private theorem gainW740k21h21 : WorstPoint.Gram.checkGain false 21 45215 740 15 = true := by
  decide +kernel

private theorem tollW740k21h21 : WorstPoint.hitToll policyW740k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k21h21_0 : entry false policyW740k21h21 21 21 254000 147931 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_1 : entry false policyW740k21h21 21 21 147931 132534 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_2 : entry false policyW740k21h21 21 21 132534 126372 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_3 : entry false policyW740k21h21 21 21 126372 124144 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_4 : entry false policyW740k21h21 21 21 124144 118070 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_5 : entry false policyW740k21h21 21 21 118070 113661 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_6 : entry false policyW740k21h21 21 21 113661 110730 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_7 : entry false policyW740k21h21 21 21 110730 109065 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_8 : entry false policyW740k21h21 21 21 109065 108101 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_9 : entry false policyW740k21h21 21 21 108101 107485 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_10 : entry false policyW740k21h21 21 21 107485 107122 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_12 : entry false policyW740k21h21 21 21 107122 101338 5 1999 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_13 : entry false policyW740k21h21 21 21 101338 99076 5 1999 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_14 : entry false policyW740k21h21 21 21 99076 98084 5 1999 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_15 : entry false policyW740k21h21 21 21 98084 97730 5 1999 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_16 : entry false policyW740k21h21 21 21 97730 97439 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_17 : entry false policyW740k21h21 21 21 97439 97061 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_18 : entry false policyW740k21h21 21 21 97061 96578 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_19 : entry false policyW740k21h21 21 21 96578 96029 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_20 : entry false policyW740k21h21 21 21 96029 95395 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_21 : entry false policyW740k21h21 21 21 95395 94471 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_22 : entry false policyW740k21h21 21 21 94471 93210 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_23 : entry false policyW740k21h21 21 21 93210 91687 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_24 : entry false policyW740k21h21 21 21 91687 89665 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_25 : entry false policyW740k21h21 21 21 89665 87094 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_26 : entry false policyW740k21h21 21 21 87094 83931 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_27 : entry false policyW740k21h21 21 21 83931 80000 5 1000 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_28 : entry false policyW740k21h21 21 21 80000 72839 5 1211992 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_29 : entry false policyW740k21h21 21 21 72839 62927 5 1101964 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_30 : entry false policyW740k21h21 21 21 62927 49186 5 1006330 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_31 : entry false policyW740k21h21 21 21 49186 28463 5 889918 0 122008 = true := by
  decide +kernel

private theorem partW740k21h21_32 : entry false policyW740k21h21 21 21 28463 0 4 677640 0 122008 = true := by
  decide +kernel

private theorem chainW740k21h21_27 : ChainAt false policyW740k21h21 21 21 83931 0 122008 :=
  ChainAt.cons partW740k21h21_27 (ChainAt.cons partW740k21h21_28 (ChainAt.cons partW740k21h21_29 (ChainAt.cons partW740k21h21_30 (ChainAt.cons partW740k21h21_31 (ChainAt.endAt partW740k21h21_32)))))

private theorem chainW740k21h21_13 : ChainAt false policyW740k21h21 21 21 101338 0 122008 :=
  ChainAt.cons partW740k21h21_13 (ChainAt.cons partW740k21h21_14 (ChainAt.cons partW740k21h21_15 (ChainAt.cons partW740k21h21_16 (ChainAt.cons partW740k21h21_17 (ChainAt.cons partW740k21h21_18 (ChainAt.cons partW740k21h21_19 (ChainAt.cons partW740k21h21_20 (ChainAt.cons partW740k21h21_21 (ChainAt.cons partW740k21h21_22 (ChainAt.cons partW740k21h21_23 (ChainAt.cons partW740k21h21_24 (ChainAt.cons partW740k21h21_25 (ChainAt.cons partW740k21h21_26 (chainW740k21h21_27))))))))))))))

private theorem partW740k21h21_33 : entry false policyW740k21h21 21 21 107122 106032 5 1999 122008 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_34 : entry false policyW740k21h21 21 21 106032 105456 5 1999 122008 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_35 : entry false policyW740k21h21 21 21 105456 105196 5 1999 122008 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_37 : entry false policyW740k21h21 21 21 105196 102359 5 1999 122008 180473 = true := by
  decide +kernel

private theorem partW740k21h21_38 : entry false policyW740k21h21 21 21 102359 101102 5 1999 122008 180473 = true := by
  decide +kernel

private theorem partW740k21h21_39 : entry false policyW740k21h21 21 21 101102 100625 5 1999 122008 180473 = true := by
  decide +kernel

private theorem partW740k21h21_41 : entry false policyW740k21h21 21 21 100625 98786 5 1999 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_42 : entry false policyW740k21h21 21 21 98786 97935 5 1999 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_43 : entry false policyW740k21h21 21 21 97935 97605 5 1999 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_44 : entry false policyW740k21h21 21 21 97605 97168 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_45 : entry false policyW740k21h21 21 21 97168 96615 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_46 : entry false policyW740k21h21 21 21 96615 95929 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_47 : entry false policyW740k21h21 21 21 95929 95071 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_48 : entry false policyW740k21h21 21 21 95071 93949 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_49 : entry false policyW740k21h21 21 21 93949 92430 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_50 : entry false policyW740k21h21 21 21 92430 90515 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_51 : entry false policyW740k21h21 21 21 90515 87968 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_52 : entry false policyW740k21h21 21 21 87968 84718 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_53 : entry false policyW740k21h21 21 21 84718 80584 5 1000 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_54 : entry false policyW740k21h21 21 21 80584 72983 5 1225952 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_55 : entry false policyW740k21h21 21 21 72983 61734 5 1103650 122008 151240 = true := by
  decide +kernel

private theorem partW740k21h21_56 : entry false policyW740k21h21 21 21 61734 42791 5 996654 122008 151240 = true := by
  decide +kernel

private theorem chainW740k21h21_57 : ChainAt false policyW740k21h21 21 21 42791 122008 151240 :=
  ChainAt.close (by decide +kernel : min 151240 (Maple.exteriorCost 42791) < 122008)

private theorem chainW740k21h21_48 : ChainAt false policyW740k21h21 21 21 95071 122008 151240 :=
  ChainAt.cons partW740k21h21_48 (ChainAt.cons partW740k21h21_49 (ChainAt.cons partW740k21h21_50 (ChainAt.cons partW740k21h21_51 (ChainAt.cons partW740k21h21_52 (ChainAt.cons partW740k21h21_53 (ChainAt.cons partW740k21h21_54 (ChainAt.cons partW740k21h21_55 (ChainAt.cons partW740k21h21_56 (chainW740k21h21_57)))))))))

private theorem partW740k21h21_58 : entry false policyW740k21h21 21 21 100625 99586 5 1999 151240 180473 = true := by
  decide +kernel

private theorem partW740k21h21_59 : entry false policyW740k21h21 21 21 99586 99025 5 1999 151240 180473 = true := by
  decide +kernel

private theorem partW740k21h21_60 : entry false policyW740k21h21 21 21 99025 98781 5 1999 151240 180473 = true := by
  decide +kernel

private theorem partW740k21h21_62 : entry false policyW740k21h21 21 21 98781 97515 5 1999 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_63 : entry false policyW740k21h21 21 21 97515 96643 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_64 : entry false policyW740k21h21 21 21 96643 95529 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_65 : entry false policyW740k21h21 21 21 95529 94057 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_66 : entry false policyW740k21h21 21 21 94057 92098 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_67 : entry false policyW740k21h21 21 21 92098 89548 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_68 : entry false policyW740k21h21 21 21 89548 86119 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_69 : entry false policyW740k21h21 21 21 86119 81597 5 1000 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_70 : entry false policyW740k21h21 21 21 81597 73407 5 1256138 151240 165856 = true := by
  decide +kernel

private theorem partW740k21h21_71 : entry false policyW740k21h21 21 21 73407 59783 5 1108690 151240 165856 = true := by
  decide +kernel

private theorem chainW740k21h21_72 : ChainAt false policyW740k21h21 21 21 59783 151240 165856 :=
  ChainAt.close (by decide +kernel : min 165856 (Maple.exteriorCost 59783) < 151240)

private theorem chainW740k21h21_65 : ChainAt false policyW740k21h21 21 21 95529 151240 165856 :=
  ChainAt.cons partW740k21h21_65 (ChainAt.cons partW740k21h21_66 (ChainAt.cons partW740k21h21_67 (ChainAt.cons partW740k21h21_68 (ChainAt.cons partW740k21h21_69 (ChainAt.cons partW740k21h21_70 (ChainAt.cons partW740k21h21_71 (chainW740k21h21_72)))))))

private theorem partW740k21h21_73 : entry false policyW740k21h21 21 21 98781 97732 5 1999 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_74 : entry false policyW740k21h21 21 21 97732 97161 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_75 : entry false policyW740k21h21 21 21 97161 96408 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_76 : entry false policyW740k21h21 21 21 96408 95443 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_77 : entry false policyW740k21h21 21 21 95443 94112 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_78 : entry false policyW740k21h21 21 21 94112 92284 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_79 : entry false policyW740k21h21 21 21 92284 89813 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_80 : entry false policyW740k21h21 21 21 89813 86328 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_81 : entry false policyW740k21h21 21 21 86328 81484 5 1000 165856 180473 = true := by
  decide +kernel

private theorem partW740k21h21_82 : entry false policyW740k21h21 21 21 81484 72216 5 1252192 165856 180473 = true := by
  decide +kernel

private theorem chainW740k21h21_83 : ChainAt false policyW740k21h21 21 21 72216 165856 180473 :=
  ChainAt.close (by decide +kernel : min 180473 (Maple.exteriorCost 72216) < 165856)

private theorem chainW740k21h21_76 : ChainAt false policyW740k21h21 21 21 96408 165856 180473 :=
  ChainAt.cons partW740k21h21_76 (ChainAt.cons partW740k21h21_77 (ChainAt.cons partW740k21h21_78 (ChainAt.cons partW740k21h21_79 (ChainAt.cons partW740k21h21_80 (ChainAt.cons partW740k21h21_81 (ChainAt.cons partW740k21h21_82 (chainW740k21h21_83)))))))

private theorem chainW740k21h21_61 : ChainAt false policyW740k21h21 21 21 98781 151240 180473 :=
  ChainAt.split (mid:=165856) (ChainAt.cons partW740k21h21_62 (ChainAt.cons partW740k21h21_63 (ChainAt.cons partW740k21h21_64 (chainW740k21h21_65)))) (ChainAt.cons partW740k21h21_73 (ChainAt.cons partW740k21h21_74 (ChainAt.cons partW740k21h21_75 (chainW740k21h21_76))))

private theorem chainW740k21h21_40 : ChainAt false policyW740k21h21 21 21 100625 122008 180473 :=
  ChainAt.split (mid:=151240) (ChainAt.cons partW740k21h21_41 (ChainAt.cons partW740k21h21_42 (ChainAt.cons partW740k21h21_43 (ChainAt.cons partW740k21h21_44 (ChainAt.cons partW740k21h21_45 (ChainAt.cons partW740k21h21_46 (ChainAt.cons partW740k21h21_47 (chainW740k21h21_48)))))))) (ChainAt.cons partW740k21h21_58 (ChainAt.cons partW740k21h21_59 (ChainAt.cons partW740k21h21_60 (chainW740k21h21_61))))

private theorem partW740k21h21_84 : entry false policyW740k21h21 21 21 105196 103468 5 1999 180473 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_85 : entry false policyW740k21h21 21 21 103468 102435 5 1999 180473 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_86 : entry false policyW740k21h21 21 21 102435 101687 5 1999 180473 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_87 : entry false policyW740k21h21 21 21 101687 101265 5 1999 180473 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_88 : entry false policyW740k21h21 21 21 101265 101000 5 1999 180473 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_90 : entry false policyW740k21h21 21 21 101000 99625 5 1999 180473 204232 = true := by
  decide +kernel

private theorem partW740k21h21_91 : entry false policyW740k21h21 21 21 99625 98780 5 1999 180473 204232 = true := by
  decide +kernel

private theorem partW740k21h21_92 : entry false policyW740k21h21 21 21 98780 98324 5 1999 180473 204232 = true := by
  decide +kernel

private theorem partW740k21h21_94 : entry false policyW740k21h21 21 21 98324 97296 5 1999 180473 192352 = true := by
  decide +kernel

private theorem partW740k21h21_95 : entry false policyW740k21h21 21 21 97296 96361 5 1000 180473 192352 = true := by
  decide +kernel

private theorem partW740k21h21_96 : entry false policyW740k21h21 21 21 96361 95083 5 1000 180473 192352 = true := by
  decide +kernel

private theorem partW740k21h21_97 : entry false policyW740k21h21 21 21 95083 93261 5 1000 180473 192352 = true := by
  decide +kernel

private theorem partW740k21h21_98 : entry false policyW740k21h21 21 21 93261 90699 5 1000 180473 192352 = true := by
  decide +kernel

private theorem partW740k21h21_99 : entry false policyW740k21h21 21 21 90699 86864 5 1000 180473 192352 = true := by
  decide +kernel

private theorem partW740k21h21_100 : entry false policyW740k21h21 21 21 86864 81252 5 1000 180473 192352 = true := by
  decide +kernel

private theorem chainW740k21h21_101 : ChainAt false policyW740k21h21 21 21 81252 180473 192352 :=
  ChainAt.close (by decide +kernel : min 192352 (Maple.exteriorCost 81252) < 180473)

private theorem chainW740k21h21_95 : ChainAt false policyW740k21h21 21 21 97296 180473 192352 :=
  ChainAt.cons partW740k21h21_95 (ChainAt.cons partW740k21h21_96 (ChainAt.cons partW740k21h21_97 (ChainAt.cons partW740k21h21_98 (ChainAt.cons partW740k21h21_99 (ChainAt.cons partW740k21h21_100 (chainW740k21h21_101))))))

private theorem partW740k21h21_102 : entry false policyW740k21h21 21 21 98324 96966 5 1999 192352 204232 = true := by
  decide +kernel

private theorem partW740k21h21_103 : entry false policyW740k21h21 21 21 96966 95631 5 1000 192352 204232 = true := by
  decide +kernel

private theorem partW740k21h21_104 : entry false policyW740k21h21 21 21 95631 93668 5 1000 192352 204232 = true := by
  decide +kernel

private theorem partW740k21h21_105 : entry false policyW740k21h21 21 21 93668 90765 5 1000 192352 204232 = true := by
  decide +kernel

private theorem partW740k21h21_106 : entry false policyW740k21h21 21 21 90765 86050 5 1000 192352 204232 = true := by
  decide +kernel

private theorem chainW740k21h21_107 : ChainAt false policyW740k21h21 21 21 86050 192352 204232 :=
  ChainAt.close (by decide +kernel : min 204232 (Maple.exteriorCost 86050) < 192352)

private theorem chainW740k21h21_103 : ChainAt false policyW740k21h21 21 21 96966 192352 204232 :=
  ChainAt.cons partW740k21h21_103 (ChainAt.cons partW740k21h21_104 (ChainAt.cons partW740k21h21_105 (ChainAt.cons partW740k21h21_106 (chainW740k21h21_107))))

private theorem chainW740k21h21_93 : ChainAt false policyW740k21h21 21 21 98324 180473 204232 :=
  ChainAt.split (mid:=192352) (ChainAt.cons partW740k21h21_94 (chainW740k21h21_95)) (ChainAt.cons partW740k21h21_102 (chainW740k21h21_103))

private theorem partW740k21h21_108 : entry false policyW740k21h21 21 21 101000 98995 5 1999 204232 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_109 : entry false policyW740k21h21 21 21 98995 97301 5 1999 204232 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_110 : entry false policyW740k21h21 21 21 97301 95693 5 1000 204232 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_111 : entry false policyW740k21h21 21 21 95693 92987 5 1000 204232 1000000 = true := by
  decide +kernel

private theorem partW740k21h21_112 : entry false policyW740k21h21 21 21 92987 88141 5 1000 204232 1000000 = true := by
  decide +kernel

private theorem chainW740k21h21_113 : ChainAt false policyW740k21h21 21 21 88141 204232 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 88141) < 204232)

private theorem chainW740k21h21_89 : ChainAt false policyW740k21h21 21 21 101000 180473 1000000 :=
  ChainAt.split (mid:=204232) (ChainAt.cons partW740k21h21_90 (ChainAt.cons partW740k21h21_91 (ChainAt.cons partW740k21h21_92 (chainW740k21h21_93)))) (ChainAt.cons partW740k21h21_108 (ChainAt.cons partW740k21h21_109 (ChainAt.cons partW740k21h21_110 (ChainAt.cons partW740k21h21_111 (ChainAt.cons partW740k21h21_112 (chainW740k21h21_113))))))

private theorem chainW740k21h21_36 : ChainAt false policyW740k21h21 21 21 105196 122008 1000000 :=
  ChainAt.split (mid:=180473) (ChainAt.cons partW740k21h21_37 (ChainAt.cons partW740k21h21_38 (ChainAt.cons partW740k21h21_39 (chainW740k21h21_40)))) (ChainAt.cons partW740k21h21_84 (ChainAt.cons partW740k21h21_85 (ChainAt.cons partW740k21h21_86 (ChainAt.cons partW740k21h21_87 (ChainAt.cons partW740k21h21_88 (chainW740k21h21_89))))))

private theorem chainW740k21h21_34 : ChainAt false policyW740k21h21 21 21 106032 122008 1000000 :=
  ChainAt.cons partW740k21h21_34 (ChainAt.cons partW740k21h21_35 (chainW740k21h21_36))

private theorem chainW740k21h21_11 : ChainAt false policyW740k21h21 21 21 107122 0 1000000 :=
  ChainAt.split (mid:=122008) (ChainAt.cons partW740k21h21_12 (chainW740k21h21_13)) (ChainAt.cons partW740k21h21_33 (chainW740k21h21_34))

private theorem coverW740k21h21 : Covers false policyW740k21h21 21 21 :=
  ChainAt.cons partW740k21h21_0 (ChainAt.cons partW740k21h21_1 (ChainAt.cons partW740k21h21_2 (ChainAt.cons partW740k21h21_3 (ChainAt.cons partW740k21h21_4 (ChainAt.cons partW740k21h21_5 (ChainAt.cons partW740k21h21_6 (ChainAt.cons partW740k21h21_7 (ChainAt.cons partW740k21h21_8 (ChainAt.cons partW740k21h21_9 (ChainAt.cons partW740k21h21_10 (chainW740k21h21_11)))))))))))

theorem rangeW740k21h21 : Section false 740 754 21 21 :=
  section_of (p:=9574) (u:=99267) (P:=45215) coverW740k21h21 tollW740k21h21 gainW740k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
