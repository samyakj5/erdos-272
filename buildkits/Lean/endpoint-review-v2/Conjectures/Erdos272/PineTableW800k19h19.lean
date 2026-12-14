module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 806, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k19h19 : Mid.Policy := ⟨800, 806, 3, 2, 8289, 97595, false⟩

private theorem gainW800k19h19 : WorstPoint.Gram.checkGain false 19 42584 800 7 = true := by
  decide +kernel

private theorem tollW800k19h19 : WorstPoint.hitToll policyW800k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k19h19_0 : entry false policyW800k19h19 19 19 254000 128166 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_1 : entry false policyW800k19h19 19 19 128166 106589 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_2 : entry false policyW800k19h19 19 19 106589 86941 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_3 : entry false policyW800k19h19 19 19 86941 75242 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_4 : entry false policyW800k19h19 19 19 75242 68275 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_5 : entry false policyW800k19h19 19 19 68275 63943 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_6 : entry false policyW800k19h19 19 19 63943 61065 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_7 : entry false policyW800k19h19 19 19 61065 59249 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_8 : entry false policyW800k19h19 19 19 59249 58036 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_9 : entry false policyW800k19h19 19 19 58036 57268 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_10 : entry false policyW800k19h19 19 19 57268 56816 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_12 : entry false policyW800k19h19 19 19 56816 53414 5 1999 0 60473 = true := by
  decide +kernel

private theorem partW800k19h19_13 : entry false policyW800k19h19 19 19 53414 51740 5 1999 0 60473 = true := by
  decide +kernel

private theorem partW800k19h19_14 : entry false policyW800k19h19 19 19 51740 50888 5 1999 0 60473 = true := by
  decide +kernel

private theorem partW800k19h19_15 : entry false policyW800k19h19 19 19 50888 50408 5 1999 0 60473 = true := by
  decide +kernel

private theorem partW800k19h19_17 : entry false policyW800k19h19 19 19 50408 48645 5 1999 0 30236 = true := by
  decide +kernel

private theorem partW800k19h19_18 : entry false policyW800k19h19 19 19 48645 47710 5 1999 0 30236 = true := by
  decide +kernel

private theorem partW800k19h19_19 : entry false policyW800k19h19 19 19 47710 47219 5 1999 0 30236 = true := by
  decide +kernel

private theorem partW800k19h19_21 : entry false policyW800k19h19 19 19 47219 46144 5 1999 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_22 : entry false policyW800k19h19 19 19 46144 44744 5 1000 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_23 : entry false policyW800k19h19 19 19 44744 42408 5 1000 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_24 : entry false policyW800k19h19 19 19 42408 38447 5 1000 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_25 : entry false policyW800k19h19 19 19 38447 31627 5 1000 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_26 : entry false policyW800k19h19 19 19 31627 19105 4 1000 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_27 : entry false policyW800k19h19 19 19 19105 0 3 1000 0 15118 = true := by
  decide +kernel

private theorem partW800k19h19_28 : entry false policyW800k19h19 19 19 47219 46634 5 1999 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_29 : entry false policyW800k19h19 19 19 46634 45978 5 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_30 : entry false policyW800k19h19 19 19 45978 44902 5 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_31 : entry false policyW800k19h19 19 19 44902 43104 5 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_32 : entry false policyW800k19h19 19 19 43104 40126 5 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_33 : entry false policyW800k19h19 19 19 40126 34949 5 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_34 : entry false policyW800k19h19 19 19 34949 25703 5 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_35 : entry false policyW800k19h19 19 19 25703 7784 4 1000 15118 30236 = true := by
  decide +kernel

private theorem partW800k19h19_36 : entry false policyW800k19h19 19 19 7784 0 2 1000 15118 30236 = true := by
  decide +kernel

private theorem chainW800k19h19_34 : ChainAt false policyW800k19h19 19 19 34949 15118 30236 :=
  ChainAt.cons partW800k19h19_34 (ChainAt.cons partW800k19h19_35 (ChainAt.endAt partW800k19h19_36))

private theorem chainW800k19h19_20 : ChainAt false policyW800k19h19 19 19 47219 0 30236 :=
  ChainAt.split (mid:=15118) (ChainAt.cons partW800k19h19_21 (ChainAt.cons partW800k19h19_22 (ChainAt.cons partW800k19h19_23 (ChainAt.cons partW800k19h19_24 (ChainAt.cons partW800k19h19_25 (ChainAt.cons partW800k19h19_26 (ChainAt.endAt partW800k19h19_27))))))) (ChainAt.cons partW800k19h19_28 (ChainAt.cons partW800k19h19_29 (ChainAt.cons partW800k19h19_30 (ChainAt.cons partW800k19h19_31 (ChainAt.cons partW800k19h19_32 (ChainAt.cons partW800k19h19_33 (chainW800k19h19_34)))))))

private theorem partW800k19h19_37 : entry false policyW800k19h19 19 19 50408 49541 5 1999 30236 60473 = true := by
  decide +kernel

private theorem partW800k19h19_39 : entry false policyW800k19h19 19 19 49541 48327 5 1999 30236 45354 = true := by
  decide +kernel

private theorem partW800k19h19_40 : entry false policyW800k19h19 19 19 48327 47606 5 1999 30236 45354 = true := by
  decide +kernel

private theorem partW800k19h19_42 : entry false policyW800k19h19 19 19 47606 46864 5 1999 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_43 : entry false policyW800k19h19 19 19 46864 46314 5 1999 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_44 : entry false policyW800k19h19 19 19 46314 45441 5 1000 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_45 : entry false policyW800k19h19 19 19 45441 43955 5 1000 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_46 : entry false policyW800k19h19 19 19 43955 41497 5 1000 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_47 : entry false policyW800k19h19 19 19 41497 37162 5 1000 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_48 : entry false policyW800k19h19 19 19 37162 29574 5 1000 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_49 : entry false policyW800k19h19 19 19 29574 15278 4 1000 30236 37795 = true := by
  decide +kernel

private theorem partW800k19h19_50 : entry false policyW800k19h19 19 19 15278 0 3 1000 30236 37795 = true := by
  decide +kernel

private theorem chainW800k19h19_47 : ChainAt false policyW800k19h19 19 19 41497 30236 37795 :=
  ChainAt.cons partW800k19h19_47 (ChainAt.cons partW800k19h19_48 (ChainAt.cons partW800k19h19_49 (ChainAt.endAt partW800k19h19_50)))

private theorem partW800k19h19_51 : entry false policyW800k19h19 19 19 47606 47004 5 1999 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_52 : entry false policyW800k19h19 19 19 47004 46496 5 1999 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_53 : entry false policyW800k19h19 19 19 46496 45873 5 1000 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_54 : entry false policyW800k19h19 19 19 45873 44829 5 1000 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_55 : entry false policyW800k19h19 19 19 44829 43046 5 1000 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_56 : entry false policyW800k19h19 19 19 43046 40061 5 1000 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_57 : entry false policyW800k19h19 19 19 40061 34746 5 1000 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_58 : entry false policyW800k19h19 19 19 34746 25036 5 1000 37795 45354 = true := by
  decide +kernel

private theorem partW800k19h19_59 : entry false policyW800k19h19 19 19 25036 5225 4 1000 37795 45354 = true := by
  decide +kernel

private theorem chainW800k19h19_60 : ChainAt false policyW800k19h19 19 19 5225 37795 45354 :=
  ChainAt.close (by decide +kernel : min 45354 (Maple.exteriorCost 5225) < 37795)

private theorem chainW800k19h19_56 : ChainAt false policyW800k19h19 19 19 43046 37795 45354 :=
  ChainAt.cons partW800k19h19_56 (ChainAt.cons partW800k19h19_57 (ChainAt.cons partW800k19h19_58 (ChainAt.cons partW800k19h19_59 (chainW800k19h19_60))))

private theorem chainW800k19h19_41 : ChainAt false policyW800k19h19 19 19 47606 30236 45354 :=
  ChainAt.split (mid:=37795) (ChainAt.cons partW800k19h19_42 (ChainAt.cons partW800k19h19_43 (ChainAt.cons partW800k19h19_44 (ChainAt.cons partW800k19h19_45 (ChainAt.cons partW800k19h19_46 (chainW800k19h19_47)))))) (ChainAt.cons partW800k19h19_51 (ChainAt.cons partW800k19h19_52 (ChainAt.cons partW800k19h19_53 (ChainAt.cons partW800k19h19_54 (ChainAt.cons partW800k19h19_55 (chainW800k19h19_56))))))

private theorem partW800k19h19_61 : entry false policyW800k19h19 19 19 49541 48573 5 1999 45354 60473 = true := by
  decide +kernel

private theorem partW800k19h19_62 : entry false policyW800k19h19 19 19 48573 47969 5 1999 45354 60473 = true := by
  decide +kernel

private theorem partW800k19h19_64 : entry false policyW800k19h19 19 19 47969 47239 5 1999 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_65 : entry false policyW800k19h19 19 19 47239 46832 5 1999 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_66 : entry false policyW800k19h19 19 19 46832 46455 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_67 : entry false policyW800k19h19 19 19 46455 45844 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_68 : entry false policyW800k19h19 19 19 45844 44821 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_69 : entry false policyW800k19h19 19 19 44821 43081 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_70 : entry false policyW800k19h19 19 19 43081 40129 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_71 : entry false policyW800k19h19 19 19 40129 34805 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_72 : entry false policyW800k19h19 19 19 34805 24911 5 1000 45354 52913 = true := by
  decide +kernel

private theorem partW800k19h19_73 : entry false policyW800k19h19 19 19 24911 4557 4 1000 45354 52913 = true := by
  decide +kernel

private theorem chainW800k19h19_74 : ChainAt false policyW800k19h19 19 19 4557 45354 52913 :=
  ChainAt.close (by decide +kernel : min 52913 (Maple.exteriorCost 4557) < 45354)

private theorem chainW800k19h19_69 : ChainAt false policyW800k19h19 19 19 44821 45354 52913 :=
  ChainAt.cons partW800k19h19_69 (ChainAt.cons partW800k19h19_70 (ChainAt.cons partW800k19h19_71 (ChainAt.cons partW800k19h19_72 (ChainAt.cons partW800k19h19_73 (chainW800k19h19_74)))))

private theorem partW800k19h19_75 : entry false policyW800k19h19 19 19 47969 47238 5 1999 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_76 : entry false policyW800k19h19 19 19 47238 46814 5 1999 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_77 : entry false policyW800k19h19 19 19 46814 46425 5 1000 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_78 : entry false policyW800k19h19 19 19 46425 45775 5 1000 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_79 : entry false policyW800k19h19 19 19 45775 44676 5 1000 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_80 : entry false policyW800k19h19 19 19 44676 42774 5 1000 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_81 : entry false policyW800k19h19 19 19 42774 39482 5 1000 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_82 : entry false policyW800k19h19 19 19 39482 33369 5 1000 52913 60473 = true := by
  decide +kernel

private theorem partW800k19h19_83 : entry false policyW800k19h19 19 19 33369 21534 5 1000 52913 60473 = true := by
  decide +kernel

private theorem chainW800k19h19_84 : ChainAt false policyW800k19h19 19 19 21534 52913 60473 :=
  ChainAt.close (by decide +kernel : min 60473 (Maple.exteriorCost 21534) < 52913)

private theorem chainW800k19h19_80 : ChainAt false policyW800k19h19 19 19 44676 52913 60473 :=
  ChainAt.cons partW800k19h19_80 (ChainAt.cons partW800k19h19_81 (ChainAt.cons partW800k19h19_82 (ChainAt.cons partW800k19h19_83 (chainW800k19h19_84))))

private theorem chainW800k19h19_63 : ChainAt false policyW800k19h19 19 19 47969 45354 60473 :=
  ChainAt.split (mid:=52913) (ChainAt.cons partW800k19h19_64 (ChainAt.cons partW800k19h19_65 (ChainAt.cons partW800k19h19_66 (ChainAt.cons partW800k19h19_67 (ChainAt.cons partW800k19h19_68 (chainW800k19h19_69)))))) (ChainAt.cons partW800k19h19_75 (ChainAt.cons partW800k19h19_76 (ChainAt.cons partW800k19h19_77 (ChainAt.cons partW800k19h19_78 (ChainAt.cons partW800k19h19_79 (chainW800k19h19_80))))))

private theorem chainW800k19h19_38 : ChainAt false policyW800k19h19 19 19 49541 30236 60473 :=
  ChainAt.split (mid:=45354) (ChainAt.cons partW800k19h19_39 (ChainAt.cons partW800k19h19_40 (chainW800k19h19_41))) (ChainAt.cons partW800k19h19_61 (ChainAt.cons partW800k19h19_62 (chainW800k19h19_63)))

private theorem chainW800k19h19_16 : ChainAt false policyW800k19h19 19 19 50408 0 60473 :=
  ChainAt.split (mid:=30236) (ChainAt.cons partW800k19h19_17 (ChainAt.cons partW800k19h19_18 (ChainAt.cons partW800k19h19_19 (chainW800k19h19_20)))) (ChainAt.cons partW800k19h19_37 (chainW800k19h19_38))

private theorem chainW800k19h19_13 : ChainAt false policyW800k19h19 19 19 53414 0 60473 :=
  ChainAt.cons partW800k19h19_13 (ChainAt.cons partW800k19h19_14 (ChainAt.cons partW800k19h19_15 (chainW800k19h19_16)))

private theorem partW800k19h19_85 : entry false policyW800k19h19 19 19 56816 55084 5 1999 60473 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_86 : entry false policyW800k19h19 19 19 55084 53900 5 1999 60473 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_87 : entry false policyW800k19h19 19 19 53900 53115 5 1999 60473 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_88 : entry false policyW800k19h19 19 19 53115 52630 5 1999 60473 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_90 : entry false policyW800k19h19 19 19 52630 50871 5 1999 60473 85973 = true := by
  decide +kernel

private theorem partW800k19h19_91 : entry false policyW800k19h19 19 19 50871 49810 5 1999 60473 85973 = true := by
  decide +kernel

private theorem partW800k19h19_92 : entry false policyW800k19h19 19 19 49810 49195 5 1999 60473 85973 = true := by
  decide +kernel

private theorem partW800k19h19_94 : entry false policyW800k19h19 19 19 49195 48141 5 1999 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_95 : entry false policyW800k19h19 19 19 48141 47510 5 1999 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_96 : entry false policyW800k19h19 19 19 47510 47089 5 1999 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_97 : entry false policyW800k19h19 19 19 47089 46720 5 1999 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_98 : entry false policyW800k19h19 19 19 46720 46401 5 1000 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_99 : entry false policyW800k19h19 19 19 46401 45854 5 1000 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_100 : entry false policyW800k19h19 19 19 45854 44927 5 1000 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_101 : entry false policyW800k19h19 19 19 44927 43277 5 1000 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_102 : entry false policyW800k19h19 19 19 43277 40343 5 1000 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_103 : entry false policyW800k19h19 19 19 40343 34809 5 1000 60473 73223 = true := by
  decide +kernel

private theorem partW800k19h19_104 : entry false policyW800k19h19 19 19 34809 23864 5 1000 60473 73223 = true := by
  decide +kernel

private theorem chainW800k19h19_105 : ChainAt false policyW800k19h19 19 19 23864 60473 73223 :=
  ChainAt.close (by decide +kernel : min 73223 (Maple.exteriorCost 23864) < 60473)

private theorem chainW800k19h19_100 : ChainAt false policyW800k19h19 19 19 45854 60473 73223 :=
  ChainAt.cons partW800k19h19_100 (ChainAt.cons partW800k19h19_101 (ChainAt.cons partW800k19h19_102 (ChainAt.cons partW800k19h19_103 (ChainAt.cons partW800k19h19_104 (chainW800k19h19_105)))))

private theorem partW800k19h19_106 : entry false policyW800k19h19 19 19 49195 47696 5 1999 73223 85973 = true := by
  decide +kernel

private theorem partW800k19h19_107 : entry false policyW800k19h19 19 19 47696 46631 5 1999 73223 85973 = true := by
  decide +kernel

private theorem partW800k19h19_108 : entry false policyW800k19h19 19 19 46631 45721 5 1000 73223 85973 = true := by
  decide +kernel

private theorem partW800k19h19_109 : entry false policyW800k19h19 19 19 45721 44052 5 1000 73223 85973 = true := by
  decide +kernel

private theorem partW800k19h19_110 : entry false policyW800k19h19 19 19 44052 40925 5 1000 73223 85973 = true := by
  decide +kernel

private theorem partW800k19h19_111 : entry false policyW800k19h19 19 19 40925 34622 5 1000 73223 85973 = true := by
  decide +kernel

private theorem chainW800k19h19_112 : ChainAt false policyW800k19h19 19 19 34622 73223 85973 :=
  ChainAt.close (by decide +kernel : min 85973 (Maple.exteriorCost 34622) < 73223)

private theorem chainW800k19h19_93 : ChainAt false policyW800k19h19 19 19 49195 60473 85973 :=
  ChainAt.split (mid:=73223) (ChainAt.cons partW800k19h19_94 (ChainAt.cons partW800k19h19_95 (ChainAt.cons partW800k19h19_96 (ChainAt.cons partW800k19h19_97 (ChainAt.cons partW800k19h19_98 (ChainAt.cons partW800k19h19_99 (chainW800k19h19_100))))))) (ChainAt.cons partW800k19h19_106 (ChainAt.cons partW800k19h19_107 (ChainAt.cons partW800k19h19_108 (ChainAt.cons partW800k19h19_109 (ChainAt.cons partW800k19h19_110 (ChainAt.cons partW800k19h19_111 (chainW800k19h19_112)))))))

private theorem partW800k19h19_113 : entry false policyW800k19h19 19 19 52630 50015 5 1999 85973 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_114 : entry false policyW800k19h19 19 19 50015 47666 5 1999 85973 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_115 : entry false policyW800k19h19 19 19 47666 45441 5 1999 85973 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_116 : entry false policyW800k19h19 19 19 45441 41827 5 1000 85973 1000000 = true := by
  decide +kernel

private theorem partW800k19h19_117 : entry false policyW800k19h19 19 19 41827 33863 5 1000 85973 1000000 = true := by
  decide +kernel

private theorem chainW800k19h19_118 : ChainAt false policyW800k19h19 19 19 33863 85973 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 33863) < 85973)

private theorem chainW800k19h19_89 : ChainAt false policyW800k19h19 19 19 52630 60473 1000000 :=
  ChainAt.split (mid:=85973) (ChainAt.cons partW800k19h19_90 (ChainAt.cons partW800k19h19_91 (ChainAt.cons partW800k19h19_92 (chainW800k19h19_93)))) (ChainAt.cons partW800k19h19_113 (ChainAt.cons partW800k19h19_114 (ChainAt.cons partW800k19h19_115 (ChainAt.cons partW800k19h19_116 (ChainAt.cons partW800k19h19_117 (chainW800k19h19_118))))))

private theorem chainW800k19h19_86 : ChainAt false policyW800k19h19 19 19 55084 60473 1000000 :=
  ChainAt.cons partW800k19h19_86 (ChainAt.cons partW800k19h19_87 (ChainAt.cons partW800k19h19_88 (chainW800k19h19_89)))

private theorem chainW800k19h19_11 : ChainAt false policyW800k19h19 19 19 56816 0 1000000 :=
  ChainAt.split (mid:=60473) (ChainAt.cons partW800k19h19_12 (chainW800k19h19_13)) (ChainAt.cons partW800k19h19_85 (chainW800k19h19_86))

private theorem coverW800k19h19 : Covers false policyW800k19h19 19 19 :=
  ChainAt.cons partW800k19h19_0 (ChainAt.cons partW800k19h19_1 (ChainAt.cons partW800k19h19_2 (ChainAt.cons partW800k19h19_3 (ChainAt.cons partW800k19h19_4 (ChainAt.cons partW800k19h19_5 (ChainAt.cons partW800k19h19_6 (ChainAt.cons partW800k19h19_7 (ChainAt.cons partW800k19h19_8 (ChainAt.cons partW800k19h19_9 (ChainAt.cons partW800k19h19_10 (chainW800k19h19_11)))))))))))

theorem rangeW800k19h19 : Section false 800 806 19 19 :=
  section_of (p:=8289) (u:=97595) (P:=42584) coverW800k19h19 tollW800k19h19 gainW800k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
