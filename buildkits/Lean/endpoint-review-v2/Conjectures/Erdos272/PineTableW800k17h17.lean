module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 806, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k17h17 : Mid.Policy := ⟨800, 806, 3, 2, 7716, 96286, false⟩

private theorem gainW800k17h17 : WorstPoint.Gram.checkGain false 17 38363 800 7 = true := by
  decide +kernel

private theorem tollW800k17h17 : WorstPoint.hitToll policyW800k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k17h17_0 : entry false policyW800k17h17 17 17 254000 122140 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_1 : entry false policyW800k17h17 17 17 122140 90728 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_2 : entry false policyW800k17h17 17 17 90728 69221 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_3 : entry false policyW800k17h17 17 17 69221 56552 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_4 : entry false policyW800k17h17 17 17 56552 48693 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_5 : entry false policyW800k17h17 17 17 48693 43751 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_6 : entry false policyW800k17h17 17 17 43751 40701 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_7 : entry false policyW800k17h17 17 17 40701 38693 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_8 : entry false policyW800k17h17 17 17 38693 37450 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_9 : entry false policyW800k17h17 17 17 37450 36628 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_10 : entry false policyW800k17h17 17 17 36628 36126 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_12 : entry false policyW800k17h17 17 17 36126 33809 4 1999 0 37535 = true := by
  decide +kernel

private theorem partW800k17h17_13 : entry false policyW800k17h17 17 17 33809 32620 4 1999 0 37535 = true := by
  decide +kernel

private theorem partW800k17h17_14 : entry false policyW800k17h17 17 17 32620 31891 4 1999 0 37535 = true := by
  decide +kernel

private theorem partW800k17h17_16 : entry false policyW800k17h17 17 17 31891 30525 5 1999 0 18767 = true := by
  decide +kernel

private theorem partW800k17h17_17 : entry false policyW800k17h17 17 17 30525 29575 5 1999 0 18767 = true := by
  decide +kernel

private theorem partW800k17h17_18 : entry false policyW800k17h17 17 17 29575 28904 5 1999 0 18767 = true := by
  decide +kernel

private theorem partW800k17h17_19 : entry false policyW800k17h17 17 17 28904 28440 5 1999 0 18767 = true := by
  decide +kernel

private theorem partW800k17h17_20 : entry false policyW800k17h17 17 17 28440 27884 5 1999 0 18767 = true := by
  decide +kernel

private theorem partW800k17h17_22 : entry false policyW800k17h17 17 17 27884 26927 5 1999 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_23 : entry false policyW800k17h17 17 17 26927 26238 5 1999 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_24 : entry false policyW800k17h17 17 17 26238 25766 5 1999 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_25 : entry false policyW800k17h17 17 17 25766 25452 5 1999 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_26 : entry false policyW800k17h17 17 17 25452 24782 4 1000 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_27 : entry false policyW800k17h17 17 17 24782 23232 4 1000 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_28 : entry false policyW800k17h17 17 17 23232 18601 4 1000 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_29 : entry false policyW800k17h17 17 17 18601 6066 4 1000 0 9383 = true := by
  decide +kernel

private theorem partW800k17h17_30 : entry false policyW800k17h17 17 17 6066 0 2 1000 0 9383 = true := by
  decide +kernel

private theorem chainW800k17h17_27 : ChainAt false policyW800k17h17 17 17 24782 0 9383 :=
  ChainAt.cons partW800k17h17_27 (ChainAt.cons partW800k17h17_28 (ChainAt.cons partW800k17h17_29 (ChainAt.endAt partW800k17h17_30)))

private theorem partW800k17h17_31 : entry false policyW800k17h17 17 17 27884 27147 5 1999 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_32 : entry false policyW800k17h17 17 17 27147 26605 5 1999 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_33 : entry false policyW800k17h17 17 17 26605 26260 5 1999 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_34 : entry false policyW800k17h17 17 17 26260 25995 5 1999 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_35 : entry false policyW800k17h17 17 17 25995 25807 5 1999 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_36 : entry false policyW800k17h17 17 17 25807 25689 5 1999 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_37 : entry false policyW800k17h17 17 17 25689 25583 4 1000 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_38 : entry false policyW800k17h17 17 17 25583 25341 4 1000 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_39 : entry false policyW800k17h17 17 17 25341 24804 4 1000 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_40 : entry false policyW800k17h17 17 17 24804 23551 4 1000 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_41 : entry false policyW800k17h17 17 17 23551 19602 4 1000 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_42 : entry false policyW800k17h17 17 17 19602 9327 4 1000 9383 18767 = true := by
  decide +kernel

private theorem partW800k17h17_43 : entry false policyW800k17h17 17 17 9327 0 2 1000 9383 18767 = true := by
  decide +kernel

private theorem chainW800k17h17_36 : ChainAt false policyW800k17h17 17 17 25807 9383 18767 :=
  ChainAt.cons partW800k17h17_36 (ChainAt.cons partW800k17h17_37 (ChainAt.cons partW800k17h17_38 (ChainAt.cons partW800k17h17_39 (ChainAt.cons partW800k17h17_40 (ChainAt.cons partW800k17h17_41 (ChainAt.cons partW800k17h17_42 (ChainAt.endAt partW800k17h17_43)))))))

private theorem chainW800k17h17_21 : ChainAt false policyW800k17h17 17 17 27884 0 18767 :=
  ChainAt.split (mid:=9383) (ChainAt.cons partW800k17h17_22 (ChainAt.cons partW800k17h17_23 (ChainAt.cons partW800k17h17_24 (ChainAt.cons partW800k17h17_25 (ChainAt.cons partW800k17h17_26 (chainW800k17h17_27)))))) (ChainAt.cons partW800k17h17_31 (ChainAt.cons partW800k17h17_32 (ChainAt.cons partW800k17h17_33 (ChainAt.cons partW800k17h17_34 (ChainAt.cons partW800k17h17_35 (chainW800k17h17_36))))))

private theorem partW800k17h17_44 : entry false policyW800k17h17 17 17 31891 30884 5 1999 18767 37535 = true := by
  decide +kernel

private theorem partW800k17h17_45 : entry false policyW800k17h17 17 17 30884 30156 5 1999 18767 37535 = true := by
  decide +kernel

private theorem partW800k17h17_46 : entry false policyW800k17h17 17 17 30156 29624 5 1999 18767 37535 = true := by
  decide +kernel

private theorem partW800k17h17_48 : entry false policyW800k17h17 17 17 29624 28624 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_49 : entry false policyW800k17h17 17 17 28624 27720 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_50 : entry false policyW800k17h17 17 17 27720 27095 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_51 : entry false policyW800k17h17 17 17 27095 26606 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_52 : entry false policyW800k17h17 17 17 26606 26275 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_53 : entry false policyW800k17h17 17 17 26275 26030 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_54 : entry false policyW800k17h17 17 17 26030 25872 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_55 : entry false policyW800k17h17 17 17 25872 25753 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_56 : entry false policyW800k17h17 17 17 25753 25659 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_57 : entry false policyW800k17h17 17 17 25659 25592 5 1999 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_58 : entry false policyW800k17h17 17 17 25592 25530 4 1000 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_59 : entry false policyW800k17h17 17 17 25530 25394 4 1000 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_60 : entry false policyW800k17h17 17 17 25394 25083 4 1000 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_61 : entry false policyW800k17h17 17 17 25083 24361 4 1000 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_62 : entry false policyW800k17h17 17 17 24361 22697 4 1000 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_63 : entry false policyW800k17h17 17 17 22697 17691 4 1000 18767 28151 = true := by
  decide +kernel

private theorem partW800k17h17_64 : entry false policyW800k17h17 17 17 17691 3455 4 1000 18767 28151 = true := by
  decide +kernel

private theorem chainW800k17h17_65 : ChainAt false policyW800k17h17 17 17 3455 18767 28151 :=
  ChainAt.close (by decide +kernel : min 28151 (Maple.exteriorCost 3455) < 18767)

private theorem chainW800k17h17_55 : ChainAt false policyW800k17h17 17 17 25872 18767 28151 :=
  ChainAt.cons partW800k17h17_55 (ChainAt.cons partW800k17h17_56 (ChainAt.cons partW800k17h17_57 (ChainAt.cons partW800k17h17_58 (ChainAt.cons partW800k17h17_59 (ChainAt.cons partW800k17h17_60 (ChainAt.cons partW800k17h17_61 (ChainAt.cons partW800k17h17_62 (ChainAt.cons partW800k17h17_63 (ChainAt.cons partW800k17h17_64 (chainW800k17h17_65))))))))))

private theorem partW800k17h17_66 : entry false policyW800k17h17 17 17 29624 28468 5 1999 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_67 : entry false policyW800k17h17 17 17 28468 27401 5 1999 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_68 : entry false policyW800k17h17 17 17 27401 26555 5 1999 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_69 : entry false policyW800k17h17 17 17 26555 25910 5 1999 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_70 : entry false policyW800k17h17 17 17 25910 25439 5 1999 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_71 : entry false policyW800k17h17 17 17 25439 25073 5 1999 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_72 : entry false policyW800k17h17 17 17 25073 24311 4 1000 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_73 : entry false policyW800k17h17 17 17 24311 22531 4 1000 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_74 : entry false policyW800k17h17 17 17 22531 17170 4 1000 28151 37535 = true := by
  decide +kernel

private theorem partW800k17h17_75 : entry false policyW800k17h17 17 17 17170 1654 4 1000 28151 37535 = true := by
  decide +kernel

private theorem chainW800k17h17_76 : ChainAt false policyW800k17h17 17 17 1654 28151 37535 :=
  ChainAt.close (by decide +kernel : min 37535 (Maple.exteriorCost 1654) < 28151)

private theorem chainW800k17h17_73 : ChainAt false policyW800k17h17 17 17 24311 28151 37535 :=
  ChainAt.cons partW800k17h17_73 (ChainAt.cons partW800k17h17_74 (ChainAt.cons partW800k17h17_75 (chainW800k17h17_76)))

private theorem chainW800k17h17_47 : ChainAt false policyW800k17h17 17 17 29624 18767 37535 :=
  ChainAt.split (mid:=28151) (ChainAt.cons partW800k17h17_48 (ChainAt.cons partW800k17h17_49 (ChainAt.cons partW800k17h17_50 (ChainAt.cons partW800k17h17_51 (ChainAt.cons partW800k17h17_52 (ChainAt.cons partW800k17h17_53 (ChainAt.cons partW800k17h17_54 (chainW800k17h17_55)))))))) (ChainAt.cons partW800k17h17_66 (ChainAt.cons partW800k17h17_67 (ChainAt.cons partW800k17h17_68 (ChainAt.cons partW800k17h17_69 (ChainAt.cons partW800k17h17_70 (ChainAt.cons partW800k17h17_71 (ChainAt.cons partW800k17h17_72 (chainW800k17h17_73))))))))

private theorem chainW800k17h17_15 : ChainAt false policyW800k17h17 17 17 31891 0 37535 :=
  ChainAt.split (mid:=18767) (ChainAt.cons partW800k17h17_16 (ChainAt.cons partW800k17h17_17 (ChainAt.cons partW800k17h17_18 (ChainAt.cons partW800k17h17_19 (ChainAt.cons partW800k17h17_20 (chainW800k17h17_21)))))) (ChainAt.cons partW800k17h17_44 (ChainAt.cons partW800k17h17_45 (ChainAt.cons partW800k17h17_46 (chainW800k17h17_47))))

private theorem chainW800k17h17_13 : ChainAt false policyW800k17h17 17 17 33809 0 37535 :=
  ChainAt.cons partW800k17h17_13 (ChainAt.cons partW800k17h17_14 (chainW800k17h17_15))

private theorem partW800k17h17_77 : entry false policyW800k17h17 17 17 36126 34629 4 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_78 : entry false policyW800k17h17 17 17 34629 33549 4 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_79 : entry false policyW800k17h17 17 17 33549 32670 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_80 : entry false policyW800k17h17 17 17 32670 31791 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_81 : entry false policyW800k17h17 17 17 31791 30918 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_82 : entry false policyW800k17h17 17 17 30918 30090 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_83 : entry false policyW800k17h17 17 17 30090 29275 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_84 : entry false policyW800k17h17 17 17 29275 28434 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_85 : entry false policyW800k17h17 17 17 28434 27413 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_86 : entry false policyW800k17h17 17 17 27413 26435 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_87 : entry false policyW800k17h17 17 17 26435 25461 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_88 : entry false policyW800k17h17 17 17 25461 24540 5 1999 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_89 : entry false policyW800k17h17 17 17 24540 22880 4 1000 37535 1000000 = true := by
  decide +kernel

private theorem partW800k17h17_90 : entry false policyW800k17h17 17 17 22880 17645 4 1000 37535 1000000 = true := by
  decide +kernel

private theorem chainW800k17h17_91 : ChainAt false policyW800k17h17 17 17 17645 37535 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 17645) < 37535)

private theorem chainW800k17h17_78 : ChainAt false policyW800k17h17 17 17 34629 37535 1000000 :=
  ChainAt.cons partW800k17h17_78 (ChainAt.cons partW800k17h17_79 (ChainAt.cons partW800k17h17_80 (ChainAt.cons partW800k17h17_81 (ChainAt.cons partW800k17h17_82 (ChainAt.cons partW800k17h17_83 (ChainAt.cons partW800k17h17_84 (ChainAt.cons partW800k17h17_85 (ChainAt.cons partW800k17h17_86 (ChainAt.cons partW800k17h17_87 (ChainAt.cons partW800k17h17_88 (ChainAt.cons partW800k17h17_89 (ChainAt.cons partW800k17h17_90 (chainW800k17h17_91)))))))))))))

private theorem chainW800k17h17_11 : ChainAt false policyW800k17h17 17 17 36126 0 1000000 :=
  ChainAt.split (mid:=37535) (ChainAt.cons partW800k17h17_12 (chainW800k17h17_13)) (ChainAt.cons partW800k17h17_77 (chainW800k17h17_78))

private theorem coverW800k17h17 : Covers false policyW800k17h17 17 17 :=
  ChainAt.cons partW800k17h17_0 (ChainAt.cons partW800k17h17_1 (ChainAt.cons partW800k17h17_2 (ChainAt.cons partW800k17h17_3 (ChainAt.cons partW800k17h17_4 (ChainAt.cons partW800k17h17_5 (ChainAt.cons partW800k17h17_6 (ChainAt.cons partW800k17h17_7 (ChainAt.cons partW800k17h17_8 (ChainAt.cons partW800k17h17_9 (ChainAt.cons partW800k17h17_10 (chainW800k17h17_11)))))))))))

theorem rangeW800k17h17 : Section false 800 806 17 17 :=
  section_of (p:=7716) (u:=96286) (P:=38363) coverW800k17h17 tollW800k17h17 gainW800k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
