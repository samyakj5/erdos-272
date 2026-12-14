module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 813 to 824, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW813k19h19 : Mid.Policy := ⟨813, 824, 3, 2, 8177, 97297, false⟩

private theorem gainW813k19h19 : WorstPoint.Gram.checkGain false 19 42437 813 12 = true := by
  decide +kernel

private theorem tollW813k19h19 : WorstPoint.hitToll policyW813k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW813k19h19_0 : entry false policyW813k19h19 19 19 254000 127032 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_1 : entry false policyW813k19h19 19 19 127032 104720 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_2 : entry false policyW813k19h19 19 19 104720 84696 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_3 : entry false policyW813k19h19 19 19 84696 72742 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_4 : entry false policyW813k19h19 19 19 72742 65558 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_5 : entry false policyW813k19h19 19 19 65558 60909 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_6 : entry false policyW813k19h19 19 19 60909 57923 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_7 : entry false policyW813k19h19 19 19 57923 55990 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_8 : entry false policyW813k19h19 19 19 55990 54791 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_9 : entry false policyW813k19h19 19 19 54791 53958 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_10 : entry false policyW813k19h19 19 19 53958 53456 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_12 : entry false policyW813k19h19 19 19 53456 50208 5 1999 0 56667 = true := by
  decide +kernel

private theorem partW813k19h19_13 : entry false policyW813k19h19 19 19 50208 48547 5 1999 0 56667 = true := by
  decide +kernel

private theorem partW813k19h19_14 : entry false policyW813k19h19 19 19 48547 47780 5 1999 0 56667 = true := by
  decide +kernel

private theorem partW813k19h19_16 : entry false policyW813k19h19 19 19 47780 45878 5 1999 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_17 : entry false policyW813k19h19 19 19 45878 44726 5 1999 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_18 : entry false policyW813k19h19 19 19 44726 44082 5 1999 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_19 : entry false policyW813k19h19 19 19 44082 43136 5 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_20 : entry false policyW813k19h19 19 19 43136 41574 5 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_21 : entry false policyW813k19h19 19 19 41574 38847 5 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_22 : entry false policyW813k19h19 19 19 38847 34071 5 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_23 : entry false policyW813k19h19 19 19 34071 25401 4 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_24 : entry false policyW813k19h19 19 19 25401 8366 4 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_25 : entry false policyW813k19h19 19 19 8366 0 2 1000 0 28333 = true := by
  decide +kernel

private theorem partW813k19h19_26 : entry false policyW813k19h19 19 19 47780 46679 5 1999 28333 56667 = true := by
  decide +kernel

private theorem partW813k19h19_27 : entry false policyW813k19h19 19 19 46679 46076 5 1999 28333 56667 = true := by
  decide +kernel

private theorem partW813k19h19_28 : entry false policyW813k19h19 19 19 46076 45620 5 1999 28333 56667 = true := by
  decide +kernel

private theorem partW813k19h19_30 : entry false policyW813k19h19 19 19 45620 44653 5 1999 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_31 : entry false policyW813k19h19 19 19 44653 44102 5 1999 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_32 : entry false policyW813k19h19 19 19 44102 43221 5 1000 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_33 : entry false policyW813k19h19 19 19 43221 41744 5 1000 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_34 : entry false policyW813k19h19 19 19 41744 39103 5 1000 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_35 : entry false policyW813k19h19 19 19 39103 34508 5 1000 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_36 : entry false policyW813k19h19 19 19 34508 26064 5 1000 28333 42500 = true := by
  decide +kernel

private theorem partW813k19h19_37 : entry false policyW813k19h19 19 19 26064 9453 4 1000 28333 42500 = true := by
  decide +kernel

private theorem chainW813k19h19_38 : ChainAt false policyW813k19h19 19 19 9453 28333 42500 :=
  ChainAt.close (by decide +kernel : min 42500 (Maple.exteriorCost 9453) < 28333)

private theorem chainW813k19h19_37 : ChainAt false policyW813k19h19 19 19 26064 28333 42500 :=
  ChainAt.cons partW813k19h19_37 (chainW813k19h19_38)

private theorem partW813k19h19_39 : entry false policyW813k19h19 19 19 45620 44814 5 1999 42500 56667 = true := by
  decide +kernel

private theorem partW813k19h19_41 : entry false policyW813k19h19 19 19 44814 43998 5 1999 42500 49583 = true := by
  decide +kernel

private theorem partW813k19h19_42 : entry false policyW813k19h19 19 19 43998 42856 5 1000 42500 49583 = true := by
  decide +kernel

private theorem partW813k19h19_43 : entry false policyW813k19h19 19 19 42856 40867 5 1000 42500 49583 = true := by
  decide +kernel

private theorem partW813k19h19_44 : entry false policyW813k19h19 19 19 40867 37323 5 1000 42500 49583 = true := by
  decide +kernel

private theorem partW813k19h19_45 : entry false policyW813k19h19 19 19 37323 30804 5 1000 42500 49583 = true := by
  decide +kernel

private theorem partW813k19h19_46 : entry false policyW813k19h19 19 19 30804 18321 5 1000 42500 49583 = true := by
  decide +kernel

private theorem chainW813k19h19_47 : ChainAt false policyW813k19h19 19 19 18321 42500 49583 :=
  ChainAt.close (by decide +kernel : min 49583 (Maple.exteriorCost 18321) < 42500)

private theorem chainW813k19h19_46 : ChainAt false policyW813k19h19 19 19 30804 42500 49583 :=
  ChainAt.cons partW813k19h19_46 (chainW813k19h19_47)

private theorem partW813k19h19_48 : entry false policyW813k19h19 19 19 44814 43964 5 1999 49583 56667 = true := by
  decide +kernel

private theorem partW813k19h19_49 : entry false policyW813k19h19 19 19 43964 42766 5 1000 49583 56667 = true := by
  decide +kernel

private theorem partW813k19h19_50 : entry false policyW813k19h19 19 19 42766 40647 5 1000 49583 56667 = true := by
  decide +kernel

private theorem partW813k19h19_51 : entry false policyW813k19h19 19 19 40647 36724 5 1000 49583 56667 = true := by
  decide +kernel

private theorem partW813k19h19_52 : entry false policyW813k19h19 19 19 36724 29454 5 1000 49583 56667 = true := by
  decide +kernel

private theorem partW813k19h19_53 : entry false policyW813k19h19 19 19 29454 15087 5 1000 49583 56667 = true := by
  decide +kernel

private theorem chainW813k19h19_54 : ChainAt false policyW813k19h19 19 19 15087 49583 56667 :=
  ChainAt.close (by decide +kernel : min 56667 (Maple.exteriorCost 15087) < 49583)

private theorem chainW813k19h19_53 : ChainAt false policyW813k19h19 19 19 29454 49583 56667 :=
  ChainAt.cons partW813k19h19_53 (chainW813k19h19_54)

private theorem chainW813k19h19_40 : ChainAt false policyW813k19h19 19 19 44814 42500 56667 :=
  ChainAt.split (mid:=49583) (ChainAt.cons partW813k19h19_41 (ChainAt.cons partW813k19h19_42 (ChainAt.cons partW813k19h19_43 (ChainAt.cons partW813k19h19_44 (ChainAt.cons partW813k19h19_45 (chainW813k19h19_46)))))) (ChainAt.cons partW813k19h19_48 (ChainAt.cons partW813k19h19_49 (ChainAt.cons partW813k19h19_50 (ChainAt.cons partW813k19h19_51 (ChainAt.cons partW813k19h19_52 (chainW813k19h19_53))))))

private theorem chainW813k19h19_29 : ChainAt false policyW813k19h19 19 19 45620 28333 56667 :=
  ChainAt.split (mid:=42500) (ChainAt.cons partW813k19h19_30 (ChainAt.cons partW813k19h19_31 (ChainAt.cons partW813k19h19_32 (ChainAt.cons partW813k19h19_33 (ChainAt.cons partW813k19h19_34 (ChainAt.cons partW813k19h19_35 (ChainAt.cons partW813k19h19_36 (chainW813k19h19_37)))))))) (ChainAt.cons partW813k19h19_39 (chainW813k19h19_40))

private theorem chainW813k19h19_15 : ChainAt false policyW813k19h19 19 19 47780 0 56667 :=
  ChainAt.split (mid:=28333) (ChainAt.cons partW813k19h19_16 (ChainAt.cons partW813k19h19_17 (ChainAt.cons partW813k19h19_18 (ChainAt.cons partW813k19h19_19 (ChainAt.cons partW813k19h19_20 (ChainAt.cons partW813k19h19_21 (ChainAt.cons partW813k19h19_22 (ChainAt.cons partW813k19h19_23 (ChainAt.cons partW813k19h19_24 (ChainAt.endAt partW813k19h19_25)))))))))) (ChainAt.cons partW813k19h19_26 (ChainAt.cons partW813k19h19_27 (ChainAt.cons partW813k19h19_28 (chainW813k19h19_29))))

private theorem chainW813k19h19_13 : ChainAt false policyW813k19h19 19 19 50208 0 56667 :=
  ChainAt.cons partW813k19h19_13 (ChainAt.cons partW813k19h19_14 (chainW813k19h19_15))

private theorem partW813k19h19_55 : entry false policyW813k19h19 19 19 53456 51709 5 1999 56667 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_56 : entry false policyW813k19h19 19 19 51709 50544 5 1999 56667 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_57 : entry false policyW813k19h19 19 19 50544 49638 5 1999 56667 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_58 : entry false policyW813k19h19 19 19 49638 48993 5 1999 56667 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_60 : entry false policyW813k19h19 19 19 48993 47359 5 1999 56667 79996 = true := by
  decide +kernel

private theorem partW813k19h19_61 : entry false policyW813k19h19 19 19 47359 46305 5 1999 56667 79996 = true := by
  decide +kernel

private theorem partW813k19h19_62 : entry false policyW813k19h19 19 19 46305 45684 5 1999 56667 79996 = true := by
  decide +kernel

private theorem partW813k19h19_63 : entry false policyW813k19h19 19 19 45684 45191 5 1999 56667 79996 = true := by
  decide +kernel

private theorem partW813k19h19_65 : entry false policyW813k19h19 19 19 45191 44253 5 1999 56667 68331 = true := by
  decide +kernel

private theorem partW813k19h19_66 : entry false policyW813k19h19 19 19 44253 43354 5 1000 56667 68331 = true := by
  decide +kernel

private theorem partW813k19h19_67 : entry false policyW813k19h19 19 19 43354 41775 5 1000 56667 68331 = true := by
  decide +kernel

private theorem partW813k19h19_68 : entry false policyW813k19h19 19 19 41775 38803 5 1000 56667 68331 = true := by
  decide +kernel

private theorem partW813k19h19_69 : entry false policyW813k19h19 19 19 38803 33221 5 1000 56667 68331 = true := by
  decide +kernel

private theorem partW813k19h19_70 : entry false policyW813k19h19 19 19 33221 22153 5 1000 56667 68331 = true := by
  decide +kernel

private theorem chainW813k19h19_71 : ChainAt false policyW813k19h19 19 19 22153 56667 68331 :=
  ChainAt.close (by decide +kernel : min 68331 (Maple.exteriorCost 22153) < 56667)

private theorem chainW813k19h19_70 : ChainAt false policyW813k19h19 19 19 33221 56667 68331 :=
  ChainAt.cons partW813k19h19_70 (chainW813k19h19_71)

private theorem partW813k19h19_72 : entry false policyW813k19h19 19 19 45191 43687 5 1999 68331 79996 = true := by
  decide +kernel

private theorem partW813k19h19_73 : entry false policyW813k19h19 19 19 43687 41757 5 1000 68331 79996 = true := by
  decide +kernel

private theorem partW813k19h19_74 : entry false policyW813k19h19 19 19 41757 37995 5 1000 68331 79996 = true := by
  decide +kernel

private theorem partW813k19h19_75 : entry false policyW813k19h19 19 19 37995 30399 5 1000 68331 79996 = true := by
  decide +kernel

private theorem chainW813k19h19_76 : ChainAt false policyW813k19h19 19 19 30399 68331 79996 :=
  ChainAt.close (by decide +kernel : min 79996 (Maple.exteriorCost 30399) < 68331)

private theorem chainW813k19h19_64 : ChainAt false policyW813k19h19 19 19 45191 56667 79996 :=
  ChainAt.split (mid:=68331) (ChainAt.cons partW813k19h19_65 (ChainAt.cons partW813k19h19_66 (ChainAt.cons partW813k19h19_67 (ChainAt.cons partW813k19h19_68 (ChainAt.cons partW813k19h19_69 (chainW813k19h19_70)))))) (ChainAt.cons partW813k19h19_72 (ChainAt.cons partW813k19h19_73 (ChainAt.cons partW813k19h19_74 (ChainAt.cons partW813k19h19_75 (chainW813k19h19_76)))))

private theorem partW813k19h19_77 : entry false policyW813k19h19 19 19 48993 46321 5 1999 79996 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_78 : entry false policyW813k19h19 19 19 46321 43854 5 1999 79996 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_79 : entry false policyW813k19h19 19 19 43854 40863 5 1000 79996 1000000 = true := by
  decide +kernel

private theorem partW813k19h19_80 : entry false policyW813k19h19 19 19 40863 34246 5 1000 79996 1000000 = true := by
  decide +kernel

private theorem chainW813k19h19_81 : ChainAt false policyW813k19h19 19 19 34246 79996 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34246) < 79996)

private theorem chainW813k19h19_59 : ChainAt false policyW813k19h19 19 19 48993 56667 1000000 :=
  ChainAt.split (mid:=79996) (ChainAt.cons partW813k19h19_60 (ChainAt.cons partW813k19h19_61 (ChainAt.cons partW813k19h19_62 (ChainAt.cons partW813k19h19_63 (chainW813k19h19_64))))) (ChainAt.cons partW813k19h19_77 (ChainAt.cons partW813k19h19_78 (ChainAt.cons partW813k19h19_79 (ChainAt.cons partW813k19h19_80 (chainW813k19h19_81)))))

private theorem chainW813k19h19_56 : ChainAt false policyW813k19h19 19 19 51709 56667 1000000 :=
  ChainAt.cons partW813k19h19_56 (ChainAt.cons partW813k19h19_57 (ChainAt.cons partW813k19h19_58 (chainW813k19h19_59)))

private theorem chainW813k19h19_11 : ChainAt false policyW813k19h19 19 19 53456 0 1000000 :=
  ChainAt.split (mid:=56667) (ChainAt.cons partW813k19h19_12 (chainW813k19h19_13)) (ChainAt.cons partW813k19h19_55 (chainW813k19h19_56))

private theorem coverW813k19h19 : Covers false policyW813k19h19 19 19 :=
  ChainAt.cons partW813k19h19_0 (ChainAt.cons partW813k19h19_1 (ChainAt.cons partW813k19h19_2 (ChainAt.cons partW813k19h19_3 (ChainAt.cons partW813k19h19_4 (ChainAt.cons partW813k19h19_5 (ChainAt.cons partW813k19h19_6 (ChainAt.cons partW813k19h19_7 (ChainAt.cons partW813k19h19_8 (ChainAt.cons partW813k19h19_9 (ChainAt.cons partW813k19h19_10 (chainW813k19h19_11)))))))))))

theorem rangeW813k19h19 : Section false 813 824 19 19 :=
  section_of (p:=8177) (u:=97297) (P:=42437) coverW813k19h19 tollW813k19h19 gainW813k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
