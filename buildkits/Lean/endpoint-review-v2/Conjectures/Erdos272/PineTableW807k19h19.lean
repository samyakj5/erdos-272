module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 807 to 812, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW807k19h19 : Mid.Policy := ⟨807, 812, 3, 2, 8213, 97527, false⟩

private theorem gainW807k19h19 : WorstPoint.Gram.checkGain false 19 42642 807 6 = true := by
  decide +kernel

private theorem tollW807k19h19 : WorstPoint.hitToll policyW807k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW807k19h19_0 : entry false policyW807k19h19 19 19 254000 127426 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_1 : entry false policyW807k19h19 19 19 127426 105466 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_2 : entry false policyW807k19h19 19 19 105466 85297 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_3 : entry false policyW807k19h19 19 19 85297 73389 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_4 : entry false policyW807k19h19 19 19 73389 66082 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_5 : entry false policyW807k19h19 19 19 66082 61592 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_6 : entry false policyW807k19h19 19 19 61592 58715 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_7 : entry false policyW807k19h19 19 19 58715 56816 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_8 : entry false policyW807k19h19 19 19 56816 55649 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_9 : entry false policyW807k19h19 19 19 55649 54928 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_10 : entry false policyW807k19h19 19 19 54928 54399 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_12 : entry false policyW807k19h19 19 19 54399 51106 5 1999 0 57732 = true := by
  decide +kernel

private theorem partW807k19h19_13 : entry false policyW807k19h19 19 19 51106 49487 5 1999 0 57732 = true := by
  decide +kernel

private theorem partW807k19h19_14 : entry false policyW807k19h19 19 19 49487 48726 5 1999 0 57732 = true := by
  decide +kernel

private theorem partW807k19h19_16 : entry false policyW807k19h19 19 19 48726 46794 5 1999 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_17 : entry false policyW807k19h19 19 19 46794 45602 5 1999 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_18 : entry false policyW807k19h19 19 19 45602 44695 5 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_19 : entry false policyW807k19h19 19 19 44695 43177 5 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_20 : entry false policyW807k19h19 19 19 43177 40658 5 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_21 : entry false policyW807k19h19 19 19 40658 36246 5 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_22 : entry false policyW807k19h19 19 19 36246 28577 5 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_23 : entry false policyW807k19h19 19 19 28577 13842 4 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_24 : entry false policyW807k19h19 19 19 13842 0 2 1000 0 28866 = true := by
  decide +kernel

private theorem partW807k19h19_25 : entry false policyW807k19h19 19 19 48726 47621 5 1999 28866 57732 = true := by
  decide +kernel

private theorem partW807k19h19_26 : entry false policyW807k19h19 19 19 47621 47032 5 1999 28866 57732 = true := by
  decide +kernel

private theorem partW807k19h19_28 : entry false policyW807k19h19 19 19 47032 45964 5 1999 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_29 : entry false policyW807k19h19 19 19 45964 45286 5 1999 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_30 : entry false policyW807k19h19 19 19 45286 44199 5 1000 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_31 : entry false policyW807k19h19 19 19 44199 42400 5 1000 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_32 : entry false policyW807k19h19 19 19 42400 39387 5 1000 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_33 : entry false policyW807k19h19 19 19 39387 34012 5 1000 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_34 : entry false policyW807k19h19 19 19 34012 24295 5 1000 28866 43299 = true := by
  decide +kernel

private theorem partW807k19h19_35 : entry false policyW807k19h19 19 19 24295 4474 4 1000 28866 43299 = true := by
  decide +kernel

private theorem chainW807k19h19_36 : ChainAt false policyW807k19h19 19 19 4474 28866 43299 :=
  ChainAt.close (by decide +kernel : min 43299 (Maple.exteriorCost 4474) < 28866)

private theorem partW807k19h19_37 : entry false policyW807k19h19 19 19 47032 46158 5 1999 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_38 : entry false policyW807k19h19 19 19 46158 45561 5 1999 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_39 : entry false policyW807k19h19 19 19 45561 44877 5 1000 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_40 : entry false policyW807k19h19 19 19 44877 43684 5 1000 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_41 : entry false policyW807k19h19 19 19 43684 41688 5 1000 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_42 : entry false policyW807k19h19 19 19 41688 38126 5 1000 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_43 : entry false policyW807k19h19 19 19 38126 31715 5 1000 43299 57732 = true := by
  decide +kernel

private theorem partW807k19h19_44 : entry false policyW807k19h19 19 19 31715 19577 5 1000 43299 57732 = true := by
  decide +kernel

private theorem chainW807k19h19_45 : ChainAt false policyW807k19h19 19 19 19577 43299 57732 :=
  ChainAt.close (by decide +kernel : min 57732 (Maple.exteriorCost 19577) < 43299)

private theorem chainW807k19h19_27 : ChainAt false policyW807k19h19 19 19 47032 28866 57732 :=
  ChainAt.split (mid:=43299) (ChainAt.cons partW807k19h19_28 (ChainAt.cons partW807k19h19_29 (ChainAt.cons partW807k19h19_30 (ChainAt.cons partW807k19h19_31 (ChainAt.cons partW807k19h19_32 (ChainAt.cons partW807k19h19_33 (ChainAt.cons partW807k19h19_34 (ChainAt.cons partW807k19h19_35 (chainW807k19h19_36))))))))) (ChainAt.cons partW807k19h19_37 (ChainAt.cons partW807k19h19_38 (ChainAt.cons partW807k19h19_39 (ChainAt.cons partW807k19h19_40 (ChainAt.cons partW807k19h19_41 (ChainAt.cons partW807k19h19_42 (ChainAt.cons partW807k19h19_43 (ChainAt.cons partW807k19h19_44 (chainW807k19h19_45)))))))))

private theorem chainW807k19h19_15 : ChainAt false policyW807k19h19 19 19 48726 0 57732 :=
  ChainAt.split (mid:=28866) (ChainAt.cons partW807k19h19_16 (ChainAt.cons partW807k19h19_17 (ChainAt.cons partW807k19h19_18 (ChainAt.cons partW807k19h19_19 (ChainAt.cons partW807k19h19_20 (ChainAt.cons partW807k19h19_21 (ChainAt.cons partW807k19h19_22 (ChainAt.cons partW807k19h19_23 (ChainAt.endAt partW807k19h19_24))))))))) (ChainAt.cons partW807k19h19_25 (ChainAt.cons partW807k19h19_26 (chainW807k19h19_27)))

private theorem chainW807k19h19_13 : ChainAt false policyW807k19h19 19 19 51106 0 57732 :=
  ChainAt.cons partW807k19h19_13 (ChainAt.cons partW807k19h19_14 (chainW807k19h19_15))

private theorem partW807k19h19_46 : entry false policyW807k19h19 19 19 54399 52663 5 1999 57732 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_47 : entry false policyW807k19h19 19 19 52663 51527 5 1999 57732 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_48 : entry false policyW807k19h19 19 19 51527 50700 5 1999 57732 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_49 : entry false policyW807k19h19 19 19 50700 50066 5 1999 57732 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_51 : entry false policyW807k19h19 19 19 50066 48395 5 1999 57732 81726 = true := by
  decide +kernel

private theorem partW807k19h19_52 : entry false policyW807k19h19 19 19 48395 47384 5 1999 57732 81726 = true := by
  decide +kernel

private theorem partW807k19h19_53 : entry false policyW807k19h19 19 19 47384 46781 5 1999 57732 81726 = true := by
  decide +kernel

private theorem partW807k19h19_54 : entry false policyW807k19h19 19 19 46781 46274 5 1999 57732 81726 = true := by
  decide +kernel

private theorem partW807k19h19_56 : entry false policyW807k19h19 19 19 46274 45341 5 1999 57732 69729 = true := by
  decide +kernel

private theorem partW807k19h19_57 : entry false policyW807k19h19 19 19 45341 44265 5 1000 57732 69729 = true := by
  decide +kernel

private theorem partW807k19h19_58 : entry false policyW807k19h19 19 19 44265 42371 5 1000 57732 69729 = true := by
  decide +kernel

private theorem partW807k19h19_59 : entry false policyW807k19h19 19 19 42371 38996 5 1000 57732 69729 = true := by
  decide +kernel

private theorem partW807k19h19_60 : entry false policyW807k19h19 19 19 38996 32611 5 1000 57732 69729 = true := by
  decide +kernel

private theorem partW807k19h19_61 : entry false policyW807k19h19 19 19 32611 19791 5 1000 57732 69729 = true := by
  decide +kernel

private theorem chainW807k19h19_62 : ChainAt false policyW807k19h19 19 19 19791 57732 69729 :=
  ChainAt.close (by decide +kernel : min 69729 (Maple.exteriorCost 19791) < 57732)

private theorem chainW807k19h19_61 : ChainAt false policyW807k19h19 19 19 32611 57732 69729 :=
  ChainAt.cons partW807k19h19_61 (chainW807k19h19_62)

private theorem partW807k19h19_63 : entry false policyW807k19h19 19 19 46274 44807 5 1999 69729 81726 = true := by
  decide +kernel

private theorem partW807k19h19_64 : entry false policyW807k19h19 19 19 44807 42748 5 1000 69729 81726 = true := by
  decide +kernel

private theorem partW807k19h19_65 : entry false policyW807k19h19 19 19 42748 38938 5 1000 69729 81726 = true := by
  decide +kernel

private theorem partW807k19h19_66 : entry false policyW807k19h19 19 19 38938 31256 5 1000 69729 81726 = true := by
  decide +kernel

private theorem chainW807k19h19_67 : ChainAt false policyW807k19h19 19 19 31256 69729 81726 :=
  ChainAt.close (by decide +kernel : min 81726 (Maple.exteriorCost 31256) < 69729)

private theorem chainW807k19h19_55 : ChainAt false policyW807k19h19 19 19 46274 57732 81726 :=
  ChainAt.split (mid:=69729) (ChainAt.cons partW807k19h19_56 (ChainAt.cons partW807k19h19_57 (ChainAt.cons partW807k19h19_58 (ChainAt.cons partW807k19h19_59 (ChainAt.cons partW807k19h19_60 (chainW807k19h19_61)))))) (ChainAt.cons partW807k19h19_63 (ChainAt.cons partW807k19h19_64 (ChainAt.cons partW807k19h19_65 (ChainAt.cons partW807k19h19_66 (chainW807k19h19_67)))))

private theorem partW807k19h19_68 : entry false policyW807k19h19 19 19 50066 47434 5 1999 81726 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_69 : entry false policyW807k19h19 19 19 47434 45047 5 1999 81726 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_70 : entry false policyW807k19h19 19 19 45047 42044 5 1000 81726 1000000 = true := by
  decide +kernel

private theorem partW807k19h19_71 : entry false policyW807k19h19 19 19 42044 35532 5 1000 81726 1000000 = true := by
  decide +kernel

private theorem chainW807k19h19_72 : ChainAt false policyW807k19h19 19 19 35532 81726 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35532) < 81726)

private theorem chainW807k19h19_50 : ChainAt false policyW807k19h19 19 19 50066 57732 1000000 :=
  ChainAt.split (mid:=81726) (ChainAt.cons partW807k19h19_51 (ChainAt.cons partW807k19h19_52 (ChainAt.cons partW807k19h19_53 (ChainAt.cons partW807k19h19_54 (chainW807k19h19_55))))) (ChainAt.cons partW807k19h19_68 (ChainAt.cons partW807k19h19_69 (ChainAt.cons partW807k19h19_70 (ChainAt.cons partW807k19h19_71 (chainW807k19h19_72)))))

private theorem chainW807k19h19_47 : ChainAt false policyW807k19h19 19 19 52663 57732 1000000 :=
  ChainAt.cons partW807k19h19_47 (ChainAt.cons partW807k19h19_48 (ChainAt.cons partW807k19h19_49 (chainW807k19h19_50)))

private theorem chainW807k19h19_11 : ChainAt false policyW807k19h19 19 19 54399 0 1000000 :=
  ChainAt.split (mid:=57732) (ChainAt.cons partW807k19h19_12 (chainW807k19h19_13)) (ChainAt.cons partW807k19h19_46 (chainW807k19h19_47))

private theorem coverW807k19h19 : Covers false policyW807k19h19 19 19 :=
  ChainAt.cons partW807k19h19_0 (ChainAt.cons partW807k19h19_1 (ChainAt.cons partW807k19h19_2 (ChainAt.cons partW807k19h19_3 (ChainAt.cons partW807k19h19_4 (ChainAt.cons partW807k19h19_5 (ChainAt.cons partW807k19h19_6 (ChainAt.cons partW807k19h19_7 (ChainAt.cons partW807k19h19_8 (ChainAt.cons partW807k19h19_9 (ChainAt.cons partW807k19h19_10 (chainW807k19h19_11)))))))))))

theorem rangeW807k19h19 : Section false 807 812 19 19 :=
  section_of (p:=8213) (u:=97527) (P:=42642) coverW807k19h19 tollW807k19h19 gainW807k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
