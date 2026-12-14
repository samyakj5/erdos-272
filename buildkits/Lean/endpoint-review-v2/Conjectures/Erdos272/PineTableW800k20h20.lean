module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 812, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k20h20 : Mid.Policy := ⟨800, 812, 3, 2, 8496, 98109, false⟩

private theorem gainW800k20h20 : WorstPoint.Gram.checkGain false 20 44532 800 13 = true := by
  decide +kernel

private theorem tollW800k20h20 : WorstPoint.hitToll policyW800k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k20h20_0 : entry false policyW800k20h20 20 20 254000 133049 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_1 : entry false policyW800k20h20 20 20 133049 112969 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_2 : entry false policyW800k20h20 20 20 112969 94817 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_3 : entry false policyW800k20h20 20 20 94817 84234 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_4 : entry false policyW800k20h20 20 20 84234 78545 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_5 : entry false policyW800k20h20 20 20 78545 75007 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_6 : entry false policyW800k20h20 20 20 75007 73038 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_7 : entry false policyW800k20h20 20 20 73038 71950 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_8 : entry false policyW800k20h20 20 20 71950 71451 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_10 : entry false policyW800k20h20 20 20 71451 67361 5 1999 0 77450 = true := by
  decide +kernel

private theorem partW800k20h20_11 : entry false policyW800k20h20 20 20 67361 65134 5 1999 0 77450 = true := by
  decide +kernel

private theorem partW800k20h20_12 : entry false policyW800k20h20 20 20 65134 64080 5 1999 0 77450 = true := by
  decide +kernel

private theorem partW800k20h20_14 : entry false policyW800k20h20 20 20 64080 61769 5 1999 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_15 : entry false policyW800k20h20 20 20 61769 59744 5 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_16 : entry false policyW800k20h20 20 20 59744 56743 5 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_17 : entry false policyW800k20h20 20 20 56743 52342 5 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_18 : entry false policyW800k20h20 20 20 52342 45755 5 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_19 : entry false policyW800k20h20 20 20 45755 35739 5 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_20 : entry false policyW800k20h20 20 20 35739 19475 5 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_21 : entry false policyW800k20h20 20 20 19475 0 3 1000 0 38725 = true := by
  decide +kernel

private theorem partW800k20h20_22 : entry false policyW800k20h20 20 20 64080 63154 5 1999 38725 77450 = true := by
  decide +kernel

private theorem partW800k20h20_24 : entry false policyW800k20h20 20 20 63154 61763 5 1999 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_25 : entry false policyW800k20h20 20 20 61763 60126 5 1000 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_26 : entry false policyW800k20h20 20 20 60126 57651 5 1000 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_27 : entry false policyW800k20h20 20 20 57651 54007 5 1000 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_28 : entry false policyW800k20h20 20 20 54007 48558 5 1000 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_29 : entry false policyW800k20h20 20 20 48558 40149 5 1000 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_30 : entry false policyW800k20h20 20 20 40149 26602 5 1000 38725 58087 = true := by
  decide +kernel

private theorem partW800k20h20_31 : entry false policyW800k20h20 20 20 26602 1918 5 1000 38725 58087 = true := by
  decide +kernel

private theorem chainW800k20h20_32 : ChainAt false policyW800k20h20 20 20 1918 38725 58087 :=
  ChainAt.close (by decide +kernel : min 58087 (Maple.exteriorCost 1918) < 38725)

private theorem partW800k20h20_33 : entry false policyW800k20h20 20 20 63154 62277 5 1999 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_34 : entry false policyW800k20h20 20 20 62277 61367 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_35 : entry false policyW800k20h20 20 20 61367 59977 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_36 : entry false policyW800k20h20 20 20 59977 57857 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_37 : entry false policyW800k20h20 20 20 57857 54718 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_38 : entry false policyW800k20h20 20 20 54718 49921 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_39 : entry false policyW800k20h20 20 20 49921 42344 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_40 : entry false policyW800k20h20 20 20 42344 29849 5 1000 58087 77450 = true := by
  decide +kernel

private theorem partW800k20h20_41 : entry false policyW800k20h20 20 20 29849 6397 5 1000 58087 77450 = true := by
  decide +kernel

private theorem chainW800k20h20_42 : ChainAt false policyW800k20h20 20 20 6397 58087 77450 :=
  ChainAt.close (by decide +kernel : min 77450 (Maple.exteriorCost 6397) < 58087)

private theorem chainW800k20h20_23 : ChainAt false policyW800k20h20 20 20 63154 38725 77450 :=
  ChainAt.split (mid:=58087) (ChainAt.cons partW800k20h20_24 (ChainAt.cons partW800k20h20_25 (ChainAt.cons partW800k20h20_26 (ChainAt.cons partW800k20h20_27 (ChainAt.cons partW800k20h20_28 (ChainAt.cons partW800k20h20_29 (ChainAt.cons partW800k20h20_30 (ChainAt.cons partW800k20h20_31 (chainW800k20h20_32))))))))) (ChainAt.cons partW800k20h20_33 (ChainAt.cons partW800k20h20_34 (ChainAt.cons partW800k20h20_35 (ChainAt.cons partW800k20h20_36 (ChainAt.cons partW800k20h20_37 (ChainAt.cons partW800k20h20_38 (ChainAt.cons partW800k20h20_39 (ChainAt.cons partW800k20h20_40 (ChainAt.cons partW800k20h20_41 (chainW800k20h20_42))))))))))

private theorem chainW800k20h20_13 : ChainAt false policyW800k20h20 20 20 64080 0 77450 :=
  ChainAt.split (mid:=38725) (ChainAt.cons partW800k20h20_14 (ChainAt.cons partW800k20h20_15 (ChainAt.cons partW800k20h20_16 (ChainAt.cons partW800k20h20_17 (ChainAt.cons partW800k20h20_18 (ChainAt.cons partW800k20h20_19 (ChainAt.cons partW800k20h20_20 (ChainAt.endAt partW800k20h20_21)))))))) (ChainAt.cons partW800k20h20_22 (chainW800k20h20_23))

private theorem partW800k20h20_43 : entry false policyW800k20h20 20 20 71451 69940 5 1999 77450 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_44 : entry false policyW800k20h20 20 20 69940 68922 5 1999 77450 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_45 : entry false policyW800k20h20 20 20 68922 68296 5 1999 77450 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_46 : entry false policyW800k20h20 20 20 68296 67543 5 1999 77450 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_47 : entry false policyW800k20h20 20 20 67543 67089 5 1999 77450 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_49 : entry false policyW800k20h20 20 20 67089 65209 5 1999 77450 111044 = true := by
  decide +kernel

private theorem partW800k20h20_50 : entry false policyW800k20h20 20 20 65209 64214 5 1999 77450 111044 = true := by
  decide +kernel

private theorem partW800k20h20_52 : entry false policyW800k20h20 20 20 64214 62944 5 1999 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_53 : entry false policyW800k20h20 20 20 62944 62282 5 1999 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_54 : entry false policyW800k20h20 20 20 62282 61526 5 1000 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_55 : entry false policyW800k20h20 20 20 61526 60408 5 1000 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_56 : entry false policyW800k20h20 20 20 60408 58577 5 1000 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_57 : entry false policyW800k20h20 20 20 58577 55823 5 1000 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_58 : entry false policyW800k20h20 20 20 55823 51412 5 1000 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_59 : entry false policyW800k20h20 20 20 51412 44271 5 1000 77450 94247 = true := by
  decide +kernel

private theorem partW800k20h20_60 : entry false policyW800k20h20 20 20 44271 31828 5 1000 77450 94247 = true := by
  decide +kernel

private theorem chainW800k20h20_61 : ChainAt false policyW800k20h20 20 20 31828 77450 94247 :=
  ChainAt.close (by decide +kernel : min 94247 (Maple.exteriorCost 31828) < 77450)

private theorem chainW800k20h20_60 : ChainAt false policyW800k20h20 20 20 44271 77450 94247 :=
  ChainAt.cons partW800k20h20_60 (chainW800k20h20_61)

private theorem partW800k20h20_62 : entry false policyW800k20h20 20 20 64214 62930 5 1999 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_63 : entry false policyW800k20h20 20 20 62930 62210 5 1999 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_64 : entry false policyW800k20h20 20 20 62210 61372 5 1000 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_65 : entry false policyW800k20h20 20 20 61372 60019 5 1000 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_66 : entry false policyW800k20h20 20 20 60019 57788 5 1000 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_67 : entry false policyW800k20h20 20 20 57788 54312 5 1000 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_68 : entry false policyW800k20h20 20 20 54312 48277 5 1000 94247 111044 = true := by
  decide +kernel

private theorem partW800k20h20_69 : entry false policyW800k20h20 20 20 48277 36795 5 1000 94247 111044 = true := by
  decide +kernel

private theorem chainW800k20h20_70 : ChainAt false policyW800k20h20 20 20 36795 94247 111044 :=
  ChainAt.close (by decide +kernel : min 111044 (Maple.exteriorCost 36795) < 94247)

private theorem chainW800k20h20_51 : ChainAt false policyW800k20h20 20 20 64214 77450 111044 :=
  ChainAt.split (mid:=94247) (ChainAt.cons partW800k20h20_52 (ChainAt.cons partW800k20h20_53 (ChainAt.cons partW800k20h20_54 (ChainAt.cons partW800k20h20_55 (ChainAt.cons partW800k20h20_56 (ChainAt.cons partW800k20h20_57 (ChainAt.cons partW800k20h20_58 (ChainAt.cons partW800k20h20_59 (chainW800k20h20_60))))))))) (ChainAt.cons partW800k20h20_62 (ChainAt.cons partW800k20h20_63 (ChainAt.cons partW800k20h20_64 (ChainAt.cons partW800k20h20_65 (ChainAt.cons partW800k20h20_66 (ChainAt.cons partW800k20h20_67 (ChainAt.cons partW800k20h20_68 (ChainAt.cons partW800k20h20_69 (chainW800k20h20_70)))))))))

private theorem partW800k20h20_71 : entry false policyW800k20h20 20 20 67089 64997 5 1999 111044 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_72 : entry false policyW800k20h20 20 20 64997 63475 5 1999 111044 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_73 : entry false policyW800k20h20 20 20 63475 62393 5 1999 111044 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_74 : entry false policyW800k20h20 20 20 62393 61329 5 1000 111044 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_75 : entry false policyW800k20h20 20 20 61329 59462 5 1000 111044 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_76 : entry false policyW800k20h20 20 20 59462 55946 5 1000 111044 1000000 = true := by
  decide +kernel

private theorem partW800k20h20_77 : entry false policyW800k20h20 20 20 55946 48968 5 1000 111044 1000000 = true := by
  decide +kernel

private theorem chainW800k20h20_78 : ChainAt false policyW800k20h20 20 20 48968 111044 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48968) < 111044)

private theorem chainW800k20h20_48 : ChainAt false policyW800k20h20 20 20 67089 77450 1000000 :=
  ChainAt.split (mid:=111044) (ChainAt.cons partW800k20h20_49 (ChainAt.cons partW800k20h20_50 (chainW800k20h20_51))) (ChainAt.cons partW800k20h20_71 (ChainAt.cons partW800k20h20_72 (ChainAt.cons partW800k20h20_73 (ChainAt.cons partW800k20h20_74 (ChainAt.cons partW800k20h20_75 (ChainAt.cons partW800k20h20_76 (ChainAt.cons partW800k20h20_77 (chainW800k20h20_78))))))))

private theorem chainW800k20h20_46 : ChainAt false policyW800k20h20 20 20 68296 77450 1000000 :=
  ChainAt.cons partW800k20h20_46 (ChainAt.cons partW800k20h20_47 (chainW800k20h20_48))

private theorem chainW800k20h20_9 : ChainAt false policyW800k20h20 20 20 71451 0 1000000 :=
  ChainAt.split (mid:=77450) (ChainAt.cons partW800k20h20_10 (ChainAt.cons partW800k20h20_11 (ChainAt.cons partW800k20h20_12 (chainW800k20h20_13)))) (ChainAt.cons partW800k20h20_43 (ChainAt.cons partW800k20h20_44 (ChainAt.cons partW800k20h20_45 (chainW800k20h20_46))))

private theorem coverW800k20h20 : Covers false policyW800k20h20 20 20 :=
  ChainAt.cons partW800k20h20_0 (ChainAt.cons partW800k20h20_1 (ChainAt.cons partW800k20h20_2 (ChainAt.cons partW800k20h20_3 (ChainAt.cons partW800k20h20_4 (ChainAt.cons partW800k20h20_5 (ChainAt.cons partW800k20h20_6 (ChainAt.cons partW800k20h20_7 (ChainAt.cons partW800k20h20_8 (chainW800k20h20_9)))))))))

theorem rangeW800k20h20 : Section false 800 812 20 20 :=
  section_of (p:=8496) (u:=98109) (P:=44532) coverW800k20h20 tollW800k20h20 gainW800k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
