module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 755 to 769, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW755k21h21 : Mid.Policy := ⟨755, 769, 8, 5, 9392, 98929, false⟩

private theorem gainW755k21h21 : WorstPoint.Gram.checkGain false 21 44971 755 15 = true := by
  decide +kernel

private theorem tollW755k21h21 : WorstPoint.hitToll policyW755k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW755k21h21_0 : entry false policyW755k21h21 21 21 254000 145375 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_1 : entry false policyW755k21h21 21 21 145375 128907 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_2 : entry false policyW755k21h21 21 21 128907 122470 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_3 : entry false policyW755k21h21 21 21 122470 114221 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_4 : entry false policyW755k21h21 21 21 114221 108461 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_5 : entry false policyW755k21h21 21 21 108461 105181 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_6 : entry false policyW755k21h21 21 21 105181 103353 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_7 : entry false policyW755k21h21 21 21 103353 102422 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_8 : entry false policyW755k21h21 21 21 102422 101915 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_9 : entry false policyW755k21h21 21 21 101915 101673 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_11 : entry false policyW755k21h21 21 21 101673 96232 5 1999 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_12 : entry false policyW755k21h21 21 21 96232 93975 5 1999 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_13 : entry false policyW755k21h21 21 21 93975 93069 5 1999 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_14 : entry false policyW755k21h21 21 21 93069 92122 5 1000 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_15 : entry false policyW755k21h21 21 21 92122 90996 5 1000 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_16 : entry false policyW755k21h21 21 21 90996 89564 5 1000 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_17 : entry false policyW755k21h21 21 21 89564 87565 5 1000 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_18 : entry false policyW755k21h21 21 21 87565 85109 5 1000 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_19 : entry false policyW755k21h21 21 21 85109 82069 5 1000 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_20 : entry false policyW755k21h21 21 21 82069 76543 5 1275602 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_21 : entry false policyW755k21h21 21 21 76543 68493 5 1150286 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_22 : entry false policyW755k21h21 21 21 68493 57360 5 1055902 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_23 : entry false policyW755k21h21 21 21 57360 41779 5 960798 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_24 : entry false policyW755k21h21 21 21 41779 17073 5 820398 0 114868 = true := by
  decide +kernel

private theorem partW755k21h21_25 : entry false policyW755k21h21 21 21 17073 0 2 525456 0 114868 = true := by
  decide +kernel

private theorem chainW755k21h21_13 : ChainAt false policyW755k21h21 21 21 93975 0 114868 :=
  ChainAt.cons partW755k21h21_13 (ChainAt.cons partW755k21h21_14 (ChainAt.cons partW755k21h21_15 (ChainAt.cons partW755k21h21_16 (ChainAt.cons partW755k21h21_17 (ChainAt.cons partW755k21h21_18 (ChainAt.cons partW755k21h21_19 (ChainAt.cons partW755k21h21_20 (ChainAt.cons partW755k21h21_21 (ChainAt.cons partW755k21h21_22 (ChainAt.cons partW755k21h21_23 (ChainAt.cons partW755k21h21_24 (ChainAt.endAt partW755k21h21_25))))))))))))

private theorem partW755k21h21_26 : entry false policyW755k21h21 21 21 101673 100657 5 1999 114868 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_27 : entry false policyW755k21h21 21 21 100657 100029 5 1999 114868 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_28 : entry false policyW755k21h21 21 21 100029 99707 5 1999 114868 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_30 : entry false policyW755k21h21 21 21 99707 97001 5 1999 114868 169758 = true := by
  decide +kernel

private theorem partW755k21h21_31 : entry false policyW755k21h21 21 21 97001 95735 5 1999 114868 169758 = true := by
  decide +kernel

private theorem partW755k21h21_32 : entry false policyW755k21h21 21 21 95735 95216 5 1999 114868 169758 = true := by
  decide +kernel

private theorem partW755k21h21_34 : entry false policyW755k21h21 21 21 95216 93421 5 1999 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_35 : entry false policyW755k21h21 21 21 93421 92513 5 1000 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_36 : entry false policyW755k21h21 21 21 92513 91312 5 1000 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_37 : entry false policyW755k21h21 21 21 91312 89807 5 1000 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_38 : entry false policyW755k21h21 21 21 89807 87785 5 1000 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_39 : entry false policyW755k21h21 21 21 87785 85201 5 1000 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_40 : entry false policyW755k21h21 21 21 85201 81896 5 1000 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_41 : entry false policyW755k21h21 21 21 81896 75859 5 1267762 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_42 : entry false policyW755k21h21 21 21 75859 66700 5 1140436 114868 142313 = true := by
  decide +kernel

private theorem partW755k21h21_43 : entry false policyW755k21h21 21 21 66700 53087 5 1039012 114868 142313 = true := by
  decide +kernel

private theorem chainW755k21h21_44 : ChainAt false policyW755k21h21 21 21 53087 114868 142313 :=
  ChainAt.close (by decide +kernel : min 142313 (Maple.exteriorCost 53087) < 114868)

private theorem chainW755k21h21_42 : ChainAt false policyW755k21h21 21 21 75859 114868 142313 :=
  ChainAt.cons partW755k21h21_42 (ChainAt.cons partW755k21h21_43 (chainW755k21h21_44))

private theorem partW755k21h21_45 : entry false policyW755k21h21 21 21 95216 94176 5 1999 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_46 : entry false policyW755k21h21 21 21 94176 93632 5 1999 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_47 : entry false policyW755k21h21 21 21 93632 93399 5 1999 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_48 : entry false policyW755k21h21 21 21 93399 93141 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_49 : entry false policyW755k21h21 21 21 93141 92698 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_50 : entry false policyW755k21h21 21 21 92698 92131 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_51 : entry false policyW755k21h21 21 21 92131 91418 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_52 : entry false policyW755k21h21 21 21 91418 90519 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_53 : entry false policyW755k21h21 21 21 90519 89312 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_54 : entry false policyW755k21h21 21 21 89312 87484 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_55 : entry false policyW755k21h21 21 21 87484 85087 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_56 : entry false policyW755k21h21 21 21 85087 81967 5 1000 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_57 : entry false policyW755k21h21 21 21 81967 76001 5 1270856 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_58 : entry false policyW755k21h21 21 21 76001 66185 5 1142438 142313 169758 = true := by
  decide +kernel

private theorem partW755k21h21_59 : entry false policyW755k21h21 21 21 66185 48027 5 1034338 142313 169758 = true := by
  decide +kernel

private theorem chainW755k21h21_60 : ChainAt false policyW755k21h21 21 21 48027 142313 169758 :=
  ChainAt.close (by decide +kernel : min 169758 (Maple.exteriorCost 48027) < 142313)

private theorem chainW755k21h21_53 : ChainAt false policyW755k21h21 21 21 90519 142313 169758 :=
  ChainAt.cons partW755k21h21_53 (ChainAt.cons partW755k21h21_54 (ChainAt.cons partW755k21h21_55 (ChainAt.cons partW755k21h21_56 (ChainAt.cons partW755k21h21_57 (ChainAt.cons partW755k21h21_58 (ChainAt.cons partW755k21h21_59 (chainW755k21h21_60)))))))

private theorem chainW755k21h21_33 : ChainAt false policyW755k21h21 21 21 95216 114868 169758 :=
  ChainAt.split (mid:=142313) (ChainAt.cons partW755k21h21_34 (ChainAt.cons partW755k21h21_35 (ChainAt.cons partW755k21h21_36 (ChainAt.cons partW755k21h21_37 (ChainAt.cons partW755k21h21_38 (ChainAt.cons partW755k21h21_39 (ChainAt.cons partW755k21h21_40 (ChainAt.cons partW755k21h21_41 (chainW755k21h21_42))))))))) (ChainAt.cons partW755k21h21_45 (ChainAt.cons partW755k21h21_46 (ChainAt.cons partW755k21h21_47 (ChainAt.cons partW755k21h21_48 (ChainAt.cons partW755k21h21_49 (ChainAt.cons partW755k21h21_50 (ChainAt.cons partW755k21h21_51 (ChainAt.cons partW755k21h21_52 (chainW755k21h21_53)))))))))

private theorem partW755k21h21_61 : entry false policyW755k21h21 21 21 99707 97959 5 1999 169758 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_62 : entry false policyW755k21h21 21 21 97959 96761 5 1999 169758 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_63 : entry false policyW755k21h21 21 21 96761 96031 5 1999 169758 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_64 : entry false policyW755k21h21 21 21 96031 95575 5 1999 169758 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_65 : entry false policyW755k21h21 21 21 95575 95317 5 1999 169758 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_67 : entry false policyW755k21h21 21 21 95317 93997 5 1999 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_68 : entry false policyW755k21h21 21 21 93997 93230 5 1999 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_69 : entry false policyW755k21h21 21 21 93230 92624 5 1000 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_70 : entry false policyW755k21h21 21 21 92624 91661 5 1000 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_71 : entry false policyW755k21h21 21 21 91661 90382 5 1000 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_72 : entry false policyW755k21h21 21 21 90382 88622 5 1000 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_73 : entry false policyW755k21h21 21 21 88622 85921 5 1000 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_74 : entry false policyW755k21h21 21 21 85921 81974 5 1000 169758 191582 = true := by
  decide +kernel

private theorem partW755k21h21_75 : entry false policyW755k21h21 21 21 81974 73715 5 1271168 169758 191582 = true := by
  decide +kernel

private theorem chainW755k21h21_76 : ChainAt false policyW755k21h21 21 21 73715 169758 191582 :=
  ChainAt.close (by decide +kernel : min 191582 (Maple.exteriorCost 73715) < 169758)

private theorem chainW755k21h21_73 : ChainAt false policyW755k21h21 21 21 88622 169758 191582 :=
  ChainAt.cons partW755k21h21_73 (ChainAt.cons partW755k21h21_74 (ChainAt.cons partW755k21h21_75 (chainW755k21h21_76)))

private theorem partW755k21h21_77 : entry false policyW755k21h21 21 21 95317 93291 5 1999 191582 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_78 : entry false policyW755k21h21 21 21 93291 91639 5 1999 191582 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_79 : entry false policyW755k21h21 21 21 91639 88859 5 1000 191582 1000000 = true := by
  decide +kernel

private theorem partW755k21h21_80 : entry false policyW755k21h21 21 21 88859 83814 5 1000 191582 1000000 = true := by
  decide +kernel

private theorem chainW755k21h21_81 : ChainAt false policyW755k21h21 21 21 83814 191582 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 83814) < 191582)

private theorem chainW755k21h21_66 : ChainAt false policyW755k21h21 21 21 95317 169758 1000000 :=
  ChainAt.split (mid:=191582) (ChainAt.cons partW755k21h21_67 (ChainAt.cons partW755k21h21_68 (ChainAt.cons partW755k21h21_69 (ChainAt.cons partW755k21h21_70 (ChainAt.cons partW755k21h21_71 (ChainAt.cons partW755k21h21_72 (chainW755k21h21_73))))))) (ChainAt.cons partW755k21h21_77 (ChainAt.cons partW755k21h21_78 (ChainAt.cons partW755k21h21_79 (ChainAt.cons partW755k21h21_80 (chainW755k21h21_81)))))

private theorem chainW755k21h21_29 : ChainAt false policyW755k21h21 21 21 99707 114868 1000000 :=
  ChainAt.split (mid:=169758) (ChainAt.cons partW755k21h21_30 (ChainAt.cons partW755k21h21_31 (ChainAt.cons partW755k21h21_32 (chainW755k21h21_33)))) (ChainAt.cons partW755k21h21_61 (ChainAt.cons partW755k21h21_62 (ChainAt.cons partW755k21h21_63 (ChainAt.cons partW755k21h21_64 (ChainAt.cons partW755k21h21_65 (chainW755k21h21_66))))))

private theorem chainW755k21h21_28 : ChainAt false policyW755k21h21 21 21 100029 114868 1000000 :=
  ChainAt.cons partW755k21h21_28 (chainW755k21h21_29)

private theorem chainW755k21h21_10 : ChainAt false policyW755k21h21 21 21 101673 0 1000000 :=
  ChainAt.split (mid:=114868) (ChainAt.cons partW755k21h21_11 (ChainAt.cons partW755k21h21_12 (chainW755k21h21_13))) (ChainAt.cons partW755k21h21_26 (ChainAt.cons partW755k21h21_27 (chainW755k21h21_28)))

private theorem coverW755k21h21 : Covers false policyW755k21h21 21 21 :=
  ChainAt.cons partW755k21h21_0 (ChainAt.cons partW755k21h21_1 (ChainAt.cons partW755k21h21_2 (ChainAt.cons partW755k21h21_3 (ChainAt.cons partW755k21h21_4 (ChainAt.cons partW755k21h21_5 (ChainAt.cons partW755k21h21_6 (ChainAt.cons partW755k21h21_7 (ChainAt.cons partW755k21h21_8 (ChainAt.cons partW755k21h21_9 (chainW755k21h21_10))))))))))

theorem rangeW755k21h21 : Section false 755 769 21 21 :=
  section_of (p:=9392) (u:=98929) (P:=44971) coverW755k21h21 tollW755k21h21 gainW755k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
