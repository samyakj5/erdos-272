module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 824, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k21h21 : Mid.Policy := ⟨800, 824, 3, 2, 8908, 98460, false⟩

private theorem gainW800k21h21 : WorstPoint.Gram.checkGain false 21 46269 800 25 = true := by
  decide +kernel

private theorem tollW800k21h21 : WorstPoint.hitToll policyW800k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k21h21_0 : entry false policyW800k21h21 21 21 254000 138024 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_1 : entry false policyW800k21h21 21 21 138024 120208 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_2 : entry false policyW800k21h21 21 21 120208 107106 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_3 : entry false policyW800k21h21 21 21 107106 97039 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_4 : entry false policyW800k21h21 21 21 97039 91510 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_5 : entry false policyW800k21h21 21 21 91510 88517 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_6 : entry false policyW800k21h21 21 21 88517 86975 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_7 : entry false policyW800k21h21 21 21 86975 86127 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_9 : entry false policyW800k21h21 21 21 86127 81288 5 1999 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_10 : entry false policyW800k21h21 21 21 81288 79109 5 1999 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_11 : entry false policyW800k21h21 21 21 79109 77228 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_12 : entry false policyW800k21h21 21 21 77228 74836 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_13 : entry false policyW800k21h21 21 21 74836 71472 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_14 : entry false policyW800k21h21 21 21 71472 66817 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_15 : entry false policyW800k21h21 21 21 66817 60509 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_16 : entry false policyW800k21h21 21 21 60509 51947 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_17 : entry false policyW800k21h21 21 21 51947 40023 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_18 : entry false policyW800k21h21 21 21 40023 21725 5 1000 0 95188 = true := by
  decide +kernel

private theorem partW800k21h21_19 : entry false policyW800k21h21 21 21 21725 0 3 1000 0 95188 = true := by
  decide +kernel

private theorem chainW800k21h21_13 : ChainAt false policyW800k21h21 21 21 74836 0 95188 :=
  ChainAt.cons partW800k21h21_13 (ChainAt.cons partW800k21h21_14 (ChainAt.cons partW800k21h21_15 (ChainAt.cons partW800k21h21_16 (ChainAt.cons partW800k21h21_17 (ChainAt.cons partW800k21h21_18 (ChainAt.endAt partW800k21h21_19))))))

private theorem partW800k21h21_20 : entry false policyW800k21h21 21 21 86127 84707 5 1999 95188 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_21 : entry false policyW800k21h21 21 21 84707 83763 5 1999 95188 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_22 : entry false policyW800k21h21 21 21 83763 83134 5 1999 95188 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_24 : entry false policyW800k21h21 21 21 83134 80717 5 1999 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_25 : entry false policyW800k21h21 21 21 80717 79751 5 1999 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_26 : entry false policyW800k21h21 21 21 79751 78890 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_27 : entry false policyW800k21h21 21 21 78890 77703 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_28 : entry false policyW800k21h21 21 21 77703 76111 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_29 : entry false policyW800k21h21 21 21 76111 73990 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_30 : entry false policyW800k21h21 21 21 73990 70911 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_31 : entry false policyW800k21h21 21 21 70911 66426 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_32 : entry false policyW800k21h21 21 21 66426 60006 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_33 : entry false policyW800k21h21 21 21 60006 50046 5 1000 95188 139102 = true := by
  decide +kernel

private theorem partW800k21h21_34 : entry false policyW800k21h21 21 21 50046 32892 5 1000 95188 139102 = true := by
  decide +kernel

private theorem chainW800k21h21_35 : ChainAt false policyW800k21h21 21 21 32892 95188 139102 :=
  ChainAt.close (by decide +kernel : min 139102 (Maple.exteriorCost 32892) < 95188)

private theorem chainW800k21h21_24 : ChainAt false policyW800k21h21 21 21 83134 95188 139102 :=
  ChainAt.cons partW800k21h21_24 (ChainAt.cons partW800k21h21_25 (ChainAt.cons partW800k21h21_26 (ChainAt.cons partW800k21h21_27 (ChainAt.cons partW800k21h21_28 (ChainAt.cons partW800k21h21_29 (ChainAt.cons partW800k21h21_30 (ChainAt.cons partW800k21h21_31 (ChainAt.cons partW800k21h21_32 (ChainAt.cons partW800k21h21_33 (ChainAt.cons partW800k21h21_34 (chainW800k21h21_35)))))))))))

private theorem partW800k21h21_36 : entry false policyW800k21h21 21 21 83134 81166 5 1999 139102 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_37 : entry false policyW800k21h21 21 21 81166 79941 5 1999 139102 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_38 : entry false policyW800k21h21 21 21 79941 78969 5 1000 139102 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_39 : entry false policyW800k21h21 21 21 78969 77450 5 1000 139102 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_40 : entry false policyW800k21h21 21 21 77450 75094 5 1000 139102 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_41 : entry false policyW800k21h21 21 21 75094 71145 5 1000 139102 1000000 = true := by
  decide +kernel

private theorem partW800k21h21_42 : entry false policyW800k21h21 21 21 71145 64370 5 1000 139102 1000000 = true := by
  decide +kernel

private theorem chainW800k21h21_43 : ChainAt false policyW800k21h21 21 21 64370 139102 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 64370) < 139102)

private theorem chainW800k21h21_36 : ChainAt false policyW800k21h21 21 21 83134 139102 1000000 :=
  ChainAt.cons partW800k21h21_36 (ChainAt.cons partW800k21h21_37 (ChainAt.cons partW800k21h21_38 (ChainAt.cons partW800k21h21_39 (ChainAt.cons partW800k21h21_40 (ChainAt.cons partW800k21h21_41 (ChainAt.cons partW800k21h21_42 (chainW800k21h21_43)))))))

private theorem chainW800k21h21_23 : ChainAt false policyW800k21h21 21 21 83134 95188 1000000 :=
  ChainAt.split (mid:=139102) (chainW800k21h21_24) (chainW800k21h21_36)

private theorem chainW800k21h21_8 : ChainAt false policyW800k21h21 21 21 86127 0 1000000 :=
  ChainAt.split (mid:=95188) (ChainAt.cons partW800k21h21_9 (ChainAt.cons partW800k21h21_10 (ChainAt.cons partW800k21h21_11 (ChainAt.cons partW800k21h21_12 (chainW800k21h21_13))))) (ChainAt.cons partW800k21h21_20 (ChainAt.cons partW800k21h21_21 (ChainAt.cons partW800k21h21_22 (chainW800k21h21_23))))

private theorem coverW800k21h21 : Covers false policyW800k21h21 21 21 :=
  ChainAt.cons partW800k21h21_0 (ChainAt.cons partW800k21h21_1 (ChainAt.cons partW800k21h21_2 (ChainAt.cons partW800k21h21_3 (ChainAt.cons partW800k21h21_4 (ChainAt.cons partW800k21h21_5 (ChainAt.cons partW800k21h21_6 (ChainAt.cons partW800k21h21_7 (chainW800k21h21_8))))))))

theorem rangeW800k21h21 : Section false 800 824 21 21 :=
  section_of (p:=8908) (u:=98460) (P:=46269) coverW800k21h21 tollW800k21h21 gainW800k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
