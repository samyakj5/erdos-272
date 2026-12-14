module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 785 to 799, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW785k21h21 : Mid.Policy := ⟨785, 799, 8, 5, 9042, 98679, false⟩

private theorem gainW785k21h21 : WorstPoint.Gram.checkGain false 21 45725 785 15 = true := by
  decide +kernel

private theorem tollW785k21h21 : WorstPoint.hitToll policyW785k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW785k21h21_0 : entry false policyW785k21h21 21 21 254000 139520 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_1 : entry false policyW785k21h21 21 21 139520 120915 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_2 : entry false policyW785k21h21 21 21 120915 107818 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_3 : entry false policyW785k21h21 21 21 107818 99426 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_4 : entry false policyW785k21h21 21 21 99426 94860 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_5 : entry false policyW785k21h21 21 21 94860 92414 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_6 : entry false policyW785k21h21 21 21 92414 91235 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_7 : entry false policyW785k21h21 21 21 91235 90676 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_8 : entry false policyW785k21h21 21 21 90676 90276 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_10 : entry false policyW785k21h21 21 21 90276 85452 5 1999 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_11 : entry false policyW785k21h21 21 21 85452 83199 5 1999 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_12 : entry false policyW785k21h21 21 21 83199 80349 5 1000 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_13 : entry false policyW785k21h21 21 21 80349 74762 5 1220122 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_14 : entry false policyW785k21h21 21 21 74762 66786 5 1125624 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_15 : entry false policyW785k21h21 21 21 66786 55590 5 1039800 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_16 : entry false policyW785k21h21 21 21 55590 39676 5 945902 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_17 : entry false policyW785k21h21 21 21 39676 14335 5 799554 0 100345 = true := by
  decide +kernel

private theorem partW785k21h21_18 : entry false policyW785k21h21 21 21 14335 0 2 481716 0 100345 = true := by
  decide +kernel

private theorem chainW785k21h21_13 : ChainAt false policyW785k21h21 21 21 80349 0 100345 :=
  ChainAt.cons partW785k21h21_13 (ChainAt.cons partW785k21h21_14 (ChainAt.cons partW785k21h21_15 (ChainAt.cons partW785k21h21_16 (ChainAt.cons partW785k21h21_17 (ChainAt.endAt partW785k21h21_18)))))

private theorem partW785k21h21_19 : entry false policyW785k21h21 21 21 90276 89066 5 1999 100345 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_20 : entry false policyW785k21h21 21 21 89066 88302 5 1999 100345 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_21 : entry false policyW785k21h21 21 21 88302 87917 5 1999 100345 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_22 : entry false policyW785k21h21 21 21 87917 87673 5 1999 100345 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_24 : entry false policyW785k21h21 21 21 87673 85382 5 1999 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_25 : entry false policyW785k21h21 21 21 85382 84074 5 1000 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_26 : entry false policyW785k21h21 21 21 84074 82378 5 1000 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_27 : entry false policyW785k21h21 21 21 82378 78663 5 1293526 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_28 : entry false policyW785k21h21 21 21 78663 73213 5 1184990 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_29 : entry false policyW785k21h21 21 21 73213 65102 5 1106370 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_30 : entry false policyW785k21h21 21 21 65102 52682 5 1024744 100345 147274 = true := by
  decide +kernel

private theorem partW785k21h21_31 : entry false policyW785k21h21 21 21 52682 31297 5 920904 100345 147274 = true := by
  decide +kernel

private theorem chainW785k21h21_32 : ChainAt false policyW785k21h21 21 21 31297 100345 147274 :=
  ChainAt.close (by decide +kernel : min 147274 (Maple.exteriorCost 31297) < 100345)

private theorem partW785k21h21_33 : entry false policyW785k21h21 21 21 87673 85978 5 1999 147274 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_34 : entry false policyW785k21h21 21 21 85978 84647 5 1999 147274 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_35 : entry false policyW785k21h21 21 21 84647 83130 5 1000 147274 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_36 : entry false policyW785k21h21 21 21 83130 80915 5 1000 147274 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_37 : entry false policyW785k21h21 21 21 80915 75722 5 1234762 147274 1000000 = true := by
  decide +kernel

private theorem partW785k21h21_38 : entry false policyW785k21h21 21 21 75722 66627 5 1138524 147274 1000000 = true := by
  decide +kernel

private theorem chainW785k21h21_39 : ChainAt false policyW785k21h21 21 21 66627 147274 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 66627) < 147274)

private theorem chainW785k21h21_23 : ChainAt false policyW785k21h21 21 21 87673 100345 1000000 :=
  ChainAt.split (mid:=147274) (ChainAt.cons partW785k21h21_24 (ChainAt.cons partW785k21h21_25 (ChainAt.cons partW785k21h21_26 (ChainAt.cons partW785k21h21_27 (ChainAt.cons partW785k21h21_28 (ChainAt.cons partW785k21h21_29 (ChainAt.cons partW785k21h21_30 (ChainAt.cons partW785k21h21_31 (chainW785k21h21_32))))))))) (ChainAt.cons partW785k21h21_33 (ChainAt.cons partW785k21h21_34 (ChainAt.cons partW785k21h21_35 (ChainAt.cons partW785k21h21_36 (ChainAt.cons partW785k21h21_37 (ChainAt.cons partW785k21h21_38 (chainW785k21h21_39)))))))

private theorem chainW785k21h21_22 : ChainAt false policyW785k21h21 21 21 87917 100345 1000000 :=
  ChainAt.cons partW785k21h21_22 (chainW785k21h21_23)

private theorem chainW785k21h21_9 : ChainAt false policyW785k21h21 21 21 90276 0 1000000 :=
  ChainAt.split (mid:=100345) (ChainAt.cons partW785k21h21_10 (ChainAt.cons partW785k21h21_11 (ChainAt.cons partW785k21h21_12 (chainW785k21h21_13)))) (ChainAt.cons partW785k21h21_19 (ChainAt.cons partW785k21h21_20 (ChainAt.cons partW785k21h21_21 (chainW785k21h21_22))))

private theorem coverW785k21h21 : Covers false policyW785k21h21 21 21 :=
  ChainAt.cons partW785k21h21_0 (ChainAt.cons partW785k21h21_1 (ChainAt.cons partW785k21h21_2 (ChainAt.cons partW785k21h21_3 (ChainAt.cons partW785k21h21_4 (ChainAt.cons partW785k21h21_5 (ChainAt.cons partW785k21h21_6 (ChainAt.cons partW785k21h21_7 (ChainAt.cons partW785k21h21_8 (chainW785k21h21_9)))))))))

theorem rangeW785k21h21 : Section false 785 799 21 21 :=
  section_of (p:=9042) (u:=98679) (P:=45725) coverW785k21h21 tollW785k21h21 gainW785k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
