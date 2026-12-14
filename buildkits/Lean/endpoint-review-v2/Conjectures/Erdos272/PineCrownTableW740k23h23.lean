module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k23h23 : Mid.Policy := ⟨740, 799, 8, 5, 10263, 99441, false⟩

private theorem gainW740k23h23 : WorstPoint.Gram.checkGain false 23 48158 740 60 = true := by
  decide +kernel

private theorem tollW740k23h23 : WorstPoint.hitToll policyW740k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k23h23_0 : entry false policyW740k23h23 23 23 254000 165633 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_1 : entry false policyW740k23h23 23 23 165633 155915 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_2 : entry false policyW740k23h23 23 23 155915 152187 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_3 : entry false policyW740k23h23 23 23 152187 150639 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_4 : entry false policyW740k23h23 23 23 150639 150125 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_5 : entry false policyW740k23h23 23 23 150125 149873 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_7 : entry false policyW740k23h23 23 23 149873 140707 6 1999 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_8 : entry false policyW740k23h23 23 23 140707 137292 6 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_9 : entry false policyW740k23h23 23 23 137292 134202 6 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_10 : entry false policyW740k23h23 23 23 134202 131348 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_11 : entry false policyW740k23h23 23 23 131348 128436 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_12 : entry false policyW740k23h23 23 23 128436 125586 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_13 : entry false policyW740k23h23 23 23 125586 122836 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_14 : entry false policyW740k23h23 23 23 122836 115438 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_15 : entry false policyW740k23h23 23 23 115438 105689 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_16 : entry false policyW740k23h23 23 23 105689 94381 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_17 : entry false policyW740k23h23 23 23 94381 81271 5 1000 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_18 : entry false policyW740k23h23 23 23 81271 63676 5 1245248 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_19 : entry false policyW740k23h23 23 23 63676 39713 5 1012550 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_20 : entry false policyW740k23h23 23 23 39713 4482 5 799926 0 183572 = true := by
  decide +kernel

private theorem partW740k23h23_21 : entry false policyW740k23h23 23 23 4482 0 2 270592 0 183572 = true := by
  decide +kernel

private theorem chainW740k23h23_13 : ChainAt false policyW740k23h23 23 23 125586 0 183572 :=
  ChainAt.cons partW740k23h23_13 (ChainAt.cons partW740k23h23_14 (ChainAt.cons partW740k23h23_15 (ChainAt.cons partW740k23h23_16 (ChainAt.cons partW740k23h23_17 (ChainAt.cons partW740k23h23_18 (ChainAt.cons partW740k23h23_19 (ChainAt.cons partW740k23h23_20 (ChainAt.endAt partW740k23h23_21))))))))

private theorem partW740k23h23_22 : entry false policyW740k23h23 23 23 149873 144228 6 1999 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_23 : entry false policyW740k23h23 23 23 144228 141179 6 1999 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_24 : entry false policyW740k23h23 23 23 141179 138375 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_25 : entry false policyW740k23h23 23 23 138375 135032 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_26 : entry false policyW740k23h23 23 23 135032 131049 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_27 : entry false policyW740k23h23 23 23 131049 126056 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_28 : entry false policyW740k23h23 23 23 126056 120149 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_29 : entry false policyW740k23h23 23 23 120149 112816 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_30 : entry false policyW740k23h23 23 23 112816 103295 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_31 : entry false policyW740k23h23 23 23 103295 91067 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem partW740k23h23_32 : entry false policyW740k23h23 23 23 91067 73843 5 1000 183572 1000000 = true := by
  decide +kernel

private theorem chainW740k23h23_33 : ChainAt false policyW740k23h23 23 23 73843 183572 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73843) < 183572)

private theorem chainW740k23h23_28 : ChainAt false policyW740k23h23 23 23 126056 183572 1000000 :=
  ChainAt.cons partW740k23h23_28 (ChainAt.cons partW740k23h23_29 (ChainAt.cons partW740k23h23_30 (ChainAt.cons partW740k23h23_31 (ChainAt.cons partW740k23h23_32 (chainW740k23h23_33)))))

private theorem chainW740k23h23_6 : ChainAt false policyW740k23h23 23 23 149873 0 1000000 :=
  ChainAt.split (mid:=183572) (ChainAt.cons partW740k23h23_7 (ChainAt.cons partW740k23h23_8 (ChainAt.cons partW740k23h23_9 (ChainAt.cons partW740k23h23_10 (ChainAt.cons partW740k23h23_11 (ChainAt.cons partW740k23h23_12 (chainW740k23h23_13))))))) (ChainAt.cons partW740k23h23_22 (ChainAt.cons partW740k23h23_23 (ChainAt.cons partW740k23h23_24 (ChainAt.cons partW740k23h23_25 (ChainAt.cons partW740k23h23_26 (ChainAt.cons partW740k23h23_27 (chainW740k23h23_28)))))))

private theorem coverW740k23h23 : Covers false policyW740k23h23 23 23 :=
  ChainAt.cons partW740k23h23_0 (ChainAt.cons partW740k23h23_1 (ChainAt.cons partW740k23h23_2 (ChainAt.cons partW740k23h23_3 (ChainAt.cons partW740k23h23_4 (ChainAt.cons partW740k23h23_5 (chainW740k23h23_6))))))

theorem rangeW740k23h23 : Section false 740 799 23 23 :=
  section_of (p:=10263) (u:=99441) (P:=48158) coverW740k23h23 tollW740k23h23 gainW740k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
