module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k16h16 : Mid.Policy := ⟨800, 849, 3, 2, 7528, 94924, false⟩

private theorem gainW800k16h16 : WorstPoint.Gram.checkGain false 16 35509 800 50 = true := by
  decide +kernel

private theorem tollW800k16h16 : WorstPoint.hitToll policyW800k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k16h16_0 : entry false policyW800k16h16 16 16 254000 123425 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_1 : entry false policyW800k16h16 16 16 123425 91810 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_2 : entry false policyW800k16h16 16 16 91810 71494 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_3 : entry false policyW800k16h16 16 16 71494 57886 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_4 : entry false policyW800k16h16 16 16 57886 48758 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_5 : entry false policyW800k16h16 16 16 48758 42398 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_6 : entry false policyW800k16h16 16 16 42398 38018 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_7 : entry false policyW800k16h16 16 16 38018 35032 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_8 : entry false policyW800k16h16 16 16 35032 32884 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_9 : entry false policyW800k16h16 16 16 32884 31455 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_10 : entry false policyW800k16h16 16 16 31455 30406 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_11 : entry false policyW800k16h16 16 16 30406 29630 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_12 : entry false policyW800k16h16 16 16 29630 29096 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_14 : entry false policyW800k16h16 16 16 29096 26918 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_15 : entry false policyW800k16h16 16 16 26918 25642 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_16 : entry false policyW800k16h16 16 16 25642 24333 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_17 : entry false policyW800k16h16 16 16 24333 23030 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_18 : entry false policyW800k16h16 16 16 23030 21623 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_19 : entry false policyW800k16h16 16 16 21623 20744 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_20 : entry false policyW800k16h16 16 16 20744 19599 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_21 : entry false policyW800k16h16 16 16 19599 18214 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_22 : entry false policyW800k16h16 16 16 18214 16681 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_23 : entry false policyW800k16h16 16 16 16681 15633 4 1999 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_24 : entry false policyW800k16h16 16 16 15633 12244 4 1000 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_25 : entry false policyW800k16h16 16 16 12244 580 4 1000 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_26 : entry false policyW800k16h16 16 16 580 0 2 1000 0 29996 = true := by
  decide +kernel

private theorem partW800k16h16_27 : entry false policyW800k16h16 16 16 29096 27557 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_28 : entry false policyW800k16h16 16 16 27557 26357 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_29 : entry false policyW800k16h16 16 16 26357 25496 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_30 : entry false policyW800k16h16 16 16 25496 24231 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_31 : entry false policyW800k16h16 16 16 24231 22675 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_32 : entry false policyW800k16h16 16 16 22675 20768 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_33 : entry false policyW800k16h16 16 16 20768 19232 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_34 : entry false policyW800k16h16 16 16 19232 16747 4 1999 29996 1000000 = true := by
  decide +kernel

private theorem partW800k16h16_35 : entry false policyW800k16h16 16 16 16747 12480 5 1999 29996 1000000 = true := by
  decide +kernel

private theorem chainW800k16h16_36 : ChainAt false policyW800k16h16 16 16 12480 29996 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 12480) < 29996)

private theorem chainW800k16h16_13 : ChainAt false policyW800k16h16 16 16 29096 0 1000000 :=
  ChainAt.split (mid:=29996) (ChainAt.cons partW800k16h16_14 (ChainAt.cons partW800k16h16_15 (ChainAt.cons partW800k16h16_16 (ChainAt.cons partW800k16h16_17 (ChainAt.cons partW800k16h16_18 (ChainAt.cons partW800k16h16_19 (ChainAt.cons partW800k16h16_20 (ChainAt.cons partW800k16h16_21 (ChainAt.cons partW800k16h16_22 (ChainAt.cons partW800k16h16_23 (ChainAt.cons partW800k16h16_24 (ChainAt.cons partW800k16h16_25 (ChainAt.endAt partW800k16h16_26))))))))))))) (ChainAt.cons partW800k16h16_27 (ChainAt.cons partW800k16h16_28 (ChainAt.cons partW800k16h16_29 (ChainAt.cons partW800k16h16_30 (ChainAt.cons partW800k16h16_31 (ChainAt.cons partW800k16h16_32 (ChainAt.cons partW800k16h16_33 (ChainAt.cons partW800k16h16_34 (ChainAt.cons partW800k16h16_35 (chainW800k16h16_36))))))))))

private theorem coverW800k16h16 : Covers false policyW800k16h16 16 16 :=
  ChainAt.cons partW800k16h16_0 (ChainAt.cons partW800k16h16_1 (ChainAt.cons partW800k16h16_2 (ChainAt.cons partW800k16h16_3 (ChainAt.cons partW800k16h16_4 (ChainAt.cons partW800k16h16_5 (ChainAt.cons partW800k16h16_6 (ChainAt.cons partW800k16h16_7 (ChainAt.cons partW800k16h16_8 (ChainAt.cons partW800k16h16_9 (ChainAt.cons partW800k16h16_10 (ChainAt.cons partW800k16h16_11 (ChainAt.cons partW800k16h16_12 (chainW800k16h16_13)))))))))))))

theorem rangeW800k16h16 : Section false 800 849 16 16 :=
  section_of (p:=7528) (u:=94924) (P:=35509) coverW800k16h16 tollW800k16h16 gainW800k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
