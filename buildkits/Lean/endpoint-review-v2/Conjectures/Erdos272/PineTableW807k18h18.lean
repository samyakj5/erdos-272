module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 807 to 812, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW807k18h18 : Mid.Policy := ⟨807, 812, 3, 2, 7821, 96892, false⟩

private theorem gainW807k18h18 : WorstPoint.Gram.checkGain false 18 40579 807 6 = true := by
  decide +kernel

private theorem tollW807k18h18 : WorstPoint.hitToll policyW807k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW807k18h18_0 : entry false policyW807k18h18 18 18 254000 123976 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_1 : entry false policyW807k18h18 18 18 123976 94540 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_2 : entry false policyW807k18h18 18 18 94540 75048 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_3 : entry false policyW807k18h18 18 18 75048 64588 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_4 : entry false policyW807k18h18 18 18 64588 57805 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_5 : entry false policyW807k18h18 18 18 57805 52956 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_6 : entry false policyW807k18h18 18 18 52956 49579 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_7 : entry false policyW807k18h18 18 18 49579 47151 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_8 : entry false policyW807k18h18 18 18 47151 45372 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_9 : entry false policyW807k18h18 18 18 45372 44190 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_10 : entry false policyW807k18h18 18 18 44190 43283 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_11 : entry false policyW807k18h18 18 18 43283 42664 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_13 : entry false policyW807k18h18 18 18 42664 39783 5 1999 0 44659 = true := by
  decide +kernel

private theorem partW807k18h18_14 : entry false policyW807k18h18 18 18 39783 38097 5 1999 0 44659 = true := by
  decide +kernel

private theorem partW807k18h18_15 : entry false policyW807k18h18 18 18 38097 37065 5 1999 0 44659 = true := by
  decide +kernel

private theorem partW807k18h18_16 : entry false policyW807k18h18 18 18 37065 36338 5 1999 0 44659 = true := by
  decide +kernel

private theorem partW807k18h18_18 : entry false policyW807k18h18 18 18 36338 34660 5 1999 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_19 : entry false policyW807k18h18 18 18 34660 33643 5 1999 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_20 : entry false policyW807k18h18 18 18 33643 33009 4 1000 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_21 : entry false policyW807k18h18 18 18 33009 31696 4 1000 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_22 : entry false policyW807k18h18 18 18 31696 28894 4 1000 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_23 : entry false policyW807k18h18 18 18 28894 23132 4 1000 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_24 : entry false policyW807k18h18 18 18 23132 9539 4 1000 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_25 : entry false policyW807k18h18 18 18 9539 0 2 1000 0 22329 = true := by
  decide +kernel

private theorem partW807k18h18_26 : entry false policyW807k18h18 18 18 36338 35146 5 1999 22329 44659 = true := by
  decide +kernel

private theorem partW807k18h18_27 : entry false policyW807k18h18 18 18 35146 34402 5 1999 22329 44659 = true := by
  decide +kernel

private theorem partW807k18h18_28 : entry false policyW807k18h18 18 18 34402 33947 5 1999 22329 44659 = true := by
  decide +kernel

private theorem partW807k18h18_30 : entry false policyW807k18h18 18 18 33947 33053 5 1999 22329 33494 = true := by
  decide +kernel

private theorem partW807k18h18_31 : entry false policyW807k18h18 18 18 33053 31797 4 1000 22329 33494 = true := by
  decide +kernel

private theorem partW807k18h18_32 : entry false policyW807k18h18 18 18 31797 29131 4 1000 22329 33494 = true := by
  decide +kernel

private theorem partW807k18h18_33 : entry false policyW807k18h18 18 18 29131 23590 4 1000 22329 33494 = true := by
  decide +kernel

private theorem partW807k18h18_34 : entry false policyW807k18h18 18 18 23590 11058 4 1000 22329 33494 = true := by
  decide +kernel

private theorem partW807k18h18_35 : entry false policyW807k18h18 18 18 11058 0 2 1000 22329 33494 = true := by
  decide +kernel

private theorem partW807k18h18_36 : entry false policyW807k18h18 18 18 33947 32974 5 1999 33494 44659 = true := by
  decide +kernel

private theorem partW807k18h18_37 : entry false policyW807k18h18 18 18 32974 31731 4 1000 33494 44659 = true := by
  decide +kernel

private theorem partW807k18h18_38 : entry false policyW807k18h18 18 18 31731 29054 4 1000 33494 44659 = true := by
  decide +kernel

private theorem partW807k18h18_39 : entry false policyW807k18h18 18 18 29054 23409 4 1000 33494 44659 = true := by
  decide +kernel

private theorem partW807k18h18_40 : entry false policyW807k18h18 18 18 23409 9800 4 1000 33494 44659 = true := by
  decide +kernel

private theorem chainW807k18h18_41 : ChainAt false policyW807k18h18 18 18 9800 33494 44659 :=
  ChainAt.close (by decide +kernel : min 44659 (Maple.exteriorCost 9800) < 33494)

private theorem chainW807k18h18_29 : ChainAt false policyW807k18h18 18 18 33947 22329 44659 :=
  ChainAt.split (mid:=33494) (ChainAt.cons partW807k18h18_30 (ChainAt.cons partW807k18h18_31 (ChainAt.cons partW807k18h18_32 (ChainAt.cons partW807k18h18_33 (ChainAt.cons partW807k18h18_34 (ChainAt.endAt partW807k18h18_35)))))) (ChainAt.cons partW807k18h18_36 (ChainAt.cons partW807k18h18_37 (ChainAt.cons partW807k18h18_38 (ChainAt.cons partW807k18h18_39 (ChainAt.cons partW807k18h18_40 (chainW807k18h18_41))))))

private theorem chainW807k18h18_17 : ChainAt false policyW807k18h18 18 18 36338 0 44659 :=
  ChainAt.split (mid:=22329) (ChainAt.cons partW807k18h18_18 (ChainAt.cons partW807k18h18_19 (ChainAt.cons partW807k18h18_20 (ChainAt.cons partW807k18h18_21 (ChainAt.cons partW807k18h18_22 (ChainAt.cons partW807k18h18_23 (ChainAt.cons partW807k18h18_24 (ChainAt.endAt partW807k18h18_25)))))))) (ChainAt.cons partW807k18h18_26 (ChainAt.cons partW807k18h18_27 (ChainAt.cons partW807k18h18_28 (chainW807k18h18_29))))

private theorem chainW807k18h18_13 : ChainAt false policyW807k18h18 18 18 42664 0 44659 :=
  ChainAt.cons partW807k18h18_13 (ChainAt.cons partW807k18h18_14 (ChainAt.cons partW807k18h18_15 (ChainAt.cons partW807k18h18_16 (chainW807k18h18_17))))

private theorem partW807k18h18_42 : entry false policyW807k18h18 18 18 42664 40663 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_43 : entry false policyW807k18h18 18 18 40663 39002 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_44 : entry false policyW807k18h18 18 18 39002 37715 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_45 : entry false policyW807k18h18 18 18 37715 36610 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_46 : entry false policyW807k18h18 18 18 36610 35554 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_47 : entry false policyW807k18h18 18 18 35554 34644 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_48 : entry false policyW807k18h18 18 18 34644 33876 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_49 : entry false policyW807k18h18 18 18 33876 33252 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_50 : entry false policyW807k18h18 18 18 33252 32590 5 1999 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_51 : entry false policyW807k18h18 18 18 32590 31222 4 1000 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_52 : entry false policyW807k18h18 18 18 31222 28113 4 1000 44659 1000000 = true := by
  decide +kernel

private theorem partW807k18h18_53 : entry false policyW807k18h18 18 18 28113 21051 4 1000 44659 1000000 = true := by
  decide +kernel

private theorem chainW807k18h18_54 : ChainAt false policyW807k18h18 18 18 21051 44659 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 21051) < 44659)

private theorem chainW807k18h18_42 : ChainAt false policyW807k18h18 18 18 42664 44659 1000000 :=
  ChainAt.cons partW807k18h18_42 (ChainAt.cons partW807k18h18_43 (ChainAt.cons partW807k18h18_44 (ChainAt.cons partW807k18h18_45 (ChainAt.cons partW807k18h18_46 (ChainAt.cons partW807k18h18_47 (ChainAt.cons partW807k18h18_48 (ChainAt.cons partW807k18h18_49 (ChainAt.cons partW807k18h18_50 (ChainAt.cons partW807k18h18_51 (ChainAt.cons partW807k18h18_52 (ChainAt.cons partW807k18h18_53 (chainW807k18h18_54))))))))))))

private theorem chainW807k18h18_12 : ChainAt false policyW807k18h18 18 18 42664 0 1000000 :=
  ChainAt.split (mid:=44659) (chainW807k18h18_13) (chainW807k18h18_42)

private theorem coverW807k18h18 : Covers false policyW807k18h18 18 18 :=
  ChainAt.cons partW807k18h18_0 (ChainAt.cons partW807k18h18_1 (ChainAt.cons partW807k18h18_2 (ChainAt.cons partW807k18h18_3 (ChainAt.cons partW807k18h18_4 (ChainAt.cons partW807k18h18_5 (ChainAt.cons partW807k18h18_6 (ChainAt.cons partW807k18h18_7 (ChainAt.cons partW807k18h18_8 (ChainAt.cons partW807k18h18_9 (ChainAt.cons partW807k18h18_10 (ChainAt.cons partW807k18h18_11 (chainW807k18h18_12))))))))))))

theorem rangeW807k18h18 : Section false 807 812 18 18 :=
  section_of (p:=7821) (u:=96892) (P:=40579) coverW807k18h18 tollW807k18h18 gainW807k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
