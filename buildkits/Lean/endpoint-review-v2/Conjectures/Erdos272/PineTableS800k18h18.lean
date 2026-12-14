module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k18h18 : Mid.Policy := ⟨800, 849, 3, 2, 8458, 98230, false⟩

private theorem gainS800k18h18 : WorstPoint.Gram.checkGain true 18 46736 800 50 = true := by
  decide +kernel

private theorem tollS800k18h18 : WorstPoint.hitToll policyS800k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k18h18_0 : entry true policyS800k18h18 18 18 254000 127079 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_1 : entry true policyS800k18h18 18 18 127079 103051 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_2 : entry true policyS800k18h18 18 18 103051 81968 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_3 : entry true policyS800k18h18 18 18 81968 69580 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_4 : entry true policyS800k18h18 18 18 69580 61606 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_5 : entry true policyS800k18h18 18 18 61606 56233 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_6 : entry true policyS800k18h18 18 18 56233 52815 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_7 : entry true policyS800k18h18 18 18 52815 50499 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_8 : entry true policyS800k18h18 18 18 50499 49031 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_9 : entry true policyS800k18h18 18 18 49031 48013 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_10 : entry true policyS800k18h18 18 18 48013 47342 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_12 : entry true policyS800k18h18 18 18 47342 44236 5 1999 0 49825 = true := by
  decide +kernel

private theorem partS800k18h18_13 : entry true policyS800k18h18 18 18 44236 42460 5 1999 0 49825 = true := by
  decide +kernel

private theorem partS800k18h18_14 : entry true policyS800k18h18 18 18 42460 41490 5 1999 0 49825 = true := by
  decide +kernel

private theorem partS800k18h18_15 : entry true policyS800k18h18 18 18 41490 40957 5 1999 0 49825 = true := by
  decide +kernel

private theorem partS800k18h18_17 : entry true policyS800k18h18 18 18 40957 39350 5 1999 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_18 : entry true policyS800k18h18 18 18 39350 38133 4 1000 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_19 : entry true policyS800k18h18 18 18 38133 35922 4 1000 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_20 : entry true policyS800k18h18 18 18 35922 31747 4 1000 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_21 : entry true policyS800k18h18 18 18 31747 23582 4 1000 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_22 : entry true policyS800k18h18 18 18 23582 5891 4 1000 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_23 : entry true policyS800k18h18 18 18 5891 0 2 1000 0 24912 = true := by
  decide +kernel

private theorem partS800k18h18_24 : entry true policyS800k18h18 18 18 40957 40029 5 1999 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_25 : entry true policyS800k18h18 18 18 40029 39350 5 1999 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_26 : entry true policyS800k18h18 18 18 39350 38783 4 1000 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_27 : entry true policyS800k18h18 18 18 38783 37769 4 1000 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_28 : entry true policyS800k18h18 18 18 37769 35857 4 1000 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_29 : entry true policyS800k18h18 18 18 35857 32257 4 1000 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_30 : entry true policyS800k18h18 18 18 32257 25219 4 1000 24912 49825 = true := by
  decide +kernel

private theorem partS800k18h18_31 : entry true policyS800k18h18 18 18 25219 10363 4 1000 24912 49825 = true := by
  decide +kernel

private theorem chainS800k18h18_32 : ChainAt true policyS800k18h18 18 18 10363 24912 49825 :=
  ChainAt.close (by decide +kernel : min 49825 (Maple.exteriorCost 10363) < 24912)

private theorem chainS800k18h18_16 : ChainAt true policyS800k18h18 18 18 40957 0 49825 :=
  ChainAt.split (mid:=24912) (ChainAt.cons partS800k18h18_17 (ChainAt.cons partS800k18h18_18 (ChainAt.cons partS800k18h18_19 (ChainAt.cons partS800k18h18_20 (ChainAt.cons partS800k18h18_21 (ChainAt.cons partS800k18h18_22 (ChainAt.endAt partS800k18h18_23))))))) (ChainAt.cons partS800k18h18_24 (ChainAt.cons partS800k18h18_25 (ChainAt.cons partS800k18h18_26 (ChainAt.cons partS800k18h18_27 (ChainAt.cons partS800k18h18_28 (ChainAt.cons partS800k18h18_29 (ChainAt.cons partS800k18h18_30 (ChainAt.cons partS800k18h18_31 (chainS800k18h18_32)))))))))

private theorem chainS800k18h18_13 : ChainAt true policyS800k18h18 18 18 44236 0 49825 :=
  ChainAt.cons partS800k18h18_13 (ChainAt.cons partS800k18h18_14 (ChainAt.cons partS800k18h18_15 (chainS800k18h18_16)))

private theorem partS800k18h18_33 : entry true policyS800k18h18 18 18 47342 45401 5 1999 49825 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_34 : entry true policyS800k18h18 18 18 45401 43918 5 1999 49825 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_35 : entry true policyS800k18h18 18 18 43918 42745 5 1999 49825 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_36 : entry true policyS800k18h18 18 18 42745 41904 5 1999 49825 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_37 : entry true policyS800k18h18 18 18 41904 41269 5 1999 49825 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_38 : entry true policyS800k18h18 18 18 41269 40768 5 1999 49825 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_40 : entry true policyS800k18h18 18 18 40768 39402 5 1999 49825 67494 = true := by
  decide +kernel

private theorem partS800k18h18_41 : entry true policyS800k18h18 18 18 39402 38297 5 1999 49825 67494 = true := by
  decide +kernel

private theorem partS800k18h18_42 : entry true policyS800k18h18 18 18 38297 36440 5 1000 49825 67494 = true := by
  decide +kernel

private theorem partS800k18h18_43 : entry true policyS800k18h18 18 18 36440 32885 5 1000 49825 67494 = true := by
  decide +kernel

private theorem partS800k18h18_44 : entry true policyS800k18h18 18 18 32885 25748 5 1000 49825 67494 = true := by
  decide +kernel

private theorem partS800k18h18_45 : entry true policyS800k18h18 18 18 25748 9532 4 1000 49825 67494 = true := by
  decide +kernel

private theorem chainS800k18h18_46 : ChainAt true policyS800k18h18 18 18 9532 49825 67494 :=
  ChainAt.close (by decide +kernel : min 67494 (Maple.exteriorCost 9532) < 49825)

private theorem partS800k18h18_47 : entry true policyS800k18h18 18 18 40768 38142 5 1999 67494 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_48 : entry true policyS800k18h18 18 18 38142 34347 5 1000 67494 1000000 = true := by
  decide +kernel

private theorem partS800k18h18_49 : entry true policyS800k18h18 18 18 34347 26045 5 1000 67494 1000000 = true := by
  decide +kernel

private theorem chainS800k18h18_50 : ChainAt true policyS800k18h18 18 18 26045 67494 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 26045) < 67494)

private theorem chainS800k18h18_39 : ChainAt true policyS800k18h18 18 18 40768 49825 1000000 :=
  ChainAt.split (mid:=67494) (ChainAt.cons partS800k18h18_40 (ChainAt.cons partS800k18h18_41 (ChainAt.cons partS800k18h18_42 (ChainAt.cons partS800k18h18_43 (ChainAt.cons partS800k18h18_44 (ChainAt.cons partS800k18h18_45 (chainS800k18h18_46))))))) (ChainAt.cons partS800k18h18_47 (ChainAt.cons partS800k18h18_48 (ChainAt.cons partS800k18h18_49 (chainS800k18h18_50))))

private theorem chainS800k18h18_34 : ChainAt true policyS800k18h18 18 18 45401 49825 1000000 :=
  ChainAt.cons partS800k18h18_34 (ChainAt.cons partS800k18h18_35 (ChainAt.cons partS800k18h18_36 (ChainAt.cons partS800k18h18_37 (ChainAt.cons partS800k18h18_38 (chainS800k18h18_39)))))

private theorem chainS800k18h18_11 : ChainAt true policyS800k18h18 18 18 47342 0 1000000 :=
  ChainAt.split (mid:=49825) (ChainAt.cons partS800k18h18_12 (chainS800k18h18_13)) (ChainAt.cons partS800k18h18_33 (chainS800k18h18_34))

private theorem coverS800k18h18 : Covers true policyS800k18h18 18 18 :=
  ChainAt.cons partS800k18h18_0 (ChainAt.cons partS800k18h18_1 (ChainAt.cons partS800k18h18_2 (ChainAt.cons partS800k18h18_3 (ChainAt.cons partS800k18h18_4 (ChainAt.cons partS800k18h18_5 (ChainAt.cons partS800k18h18_6 (ChainAt.cons partS800k18h18_7 (ChainAt.cons partS800k18h18_8 (ChainAt.cons partS800k18h18_9 (ChainAt.cons partS800k18h18_10 (chainS800k18h18_11)))))))))))

theorem rangeS800k18h18 : Section true 800 849 18 18 :=
  section_of (p:=8458) (u:=98230) (P:=46736) coverS800k18h18 tollS800k18h18 gainS800k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
