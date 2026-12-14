module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 661 to 689, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS661k17h17 : Mid.Policy := ⟨661, 689, 7, 4, 9655, 99638, false⟩

private theorem gainextraS661k17h17 : WorstPoint.Gram.checkGain true 17 42788 661 29 = true := by
  decide +kernel

private theorem tollextraS661k17h17 : WorstPoint.hitToll policyextraS661k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS661k17h17_0 : entry true policyextraS661k17h17 17 17 254000 145889 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_1 : entry true policyextraS661k17h17 17 17 145889 122641 4 1531019 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_2 : entry true policyextraS661k17h17 17 17 122641 105485 4 1404007 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_3 : entry true policyextraS661k17h17 17 17 105485 92988 4 1302341 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_4 : entry true policyextraS661k17h17 17 17 92988 84977 4 1222959 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_5 : entry true policyextraS661k17h17 17 17 84977 80166 5 1169235 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_6 : entry true policyextraS661k17h17 17 17 80166 76551 5 1135747 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_7 : entry true policyextraS661k17h17 17 17 76551 73618 5 1109917 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_8 : entry true policyextraS661k17h17 17 17 73618 71419 5 1088507 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_9 : entry true policyextraS661k17h17 17 17 71419 69584 5 1072175 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_10 : entry true policyextraS661k17h17 17 17 69584 68133 5 1058353 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_11 : entry true policyextraS661k17h17 17 17 68133 67091 5 1047293 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_12 : entry true policyextraS661k17h17 17 17 67091 66322 5 1039279 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_13 : entry true policyextraS661k17h17 17 17 66322 65471 5 1033325 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_14 : entry true policyextraS661k17h17 17 17 65471 64787 5 1026695 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_15 : entry true policyextraS661k17h17 17 17 64787 64294 5 1021333 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_16 : entry true policyextraS661k17h17 17 17 64294 63912 5 1017453 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_17 : entry true policyextraS661k17h17 17 17 63912 63629 5 1014435 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_19 : entry true policyextraS661k17h17 17 17 63629 59500 5 1012193 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_20 : entry true policyextraS661k17h17 17 17 59500 56777 5 978907 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_21 : entry true policyextraS661k17h17 17 17 56777 55018 5 956319 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_22 : entry true policyextraS661k17h17 17 17 55018 52661 4 941438 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_23 : entry true policyextraS661k17h17 17 17 52661 48435 4 921120 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_24 : entry true policyextraS661k17h17 17 17 48435 40828 4 883520 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_25 : entry true policyextraS661k17h17 17 17 40828 26835 4 811438 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_26 : entry true policyextraS661k17h17 17 17 26835 173 4 658456 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_27 : entry true policyextraS661k17h17 17 17 173 0 2 55812 0 68293 = true := by
  decide +kernel

private theorem partextraS661k17h17_28 : entry true policyextraS661k17h17 17 17 63629 58319 5 840057 68293 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_29 : entry true policyextraS661k17h17 17 17 58319 53493 5 776511 68293 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_30 : entry true policyextraS661k17h17 17 17 53493 47280 4 712674 68293 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_31 : entry true policyextraS661k17h17 17 17 47280 34999 4 618108 68293 1000000 = true := by
  decide +kernel

private theorem partextraS661k17h17_32 : entry true policyextraS661k17h17 17 17 34999 8634 4 319498 68293 1000000 = true := by
  decide +kernel

private theorem chainextraS661k17h17_33 : ChainAt true policyextraS661k17h17 17 17 8634 68293 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 8634) < 68293)

private theorem chainextraS661k17h17_18 : ChainAt true policyextraS661k17h17 17 17 63629 0 1000000 :=
  ChainAt.split (mid:=68293) (ChainAt.cons partextraS661k17h17_19 (ChainAt.cons partextraS661k17h17_20 (ChainAt.cons partextraS661k17h17_21 (ChainAt.cons partextraS661k17h17_22 (ChainAt.cons partextraS661k17h17_23 (ChainAt.cons partextraS661k17h17_24 (ChainAt.cons partextraS661k17h17_25 (ChainAt.cons partextraS661k17h17_26 (ChainAt.endAt partextraS661k17h17_27))))))))) (ChainAt.cons partextraS661k17h17_28 (ChainAt.cons partextraS661k17h17_29 (ChainAt.cons partextraS661k17h17_30 (ChainAt.cons partextraS661k17h17_31 (ChainAt.cons partextraS661k17h17_32 (chainextraS661k17h17_33))))))

private theorem chainextraS661k17h17_13 : ChainAt true policyextraS661k17h17 17 17 66322 0 1000000 :=
  ChainAt.cons partextraS661k17h17_13 (ChainAt.cons partextraS661k17h17_14 (ChainAt.cons partextraS661k17h17_15 (ChainAt.cons partextraS661k17h17_16 (ChainAt.cons partextraS661k17h17_17 (chainextraS661k17h17_18)))))

private theorem coverextraS661k17h17 : Covers true policyextraS661k17h17 17 17 :=
  ChainAt.cons partextraS661k17h17_0 (ChainAt.cons partextraS661k17h17_1 (ChainAt.cons partextraS661k17h17_2 (ChainAt.cons partextraS661k17h17_3 (ChainAt.cons partextraS661k17h17_4 (ChainAt.cons partextraS661k17h17_5 (ChainAt.cons partextraS661k17h17_6 (ChainAt.cons partextraS661k17h17_7 (ChainAt.cons partextraS661k17h17_8 (ChainAt.cons partextraS661k17h17_9 (ChainAt.cons partextraS661k17h17_10 (ChainAt.cons partextraS661k17h17_11 (ChainAt.cons partextraS661k17h17_12 (chainextraS661k17h17_13)))))))))))))

theorem rangeextraS661k17h17 : Section true 661 689 17 17 :=
  section_of (p:=9655) (u:=99638) (P:=42788) coverextraS661k17h17 tollextraS661k17h17 gainextraS661k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
