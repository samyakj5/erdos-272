module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 661 to 689, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS661k16h16 : Mid.Policy := ⟨661, 689, 7, 4, 9436, 98619, false⟩

private theorem gainextraS661k16h16 : WorstPoint.Gram.checkGain true 16 39979 661 29 = true := by
  decide +kernel

private theorem tollextraS661k16h16 : WorstPoint.hitToll policyextraS661k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS661k16h16_0 : entry true policyextraS661k16h16 16 16 254000 142656 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_1 : entry true policyextraS661k16h16 16 16 142656 116830 4 1513995 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_2 : entry true policyextraS661k16h16 16 16 116830 95493 4 1370419 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_3 : entry true policyextraS661k16h16 16 16 95493 80604 4 1239279 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_4 : entry true policyextraS661k16h16 16 16 80604 70615 4 1138835 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_5 : entry true policyextraS661k16h16 16 16 70615 63848 4 1066141 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_6 : entry true policyextraS661k16h16 16 16 63848 59322 4 1013929 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_7 : entry true policyextraS661k16h16 16 16 59322 56282 4 977447 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_8 : entry true policyextraS661k16h16 16 16 56282 54334 4 952155 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_9 : entry true policyextraS661k16h16 16 16 54334 52895 4 935589 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_10 : entry true policyextraS661k16h16 16 16 52895 51998 4 923159 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_11 : entry true policyextraS661k16h16 16 16 51998 51357 4 915325 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_12 : entry true policyextraS661k16h16 16 16 51357 50969 4 909685 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_13 : entry true policyextraS661k16h16 16 16 50969 50726 4 906255 0 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_15 : entry true policyextraS661k16h16 16 16 50726 47593 4 904099 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_16 : entry true policyextraS661k16h16 16 16 47593 45315 5 875835 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_17 : entry true policyextraS661k16h16 16 16 45315 43523 5 854695 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_18 : entry true policyextraS661k16h16 16 16 43523 42103 5 837689 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_19 : entry true policyextraS661k16h16 16 16 42103 40199 4 823962 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_20 : entry true policyextraS661k16h16 16 16 40199 36329 4 805188 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_21 : entry true policyextraS661k16h16 16 16 36329 28465 4 765608 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_22 : entry true policyextraS661k16h16 16 16 28465 11982 4 678064 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_23 : entry true policyextraS661k16h16 16 16 11982 0 2 441050 0 53599 = true := by
  decide +kernel

private theorem partextraS661k16h16_24 : entry true policyextraS661k16h16 16 16 50726 45578 5 738345 53599 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_25 : entry true policyextraS661k16h16 16 16 45578 39975 5 668923 53599 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_26 : entry true policyextraS661k16h16 16 16 39975 29416 4 581886 53599 1000000 = true := by
  decide +kernel

private theorem partextraS661k16h16_27 : entry true policyextraS661k16h16 16 16 29416 4213 4 341386 53599 1000000 = true := by
  decide +kernel

private theorem chainextraS661k16h16_28 : ChainAt true policyextraS661k16h16 16 16 4213 53599 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 4213) < 53599)

private theorem chainextraS661k16h16_14 : ChainAt true policyextraS661k16h16 16 16 50726 0 1000000 :=
  ChainAt.split (mid:=53599) (ChainAt.cons partextraS661k16h16_15 (ChainAt.cons partextraS661k16h16_16 (ChainAt.cons partextraS661k16h16_17 (ChainAt.cons partextraS661k16h16_18 (ChainAt.cons partextraS661k16h16_19 (ChainAt.cons partextraS661k16h16_20 (ChainAt.cons partextraS661k16h16_21 (ChainAt.cons partextraS661k16h16_22 (ChainAt.endAt partextraS661k16h16_23))))))))) (ChainAt.cons partextraS661k16h16_24 (ChainAt.cons partextraS661k16h16_25 (ChainAt.cons partextraS661k16h16_26 (ChainAt.cons partextraS661k16h16_27 (chainextraS661k16h16_28)))))

private theorem chainextraS661k16h16_13 : ChainAt true policyextraS661k16h16 16 16 50969 0 1000000 :=
  ChainAt.cons partextraS661k16h16_13 (chainextraS661k16h16_14)

private theorem coverextraS661k16h16 : Covers true policyextraS661k16h16 16 16 :=
  ChainAt.cons partextraS661k16h16_0 (ChainAt.cons partextraS661k16h16_1 (ChainAt.cons partextraS661k16h16_2 (ChainAt.cons partextraS661k16h16_3 (ChainAt.cons partextraS661k16h16_4 (ChainAt.cons partextraS661k16h16_5 (ChainAt.cons partextraS661k16h16_6 (ChainAt.cons partextraS661k16h16_7 (ChainAt.cons partextraS661k16h16_8 (ChainAt.cons partextraS661k16h16_9 (ChainAt.cons partextraS661k16h16_10 (ChainAt.cons partextraS661k16h16_11 (ChainAt.cons partextraS661k16h16_12 (chainextraS661k16h16_13)))))))))))))

theorem rangeextraS661k16h16 : Section true 661 689 16 16 :=
  section_of (p:=9436) (u:=98619) (P:=39979) coverextraS661k16h16 tollextraS661k16h16 gainextraS661k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
