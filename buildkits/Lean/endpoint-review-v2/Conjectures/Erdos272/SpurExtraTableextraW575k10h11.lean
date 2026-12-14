module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW575k10h11 : Mid.Policy := ⟨575, 631, 20, 10, 8098, 91055, false⟩

private theorem gainextraW575k10h11 : WorstPoint.Gram.checkGain false 10 17960 575 57 = true := by
  decide +kernel

private theorem tollextraW575k10h11 : WorstPoint.crestToll policyextraW575k10h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraW575k10h11_0 : entry false policyextraW575k10h11 10 11 254000 121119 1 1 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_1 : entry false policyextraW575k10h11 10 11 121119 101804 2 1396089 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_2 : entry false policyextraW575k10h11 10 11 101804 86422 2 1280271 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_3 : entry false policyextraW575k10h11 10 11 86422 75776 2 1179907 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_4 : entry false policyextraW575k10h11 10 11 75776 68220 2 1105099 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_5 : entry false policyextraW575k10h11 10 11 68220 62937 2 1048761 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_6 : entry false policyextraW575k10h11 10 11 62937 59463 2 1007491 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_7 : entry false policyextraW575k10h11 10 11 59463 56831 2 979403 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_8 : entry false policyextraW575k10h11 10 11 56831 55099 2 957573 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_9 : entry false policyextraW575k10h11 10 11 55099 53962 2 942929 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_10 : entry false policyextraW575k10h11 10 11 53962 53185 2 933191 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_11 : entry false policyextraW575k10h11 10 11 53185 52581 2 926477 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_12 : entry false policyextraW575k10h11 10 11 52581 52166 2 921223 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_13 : entry false policyextraW575k10h11 10 11 52166 51829 2 917597 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_14 : entry false policyextraW575k10h11 10 11 51829 51606 2 914641 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_16 : entry false policyextraW575k10h11 10 11 51606 46925 3 912681 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_17 : entry false policyextraW575k10h11 10 11 46925 42688 3 870489 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_18 : entry false policyextraW575k10h11 10 11 42688 38856 3 830445 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_19 : entry false policyextraW575k10h11 10 11 38856 35327 3 792479 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_20 : entry false policyextraW575k10h11 10 11 35327 31975 3 755821 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_21 : entry false policyextraW575k10h11 10 11 31975 28746 3 719265 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_22 : entry false policyextraW575k10h11 10 11 28746 25611 3 682187 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_23 : entry false policyextraW575k10h11 10 11 25611 22333 3 644139 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_24 : entry false policyextraW575k10h11 10 11 22333 18353 3 601771 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_25 : entry false policyextraW575k10h11 10 11 18353 13473 3 545895 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_26 : entry false policyextraW575k10h11 10 11 13473 7672 3 468295 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_27 : entry false policyextraW575k10h11 10 11 7672 1356 3 354361 0 54586 = true := by
  decide +kernel

private theorem partextraW575k10h11_28 : entry false policyextraW575k10h11 10 11 1356 0 2 151296 0 54586 = true := by
  decide +kernel

private theorem chainextraW575k10h11_27 : ChainAt false policyextraW575k10h11 10 11 7672 0 54586 :=
  ChainAt.cons partextraW575k10h11_27 (ChainAt.endAt partextraW575k10h11_28)

private theorem partextraW575k10h11_29 : entry false policyextraW575k10h11 10 11 51606 47771 3 746361 54586 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_30 : entry false policyextraW575k10h11 10 11 47771 43013 3 695897 54586 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_31 : entry false policyextraW575k10h11 10 11 43013 36876 3 626437 54586 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_32 : entry false policyextraW575k10h11 10 11 36876 28462 3 519679 54586 1000000 = true := by
  decide +kernel

private theorem partextraW575k10h11_33 : entry false policyextraW575k10h11 10 11 28462 14802 3 288167 54586 1000000 = true := by
  decide +kernel

private theorem chainextraW575k10h11_34 : ChainAt false policyextraW575k10h11 10 11 14802 54586 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 14802) < 54586)

private theorem chainextraW575k10h11_15 : ChainAt false policyextraW575k10h11 10 11 51606 0 1000000 :=
  ChainAt.split (mid:=54586) (ChainAt.cons partextraW575k10h11_16 (ChainAt.cons partextraW575k10h11_17 (ChainAt.cons partextraW575k10h11_18 (ChainAt.cons partextraW575k10h11_19 (ChainAt.cons partextraW575k10h11_20 (ChainAt.cons partextraW575k10h11_21 (ChainAt.cons partextraW575k10h11_22 (ChainAt.cons partextraW575k10h11_23 (ChainAt.cons partextraW575k10h11_24 (ChainAt.cons partextraW575k10h11_25 (ChainAt.cons partextraW575k10h11_26 (chainextraW575k10h11_27)))))))))))) (ChainAt.cons partextraW575k10h11_29 (ChainAt.cons partextraW575k10h11_30 (ChainAt.cons partextraW575k10h11_31 (ChainAt.cons partextraW575k10h11_32 (ChainAt.cons partextraW575k10h11_33 (chainextraW575k10h11_34))))))

private theorem chainextraW575k10h11_13 : ChainAt false policyextraW575k10h11 10 11 52166 0 1000000 :=
  ChainAt.cons partextraW575k10h11_13 (ChainAt.cons partextraW575k10h11_14 (chainextraW575k10h11_15))

private theorem coverextraW575k10h11 : Covers false policyextraW575k10h11 10 11 :=
  ChainAt.cons partextraW575k10h11_0 (ChainAt.cons partextraW575k10h11_1 (ChainAt.cons partextraW575k10h11_2 (ChainAt.cons partextraW575k10h11_3 (ChainAt.cons partextraW575k10h11_4 (ChainAt.cons partextraW575k10h11_5 (ChainAt.cons partextraW575k10h11_6 (ChainAt.cons partextraW575k10h11_7 (ChainAt.cons partextraW575k10h11_8 (ChainAt.cons partextraW575k10h11_9 (ChainAt.cons partextraW575k10h11_10 (ChainAt.cons partextraW575k10h11_11 (ChainAt.cons partextraW575k10h11_12 (chainextraW575k10h11_13)))))))))))))

theorem rangeextraW575k10h11 : Section false 575 631 10 11 :=
  section_of (k:=10) (H:=11) (N:=575) (M:=631) (p:=8098) (u:=91055) (P:=17960) coverextraW575k10h11 tollextraW575k10h11 gainextraW575k10h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
