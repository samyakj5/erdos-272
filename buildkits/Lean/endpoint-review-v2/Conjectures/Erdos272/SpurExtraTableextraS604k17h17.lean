module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 604 to 631, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS604k17h17 : Mid.Policy := ⟨604, 631, 29, 17, 10257, 100787, false⟩

private theorem gainextraS604k17h17 : WorstPoint.Gram.checkGain true 17 42523 604 28 = true := by
  decide +kernel

private theorem tollextraS604k17h17 : WorstPoint.crestToll policyextraS604k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS604k17h17_0 : entry true policyextraS604k17h17 17 17 254000 159376 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_1 : entry true policyextraS604k17h17 17 17 159376 138410 4 1600879 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_2 : entry true policyextraS604k17h17 17 17 138410 127978 4 1492141 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_3 : entry true policyextraS604k17h17 17 17 127978 122636 4 1434963 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_4 : entry true policyextraS604k17h17 17 17 122636 113441 4 1404779 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_5 : entry true policyextraS604k17h17 17 17 113441 105257 5 1351243 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_6 : entry true policyextraS604k17h17 17 17 105257 98700 5 1301735 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_7 : entry true policyextraS604k17h17 17 17 98700 93653 5 1260665 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_8 : entry true policyextraS604k17h17 17 17 93653 89844 5 1228113 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_9 : entry true policyextraS604k17h17 17 17 89844 86879 5 1202961 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_10 : entry true policyextraS604k17h17 17 17 86879 84800 5 1183011 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_11 : entry true policyextraS604k17h17 17 17 84800 83266 5 1168819 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_12 : entry true policyextraS604k17h17 17 17 83266 82144 5 1158235 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_13 : entry true policyextraS604k17h17 17 17 82144 81360 5 1150433 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_14 : entry true policyextraS604k17h17 17 17 81360 80807 5 1144949 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_15 : entry true policyextraS604k17h17 17 17 80807 80373 5 1141065 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_16 : entry true policyextraS604k17h17 17 17 80373 80059 5 1138007 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_18 : entry true policyextraS604k17h17 17 17 80059 74811 5 1135789 0 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_19 : entry true policyextraS604k17h17 17 17 74811 71666 5 1098065 0 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_20 : entry true policyextraS604k17h17 17 17 71666 69884 5 1074823 0 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_21 : entry true policyextraS604k17h17 17 17 69884 68750 5 1061425 0 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_22 : entry true policyextraS604k17h17 17 17 68750 68123 5 1052811 0 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_23 : entry true policyextraS604k17h17 17 17 68123 67810 5 1048017 0 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_25 : entry true policyextraS604k17h17 17 17 67810 61665 4 790719836334 0 43880 = true := by
  decide +kernel

private theorem partextraS604k17h17_26 : entry true policyextraS604k17h17 17 17 61665 53263 4 817111814408 0 43880 = true := by
  decide +kernel

private theorem partextraS604k17h17_27 : entry true policyextraS604k17h17 17 17 53263 41724 4 853817780968 0 43880 = true := by
  decide +kernel

private theorem partextraS604k17h17_28 : entry true policyextraS604k17h17 17 17 41724 24371 4 821060 0 43880 = true := by
  decide +kernel

private theorem partextraS604k17h17_29 : entry true policyextraS604k17h17 17 17 24371 0 3 628450 0 43880 = true := by
  decide +kernel

private theorem chainextraS604k17h17_27 : ChainAt true policyextraS604k17h17 17 17 53263 0 43880 :=
  ChainAt.cons partextraS604k17h17_27 (ChainAt.cons partextraS604k17h17_28 (ChainAt.endAt partextraS604k17h17_29))

private theorem partextraS604k17h17_30 : entry true policyextraS604k17h17 17 17 67810 65278 5 952937 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_31 : entry true policyextraS604k17h17 17 17 65278 63071 4 634083563166 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_32 : entry true policyextraS604k17h17 17 17 63071 60115 4 643323551048 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_33 : entry true policyextraS604k17h17 17 17 60115 56241 4 655769533978 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_34 : entry true policyextraS604k17h17 17 17 56241 50175 4 837762 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_35 : entry true policyextraS604k17h17 17 17 50175 40317 4 769598 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_36 : entry true policyextraS604k17h17 17 17 40317 23284 4 641064 43880 87761 = true := by
  decide +kernel

private theorem partextraS604k17h17_37 : entry true policyextraS604k17h17 17 17 23284 0 3 262658 43880 87761 = true := by
  decide +kernel

private theorem chainextraS604k17h17_32 : ChainAt true policyextraS604k17h17 17 17 63071 43880 87761 :=
  ChainAt.cons partextraS604k17h17_32 (ChainAt.cons partextraS604k17h17_33 (ChainAt.cons partextraS604k17h17_34 (ChainAt.cons partextraS604k17h17_35 (ChainAt.cons partextraS604k17h17_36 (ChainAt.endAt partextraS604k17h17_37)))))

private theorem chainextraS604k17h17_24 : ChainAt true policyextraS604k17h17 17 17 67810 0 87761 :=
  ChainAt.split (mid:=43880) (ChainAt.cons partextraS604k17h17_25 (ChainAt.cons partextraS604k17h17_26 (chainextraS604k17h17_27))) (ChainAt.cons partextraS604k17h17_30 (ChainAt.cons partextraS604k17h17_31 (chainextraS604k17h17_32)))

private theorem partextraS604k17h17_38 : entry true policyextraS604k17h17 17 17 80059 75265 5 960333 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_39 : entry true policyextraS604k17h17 17 17 75265 71360 5 909565 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_40 : entry true policyextraS604k17h17 17 17 71360 68032 5 865439 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_41 : entry true policyextraS604k17h17 17 17 68032 65274 5 825459 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_42 : entry true policyextraS604k17h17 17 17 65274 62839 5 790347 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_43 : entry true policyextraS604k17h17 17 17 62839 60640 5 757575 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_44 : entry true policyextraS604k17h17 17 17 60640 57186 5 726296 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_45 : entry true policyextraS604k17h17 17 17 57186 50782 5 673178 87761 1000000 = true := by
  decide +kernel

private theorem partextraS604k17h17_46 : entry true policyextraS604k17h17 17 17 50782 38467 5 555332 87761 1000000 = true := by
  decide +kernel

private theorem chainextraS604k17h17_47 : ChainAt true policyextraS604k17h17 17 17 38467 87761 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 38467) < 87761)

private theorem chainextraS604k17h17_17 : ChainAt true policyextraS604k17h17 17 17 80059 0 1000000 :=
  ChainAt.split (mid:=87761) (ChainAt.cons partextraS604k17h17_18 (ChainAt.cons partextraS604k17h17_19 (ChainAt.cons partextraS604k17h17_20 (ChainAt.cons partextraS604k17h17_21 (ChainAt.cons partextraS604k17h17_22 (ChainAt.cons partextraS604k17h17_23 (chainextraS604k17h17_24))))))) (ChainAt.cons partextraS604k17h17_38 (ChainAt.cons partextraS604k17h17_39 (ChainAt.cons partextraS604k17h17_40 (ChainAt.cons partextraS604k17h17_41 (ChainAt.cons partextraS604k17h17_42 (ChainAt.cons partextraS604k17h17_43 (ChainAt.cons partextraS604k17h17_44 (ChainAt.cons partextraS604k17h17_45 (ChainAt.cons partextraS604k17h17_46 (chainextraS604k17h17_47))))))))))

private theorem chainextraS604k17h17_13 : ChainAt true policyextraS604k17h17 17 17 82144 0 1000000 :=
  ChainAt.cons partextraS604k17h17_13 (ChainAt.cons partextraS604k17h17_14 (ChainAt.cons partextraS604k17h17_15 (ChainAt.cons partextraS604k17h17_16 (chainextraS604k17h17_17))))

private theorem coverextraS604k17h17 : Covers true policyextraS604k17h17 17 17 :=
  ChainAt.cons partextraS604k17h17_0 (ChainAt.cons partextraS604k17h17_1 (ChainAt.cons partextraS604k17h17_2 (ChainAt.cons partextraS604k17h17_3 (ChainAt.cons partextraS604k17h17_4 (ChainAt.cons partextraS604k17h17_5 (ChainAt.cons partextraS604k17h17_6 (ChainAt.cons partextraS604k17h17_7 (ChainAt.cons partextraS604k17h17_8 (ChainAt.cons partextraS604k17h17_9 (ChainAt.cons partextraS604k17h17_10 (ChainAt.cons partextraS604k17h17_11 (ChainAt.cons partextraS604k17h17_12 (chainextraS604k17h17_13)))))))))))))

theorem rangeextraS604k17h17 : Section true 604 631 17 17 :=
  section_of (k:=17) (H:=17) (N:=604) (M:=631) (p:=10257) (u:=100787) (P:=42523) coverextraS604k17h17 tollextraS604k17h17 gainextraS604k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
