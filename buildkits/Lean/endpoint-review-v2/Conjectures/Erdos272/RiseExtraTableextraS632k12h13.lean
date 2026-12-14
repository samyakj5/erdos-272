module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 689, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS632k12h13 : Mid.Policy := ⟨632, 689, 7, 4, 8778, 94452, false⟩

private theorem gainextraS632k12h13 : WorstPoint.Gram.checkGain true 12 28494 632 58 = true := by
  decide +kernel

private theorem tollextraS632k12h13 : WorstPoint.hitToll policyextraS632k12h13 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS632k12h13_0 : entry true policyextraS632k12h13 12 13 254000 140218 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_1 : entry true policyextraS632k12h13 12 13 140218 115526 2 1501029 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_2 : entry true policyextraS632k12h13 12 13 115526 97713 3 1362767 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_3 : entry true policyextraS632k12h13 12 13 97713 83706 3 1253565 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_4 : entry true policyextraS632k12h13 12 13 83706 72958 3 1160481 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_5 : entry true policyextraS632k12h13 12 13 72958 64602 3 1083631 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_6 : entry true policyextraS632k12h13 12 13 64602 58037 3 1019879 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_7 : entry true policyextraS632k12h13 12 13 58037 53032 3 966837 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_8 : entry true policyextraS632k12h13 12 13 53032 49226 3 924349 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_9 : entry true policyextraS632k12h13 12 13 49226 46307 3 890679 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_10 : entry true policyextraS632k12h13 12 13 46307 44148 3 863965 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_11 : entry true policyextraS632k12h13 12 13 44148 42349 3 843659 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_12 : entry true policyextraS632k12h13 12 13 42349 40993 3 826357 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_13 : entry true policyextraS632k12h13 12 13 40993 39872 3 813071 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_14 : entry true policyextraS632k12h13 12 13 39872 39011 3 801921 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_15 : entry true policyextraS632k12h13 12 13 39011 38391 3 793251 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_16 : entry true policyextraS632k12h13 12 13 38391 37843 3 786947 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_17 : entry true policyextraS632k12h13 12 13 37843 37428 3 781333 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_18 : entry true policyextraS632k12h13 12 13 37428 37037 3 777055 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_19 : entry true policyextraS632k12h13 12 13 37037 36748 3 773001 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_20 : entry true policyextraS632k12h13 12 13 36748 36514 3 769993 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_22 : entry true policyextraS632k12h13 12 13 36514 33705 3 767547 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_23 : entry true policyextraS632k12h13 12 13 33705 31970 3 737559 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_24 : entry true policyextraS632k12h13 12 13 31970 30596 4 718409 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_25 : entry true policyextraS632k12h13 12 13 30596 29143 4 702871 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_26 : entry true policyextraS632k12h13 12 13 29143 27570 4 686055 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_27 : entry true policyextraS632k12h13 12 13 27570 25829 4 667371 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_28 : entry true policyextraS632k12h13 12 13 25829 23954 4 646059 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_29 : entry true policyextraS632k12h13 12 13 23954 21894 4 622285 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_30 : entry true policyextraS632k12h13 12 13 21894 19686 4 595067 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_31 : entry true policyextraS632k12h13 12 13 19686 17158 4 564429 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_32 : entry true policyextraS632k12h13 12 13 17158 14137 4 527157 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_33 : entry true policyextraS632k12h13 12 13 14137 10206 4 478799 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_34 : entry true policyextraS632k12h13 12 13 10206 4478 3 407300 0 37955 = true := by
  decide +kernel

private theorem partextraS632k12h13_35 : entry true policyextraS632k12h13 12 13 4478 0 2 270872 0 37955 = true := by
  decide +kernel

private theorem chainextraS632k12h13_27 : ChainAt true policyextraS632k12h13 12 13 27570 0 37955 :=
  ChainAt.cons partextraS632k12h13_27 (ChainAt.cons partextraS632k12h13_28 (ChainAt.cons partextraS632k12h13_29 (ChainAt.cons partextraS632k12h13_30 (ChainAt.cons partextraS632k12h13_31 (ChainAt.cons partextraS632k12h13_32 (ChainAt.cons partextraS632k12h13_33 (ChainAt.cons partextraS632k12h13_34 (ChainAt.endAt partextraS632k12h13_35))))))))

private theorem partextraS632k12h13_36 : entry true policyextraS632k12h13 12 13 36514 32657 4 614225 37955 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_37 : entry true policyextraS632k12h13 12 13 32657 27097 4 553069 37955 1000000 = true := by
  decide +kernel

private theorem partextraS632k12h13_38 : entry true policyextraS632k12h13 12 13 27097 18401 4 447451 37955 1000000 = true := by
  decide +kernel

private theorem chainextraS632k12h13_39 : ChainAt true policyextraS632k12h13 12 13 18401 37955 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18401) < 37955)

private theorem chainextraS632k12h13_21 : ChainAt true policyextraS632k12h13 12 13 36514 0 1000000 :=
  ChainAt.split (mid:=37955) (ChainAt.cons partextraS632k12h13_22 (ChainAt.cons partextraS632k12h13_23 (ChainAt.cons partextraS632k12h13_24 (ChainAt.cons partextraS632k12h13_25 (ChainAt.cons partextraS632k12h13_26 (chainextraS632k12h13_27)))))) (ChainAt.cons partextraS632k12h13_36 (ChainAt.cons partextraS632k12h13_37 (ChainAt.cons partextraS632k12h13_38 (chainextraS632k12h13_39))))

private theorem chainextraS632k12h13_13 : ChainAt true policyextraS632k12h13 12 13 40993 0 1000000 :=
  ChainAt.cons partextraS632k12h13_13 (ChainAt.cons partextraS632k12h13_14 (ChainAt.cons partextraS632k12h13_15 (ChainAt.cons partextraS632k12h13_16 (ChainAt.cons partextraS632k12h13_17 (ChainAt.cons partextraS632k12h13_18 (ChainAt.cons partextraS632k12h13_19 (ChainAt.cons partextraS632k12h13_20 (chainextraS632k12h13_21))))))))

private theorem coverextraS632k12h13 : Covers true policyextraS632k12h13 12 13 :=
  ChainAt.cons partextraS632k12h13_0 (ChainAt.cons partextraS632k12h13_1 (ChainAt.cons partextraS632k12h13_2 (ChainAt.cons partextraS632k12h13_3 (ChainAt.cons partextraS632k12h13_4 (ChainAt.cons partextraS632k12h13_5 (ChainAt.cons partextraS632k12h13_6 (ChainAt.cons partextraS632k12h13_7 (ChainAt.cons partextraS632k12h13_8 (ChainAt.cons partextraS632k12h13_9 (ChainAt.cons partextraS632k12h13_10 (ChainAt.cons partextraS632k12h13_11 (ChainAt.cons partextraS632k12h13_12 (chainextraS632k12h13_13)))))))))))))

theorem rangeextraS632k12h13 : Section true 632 689 12 13 :=
  section_of (p:=8778) (u:=94452) (P:=28494) coverextraS632k12h13 tollextraS632k12h13 gainextraS632k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
