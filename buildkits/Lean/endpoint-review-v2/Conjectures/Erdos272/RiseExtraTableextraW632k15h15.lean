module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 646, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW632k15h15 : Mid.Policy := ⟨632, 646, 7, 4, 9119, 96296, false⟩

private theorem gainextraW632k15h15 : WorstPoint.Gram.checkGain false 15 31806 632 15 = true := by
  decide +kernel

private theorem tollextraW632k15h15 : WorstPoint.hitToll policyextraW632k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraW632k15h15_0 : entry false policyextraW632k15h15 15 15 254000 143272 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_1 : entry false policyextraW632k15h15 15 15 143272 118612 3 1517253 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_2 : entry false policyextraW632k15h15 15 15 118612 99837 3 1380805 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_3 : entry false policyextraW632k15h15 15 15 99837 87845 3 1267081 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_4 : entry false policyextraW632k15h15 15 15 87845 79203 4 1188749 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_5 : entry false policyextraW632k15h15 15 15 79203 72346 4 1128923 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_6 : entry false policyextraW632k15h15 15 15 72346 66792 4 1079091 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_7 : entry false policyextraW632k15h15 15 15 66792 62276 4 1036967 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_8 : entry false policyextraW632k15h15 15 15 62276 58470 4 1001409 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_9 : entry false policyextraW632k15h15 15 15 58470 55530 4 970425 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_10 : entry false policyextraW632k15h15 15 15 55530 53119 4 945795 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_11 : entry false policyextraW632k15h15 15 15 53119 51268 4 925105 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_12 : entry false policyextraW632k15h15 15 15 51268 49633 4 908899 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_13 : entry false policyextraW632k15h15 15 15 49633 48346 4 894341 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_14 : entry false policyextraW632k15h15 15 15 48346 47255 4 882711 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_15 : entry false policyextraW632k15h15 15 15 47255 46396 4 872731 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_16 : entry false policyextraW632k15h15 15 15 46396 45623 4 864791 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_17 : entry false policyextraW632k15h15 15 15 45623 44994 4 857583 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_18 : entry false policyextraW632k15h15 15 15 44994 44490 4 851673 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_19 : entry false policyextraW632k15h15 15 15 44490 44058 4 846909 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_20 : entry false policyextraW632k15h15 15 15 44058 43613 4 842801 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_21 : entry false policyextraW632k15h15 15 15 43613 43263 4 838551 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_22 : entry false policyextraW632k15h15 15 15 43263 42983 4 835193 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_23 : entry false policyextraW632k15h15 15 15 42983 42749 4 832495 0 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_25 : entry false policyextraW632k15h15 15 15 42749 39732 4 830235 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_26 : entry false policyextraW632k15h15 15 15 39732 37612 4 800517 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_27 : entry false policyextraW632k15h15 15 15 37612 36129 4 778955 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_28 : entry false policyextraW632k15h15 15 15 36129 35083 4 763507 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_29 : entry false policyextraW632k15h15 15 15 35083 34213 4 752421 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_30 : entry false policyextraW632k15h15 15 15 34213 33587 4 743073 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_31 : entry false policyextraW632k15h15 15 15 33587 33136 4 736273 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_32 : entry false policyextraW632k15h15 15 15 33136 32847 4 731333 0 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_34 : entry false policyextraW632k15h15 15 15 32847 31216 4 728151 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_35 : entry false policyextraW632k15h15 15 15 31216 30048 4 709925 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_36 : entry false policyextraW632k15h15 15 15 30048 29173 4 696577 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_37 : entry false policyextraW632k15h15 15 15 29173 28569 4 686407 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_38 : entry false policyextraW632k15h15 15 15 28569 28159 4 679297 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_39 : entry false policyextraW632k15h15 15 15 28159 27798 4 674427 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_40 : entry false policyextraW632k15h15 15 15 27798 27532 4 670111 0 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_42 : entry false policyextraW632k15h15 15 15 27532 26630 4 666913 0 11188 = true := by
  decide +kernel

private theorem partextraW632k15h15_43 : entry false policyextraW632k15h15 15 15 26630 25952 4 655951 0 11188 = true := by
  decide +kernel

private theorem partextraW632k15h15_44 : entry false policyextraW632k15h15 15 15 25952 24379 4 647586 0 11188 = true := by
  decide +kernel

private theorem partextraW632k15h15_45 : entry false policyextraW632k15h15 15 15 24379 20372 4 627752 0 11188 = true := by
  decide +kernel

private theorem partextraW632k15h15_46 : entry false policyextraW632k15h15 15 15 20372 10020 4 574124 0 11188 = true := by
  decide +kernel

private theorem partextraW632k15h15_47 : entry false policyextraW632k15h15 15 15 10020 0 2 403600 0 11188 = true := by
  decide +kernel

private theorem partextraW632k15h15_48 : entry false policyextraW632k15h15 15 15 27532 25915 4 618458 11188 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_49 : entry false policyextraW632k15h15 15 15 25915 21809 4 596222 11188 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_50 : entry false policyextraW632k15h15 15 15 21809 11079 4 535420 11188 22376 = true := by
  decide +kernel

private theorem partextraW632k15h15_51 : entry false policyextraW632k15h15 15 15 11079 0 2 322664 11188 22376 = true := by
  decide +kernel

private theorem chainextraW632k15h15_41 : ChainAt false policyextraW632k15h15 15 15 27532 0 22376 :=
  ChainAt.split (mid:=11188) (ChainAt.cons partextraW632k15h15_42 (ChainAt.cons partextraW632k15h15_43 (ChainAt.cons partextraW632k15h15_44 (ChainAt.cons partextraW632k15h15_45 (ChainAt.cons partextraW632k15h15_46 (ChainAt.endAt partextraW632k15h15_47)))))) (ChainAt.cons partextraW632k15h15_48 (ChainAt.cons partextraW632k15h15_49 (ChainAt.cons partextraW632k15h15_50 (ChainAt.endAt partextraW632k15h15_51))))

private theorem partextraW632k15h15_52 : entry false policyextraW632k15h15 15 15 32847 30514 4 638333 22376 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_53 : entry false policyextraW632k15h15 15 15 30514 28707 4 605823 22376 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_54 : entry false policyextraW632k15h15 15 15 28707 26977 4 579278 22376 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_55 : entry false policyextraW632k15h15 15 15 26977 22469 4 552558 22376 44752 = true := by
  decide +kernel

private theorem partextraW632k15h15_56 : entry false policyextraW632k15h15 15 15 22469 10391 4 475152 22376 44752 = true := by
  decide +kernel

private theorem chainextraW632k15h15_57 : ChainAt false policyextraW632k15h15 15 15 10391 22376 44752 :=
  ChainAt.close (by decide +kernel : min 44752 (Maple.exteriorCost 10391) < 22376)

private theorem chainextraW632k15h15_33 : ChainAt false policyextraW632k15h15 15 15 32847 0 44752 :=
  ChainAt.split (mid:=22376) (ChainAt.cons partextraW632k15h15_34 (ChainAt.cons partextraW632k15h15_35 (ChainAt.cons partextraW632k15h15_36 (ChainAt.cons partextraW632k15h15_37 (ChainAt.cons partextraW632k15h15_38 (ChainAt.cons partextraW632k15h15_39 (ChainAt.cons partextraW632k15h15_40 (chainextraW632k15h15_41)))))))) (ChainAt.cons partextraW632k15h15_52 (ChainAt.cons partextraW632k15h15_53 (ChainAt.cons partextraW632k15h15_54 (ChainAt.cons partextraW632k15h15_55 (ChainAt.cons partextraW632k15h15_56 (chainextraW632k15h15_57))))))

private theorem chainextraW632k15h15_27 : ChainAt false policyextraW632k15h15 15 15 37612 0 44752 :=
  ChainAt.cons partextraW632k15h15_27 (ChainAt.cons partextraW632k15h15_28 (ChainAt.cons partextraW632k15h15_29 (ChainAt.cons partextraW632k15h15_30 (ChainAt.cons partextraW632k15h15_31 (ChainAt.cons partextraW632k15h15_32 (chainextraW632k15h15_33))))))

private theorem partextraW632k15h15_58 : entry false policyextraW632k15h15 15 15 42749 38477 4 670615 44752 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_59 : entry false policyextraW632k15h15 15 15 38477 34338 4 608097 44752 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_60 : entry false policyextraW632k15h15 15 15 34338 30082 4 539251 44752 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_61 : entry false policyextraW632k15h15 15 15 30082 23786 4 455068 44752 1000000 = true := by
  decide +kernel

private theorem partextraW632k15h15_62 : entry false policyextraW632k15h15 15 15 23786 4741 4 267550 44752 1000000 = true := by
  decide +kernel

private theorem chainextraW632k15h15_63 : ChainAt false policyextraW632k15h15 15 15 4741 44752 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 4741) < 44752)

private theorem chainextraW632k15h15_60 : ChainAt false policyextraW632k15h15 15 15 34338 44752 1000000 :=
  ChainAt.cons partextraW632k15h15_60 (ChainAt.cons partextraW632k15h15_61 (ChainAt.cons partextraW632k15h15_62 (chainextraW632k15h15_63)))

private theorem chainextraW632k15h15_24 : ChainAt false policyextraW632k15h15 15 15 42749 0 1000000 :=
  ChainAt.split (mid:=44752) (ChainAt.cons partextraW632k15h15_25 (ChainAt.cons partextraW632k15h15_26 (chainextraW632k15h15_27))) (ChainAt.cons partextraW632k15h15_58 (ChainAt.cons partextraW632k15h15_59 (chainextraW632k15h15_60)))

private theorem chainextraW632k15h15_13 : ChainAt false policyextraW632k15h15 15 15 49633 0 1000000 :=
  ChainAt.cons partextraW632k15h15_13 (ChainAt.cons partextraW632k15h15_14 (ChainAt.cons partextraW632k15h15_15 (ChainAt.cons partextraW632k15h15_16 (ChainAt.cons partextraW632k15h15_17 (ChainAt.cons partextraW632k15h15_18 (ChainAt.cons partextraW632k15h15_19 (ChainAt.cons partextraW632k15h15_20 (ChainAt.cons partextraW632k15h15_21 (ChainAt.cons partextraW632k15h15_22 (ChainAt.cons partextraW632k15h15_23 (chainextraW632k15h15_24)))))))))))

private theorem coverextraW632k15h15 : Covers false policyextraW632k15h15 15 15 :=
  ChainAt.cons partextraW632k15h15_0 (ChainAt.cons partextraW632k15h15_1 (ChainAt.cons partextraW632k15h15_2 (ChainAt.cons partextraW632k15h15_3 (ChainAt.cons partextraW632k15h15_4 (ChainAt.cons partextraW632k15h15_5 (ChainAt.cons partextraW632k15h15_6 (ChainAt.cons partextraW632k15h15_7 (ChainAt.cons partextraW632k15h15_8 (ChainAt.cons partextraW632k15h15_9 (ChainAt.cons partextraW632k15h15_10 (ChainAt.cons partextraW632k15h15_11 (ChainAt.cons partextraW632k15h15_12 (chainextraW632k15h15_13)))))))))))))

theorem rangeextraW632k15h15 : Section false 632 646 15 15 :=
  section_of (p:=9119) (u:=96296) (P:=31806) coverextraW632k15h15 tollextraW632k15h15 gainextraW632k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
