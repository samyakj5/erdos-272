module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 697 to 702, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL697k17h17 : Mid.Policy := ⟨697, 702, 8, 5, 8833, 99982, false⟩

private theorem gainL697k17h17 : WorstPoint.Gram.checkGain true 16 40712 697 6 = true := by
  decide +kernel

private theorem tollL697k17h17 : WorstPoint.hitToll policyL697k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL697k17h17_0 : entry false policyL697k17h17 17 17 254000 136975 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_1 : entry false policyL697k17h17 17 17 136975 113633 4 1483607 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_2 : entry false policyL697k17h17 17 17 113633 94160 4 1351581 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_3 : entry false policyL697k17h17 17 17 94160 81566 4 1230623 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_4 : entry false policyL697k17h17 17 17 81566 73426 4 1145593 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_5 : entry false policyL697k17h17 17 17 73426 68133 4 1087091 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_6 : entry false policyL697k17h17 17 17 68133 64282 4 1047293 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_7 : entry false policyL697k17h17 17 17 64282 61468 4 1017357 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_8 : entry false policyL697k17h17 17 17 61468 59510 4 994911 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_9 : entry false policyL697k17h17 17 17 59510 58188 4 978989 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_10 : entry false policyL697k17h17 17 17 58188 57230 4 968089 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_11 : entry false policyL697k17h17 17 17 57230 56555 4 960113 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_12 : entry false policyL697k17h17 17 17 56555 56124 4 954453 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_13 : entry false policyL697k17h17 17 17 56124 55817 4 950823 0 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_15 : entry false policyL697k17h17 17 17 55817 52431 4 948227 0 59338 = true := by
  decide +kernel

private theorem partL697k17h17_16 : entry false policyL697k17h17 17 17 52431 50421 4 919115 0 59338 = true := by
  decide +kernel

private theorem partL697k17h17_17 : entry false policyL697k17h17 17 17 50421 49294 4 901387 0 59338 = true := by
  decide +kernel

private theorem partL697k17h17_18 : entry false policyL697k17h17 17 17 49294 48613 4 891293 0 59338 = true := by
  decide +kernel

private theorem partL697k17h17_19 : entry false policyL697k17h17 17 17 48613 48144 4 885137 0 59338 = true := by
  decide +kernel

private theorem partL697k17h17_20 : entry false policyL697k17h17 17 17 48144 47867 4 880871 0 59338 = true := by
  decide +kernel

private theorem partL697k17h17_22 : entry false policyL697k17h17 17 17 47867 46044 4 878343 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_23 : entry false policyL697k17h17 17 17 46044 44934 4 861517 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_24 : entry false policyL697k17h17 17 17 44934 44265 4 851107 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_25 : entry false policyL697k17h17 17 17 44265 42966 4 844770 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_26 : entry false policyL697k17h17 17 17 42966 40294 4 832330 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_27 : entry false policyL697k17h17 17 17 40294 34831 4 806136 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_28 : entry false policyL697k17h17 17 17 34831 23507 4 749724 0 29669 = true := by
  decide +kernel

private theorem partL697k17h17_29 : entry false policyL697k17h17 17 17 23507 0 4 616480 0 29669 = true := by
  decide +kernel

private theorem chainL697k17h17_27 : ChainAt false policyL697k17h17 17 17 40294 0 29669 :=
  ChainAt.cons partL697k17h17_27 (ChainAt.cons partL697k17h17_28 (ChainAt.endAt partL697k17h17_29))

private theorem partL697k17h17_30 : entry false policyL697k17h17 17 17 47867 47173 4 878343 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_31 : entry false policyL697k17h17 17 17 47173 46686 4 871975 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_32 : entry false policyL697k17h17 17 17 46686 46347 4 867478 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_33 : entry false policyL697k17h17 17 17 46347 45661 4 864336 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_34 : entry false policyL697k17h17 17 17 45661 44310 4 857938 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_35 : entry false policyL697k17h17 17 17 44310 41571 4 845198 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_36 : entry false policyL697k17h17 17 17 41571 35957 4 818760 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_37 : entry false policyL697k17h17 17 17 35957 24193 4 761694 29669 59338 = true := by
  decide +kernel

private theorem partL697k17h17_38 : entry false policyL697k17h17 17 17 24193 0 3 625364 29669 59338 = true := by
  decide +kernel

private theorem chainL697k17h17_35 : ChainAt false policyL697k17h17 17 17 44310 29669 59338 :=
  ChainAt.cons partL697k17h17_35 (ChainAt.cons partL697k17h17_36 (ChainAt.cons partL697k17h17_37 (ChainAt.endAt partL697k17h17_38)))

private theorem chainL697k17h17_21 : ChainAt false policyL697k17h17 17 17 47867 0 59338 :=
  ChainAt.split (mid:=29669) (ChainAt.cons partL697k17h17_22 (ChainAt.cons partL697k17h17_23 (ChainAt.cons partL697k17h17_24 (ChainAt.cons partL697k17h17_25 (ChainAt.cons partL697k17h17_26 (chainL697k17h17_27)))))) (ChainAt.cons partL697k17h17_30 (ChainAt.cons partL697k17h17_31 (ChainAt.cons partL697k17h17_32 (ChainAt.cons partL697k17h17_33 (ChainAt.cons partL697k17h17_34 (chainL697k17h17_35))))))

private theorem partL697k17h17_39 : entry false policyL697k17h17 17 17 55817 54454 4 948227 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_40 : entry false policyL697k17h17 17 17 54454 53430 4 936617 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_41 : entry false policyL697k17h17 17 17 53430 52530 4 927799 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_42 : entry false policyL697k17h17 17 17 52530 51893 4 919979 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_43 : entry false policyL697k17h17 17 17 51893 51449 4 914403 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_44 : entry false policyL697k17h17 17 17 51449 51070 4 910497 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_45 : entry false policyL697k17h17 17 17 51070 50800 4 907149 59338 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_47 : entry false policyL697k17h17 17 17 50800 49228 4 904757 59338 83351 = true := by
  decide +kernel

private theorem partL697k17h17_48 : entry false policyL697k17h17 17 17 49228 48220 4 890697 59338 83351 = true := by
  decide +kernel

private theorem partL697k17h17_49 : entry false policyL697k17h17 17 17 48220 47061 4 881564 59338 83351 = true := by
  decide +kernel

private theorem partL697k17h17_50 : entry false policyL697k17h17 17 17 47061 44643 4 870942 59338 83351 = true := by
  decide +kernel

private theorem partL697k17h17_51 : entry false policyL697k17h17 17 17 44643 39657 4 848356 59338 83351 = true := by
  decide +kernel

private theorem partL697k17h17_52 : entry false policyL697k17h17 17 17 39657 28941 4 799764 59338 83351 = true := by
  decide +kernel

private theorem partL697k17h17_53 : entry false policyL697k17h17 17 17 28941 3093 4 683684 59338 83351 = true := by
  decide +kernel

private theorem chainL697k17h17_54 : ChainAt false policyL697k17h17 17 17 3093 59338 83351 :=
  ChainAt.close (by decide +kernel : min 83351 (Maple.exteriorCost 3093) < 59338)

private theorem chainL697k17h17_51 : ChainAt false policyL697k17h17 17 17 44643 59338 83351 :=
  ChainAt.cons partL697k17h17_51 (ChainAt.cons partL697k17h17_52 (ChainAt.cons partL697k17h17_53 (chainL697k17h17_54)))

private theorem partL697k17h17_55 : entry false policyL697k17h17 17 17 50800 48811 4 904757 83351 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_56 : entry false policyL697k17h17 17 17 48811 45464 4 886930 83351 1000000 = true := by
  decide +kernel

private theorem partL697k17h17_57 : entry false policyL697k17h17 17 17 45464 37602 4 856092 83351 1000000 = true := by
  decide +kernel

private theorem chainL697k17h17_58 : ChainAt false policyL697k17h17 17 17 37602 83351 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37602) < 83351)

private theorem chainL697k17h17_46 : ChainAt false policyL697k17h17 17 17 50800 59338 1000000 :=
  ChainAt.split (mid:=83351) (ChainAt.cons partL697k17h17_47 (ChainAt.cons partL697k17h17_48 (ChainAt.cons partL697k17h17_49 (ChainAt.cons partL697k17h17_50 (chainL697k17h17_51))))) (ChainAt.cons partL697k17h17_55 (ChainAt.cons partL697k17h17_56 (ChainAt.cons partL697k17h17_57 (chainL697k17h17_58))))

private theorem chainL697k17h17_14 : ChainAt false policyL697k17h17 17 17 55817 0 1000000 :=
  ChainAt.split (mid:=59338) (ChainAt.cons partL697k17h17_15 (ChainAt.cons partL697k17h17_16 (ChainAt.cons partL697k17h17_17 (ChainAt.cons partL697k17h17_18 (ChainAt.cons partL697k17h17_19 (ChainAt.cons partL697k17h17_20 (chainL697k17h17_21))))))) (ChainAt.cons partL697k17h17_39 (ChainAt.cons partL697k17h17_40 (ChainAt.cons partL697k17h17_41 (ChainAt.cons partL697k17h17_42 (ChainAt.cons partL697k17h17_43 (ChainAt.cons partL697k17h17_44 (ChainAt.cons partL697k17h17_45 (chainL697k17h17_46))))))))

private theorem chainL697k17h17_13 : ChainAt false policyL697k17h17 17 17 56124 0 1000000 :=
  ChainAt.cons partL697k17h17_13 (chainL697k17h17_14)

private theorem coverL697k17h17 : Covers false policyL697k17h17 17 17 :=
  ChainAt.cons partL697k17h17_0 (ChainAt.cons partL697k17h17_1 (ChainAt.cons partL697k17h17_2 (ChainAt.cons partL697k17h17_3 (ChainAt.cons partL697k17h17_4 (ChainAt.cons partL697k17h17_5 (ChainAt.cons partL697k17h17_6 (ChainAt.cons partL697k17h17_7 (ChainAt.cons partL697k17h17_8 (ChainAt.cons partL697k17h17_9 (ChainAt.cons partL697k17h17_10 (ChainAt.cons partL697k17h17_11 (ChainAt.cons partL697k17h17_12 (chainL697k17h17_13)))))))))))))

theorem rangeL697k17h17 : Section 697 702 17 17 :=
  section_of (p:=8833) (u:=99982) (P:=40712) coverL697k17h17 tollL697k17h17 gainL697k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
