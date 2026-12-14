module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 640 to 646, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL640k16h16 : Mid.Policy := ⟨640, 646, 7, 4, 9186, 99945, false⟩

private theorem gainextraL640k16h16 : WorstPoint.Gram.checkGain true 15 37486 640 7 = true := by
  decide +kernel

private theorem tollextraL640k16h16 : WorstPoint.hitToll policyextraL640k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL640k16h16_0 : entry false policyextraL640k16h16 16 16 254000 144505 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_1 : entry false policyextraL640k16h16 16 16 144505 121700 3 1523755 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_2 : entry false policyextraL640k16h16 16 16 121700 103068 4 1398623 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_3 : entry false policyextraL640k16h16 16 16 103068 88328 4 1287371 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_4 : entry false policyextraL640k16h16 16 16 88328 77985 4 1192003 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_5 : entry false policyextraL640k16h16 16 16 77985 70662 4 1120233 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_6 : entry false policyextraL640k16h16 16 16 70662 65320 4 1066495 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_7 : entry false policyextraL640k16h16 16 16 65320 61334 4 1025513 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_8 : entry false policyextraL640k16h16 16 16 61334 58538 4 993831 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_9 : entry false policyextraL640k16h16 16 16 58538 56532 4 970987 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_10 : entry false policyextraL640k16h16 16 16 56532 55121 4 954261 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_11 : entry false policyextraL640k16h16 16 16 55121 54020 4 942317 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_12 : entry false policyextraL640k16h16 16 16 54020 53309 4 932891 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_13 : entry false policyextraL640k16h16 16 16 53309 52813 4 926751 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_14 : entry false policyextraL640k16h16 16 16 52813 52441 4 922445 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_15 : entry false policyextraL640k16h16 16 16 52441 52130 4 919203 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_17 : entry false policyextraL640k16h16 16 16 52130 48726 4 916481 0 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_18 : entry false policyextraL640k16h16 16 16 48726 46740 4 886161 0 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_19 : entry false policyextraL640k16h16 16 16 46740 45537 4 867979 0 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_20 : entry false policyextraL640k16h16 16 16 45537 44682 4 856779 0 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_21 : entry false policyextraL640k16h16 16 16 44682 44184 4 848727 0 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_22 : entry false policyextraL640k16h16 16 16 44184 43868 4 844001 0 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_24 : entry false policyextraL640k16h16 16 16 43868 42044 4 840989 0 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_25 : entry false policyextraL640k16h16 16 16 42044 40929 4 823387 0 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_26 : entry false policyextraL640k16h16 16 16 40929 40147 4 812439 0 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_27 : entry false policyextraL640k16h16 16 16 40147 39689 4 804671 0 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_28 : entry false policyextraL640k16h16 16 16 39689 39413 4 800085 0 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_30 : entry false policyextraL640k16h16 16 16 39413 38387 4 797311 0 13793 = true := by
  decide +kernel

private theorem partextraL640k16h16_31 : entry false policyextraL640k16h16 16 16 38387 36328 4 786906 0 13793 = true := by
  decide +kernel

private theorem partextraL640k16h16_32 : entry false policyextraL640k16h16 16 16 36328 31911 4 765598 0 13793 = true := by
  decide +kernel

private theorem partextraL640k16h16_33 : entry false policyextraL640k16h16 16 16 31911 22293 4 717748 0 13793 = true := by
  decide +kernel

private theorem partextraL640k16h16_34 : entry false policyextraL640k16h16 16 16 22293 495 4 600434 0 13793 = true := by
  decide +kernel

private theorem partextraL640k16h16_35 : entry false policyextraL640k16h16 16 16 495 0 2 92196 0 13793 = true := by
  decide +kernel

private theorem partextraL640k16h16_36 : entry false policyextraL640k16h16 16 16 39413 37025 4 752608 13793 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_37 : entry false policyextraL640k16h16 16 16 37025 31861 4 725638 13793 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_38 : entry false policyextraL640k16h16 16 16 31861 20491 4 663396 13793 27587 = true := by
  decide +kernel

private theorem partextraL640k16h16_39 : entry false policyextraL640k16h16 16 16 20491 0 3 497984 13793 27587 = true := by
  decide +kernel

private theorem chainextraL640k16h16_29 : ChainAt false policyextraL640k16h16 16 16 39413 0 27587 :=
  ChainAt.split (mid:=13793) (ChainAt.cons partextraL640k16h16_30 (ChainAt.cons partextraL640k16h16_31 (ChainAt.cons partextraL640k16h16_32 (ChainAt.cons partextraL640k16h16_33 (ChainAt.cons partextraL640k16h16_34 (ChainAt.endAt partextraL640k16h16_35)))))) (ChainAt.cons partextraL640k16h16_36 (ChainAt.cons partextraL640k16h16_37 (ChainAt.cons partextraL640k16h16_38 (ChainAt.endAt partextraL640k16h16_39))))

private theorem chainextraL640k16h16_27 : ChainAt false policyextraL640k16h16 16 16 40147 0 27587 :=
  ChainAt.cons partextraL640k16h16_27 (ChainAt.cons partextraL640k16h16_28 (chainextraL640k16h16_29))

private theorem partextraL640k16h16_40 : entry false policyextraL640k16h16 16 16 43868 41798 4 754247 27587 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_41 : entry false policyextraL640k16h16 16 16 41798 40507 4 730027 27587 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_42 : entry false policyextraL640k16h16 16 16 40507 38494 4 714470 27587 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_43 : entry false policyextraL640k16h16 16 16 38494 34080 4 689448 27587 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_44 : entry false policyextraL640k16h16 16 16 34080 24286 4 630764 27587 55174 = true := by
  decide +kernel

private theorem partextraL640k16h16_45 : entry false policyextraL640k16h16 16 16 24286 1041 4 471804 27587 55174 = true := by
  decide +kernel

private theorem chainextraL640k16h16_46 : ChainAt false policyextraL640k16h16 16 16 1041 27587 55174 :=
  ChainAt.close (by decide +kernel : min 55174 (Maple.exteriorCost 1041) < 27587)

private theorem chainextraL640k16h16_43 : ChainAt false policyextraL640k16h16 16 16 38494 27587 55174 :=
  ChainAt.cons partextraL640k16h16_43 (ChainAt.cons partextraL640k16h16_44 (ChainAt.cons partextraL640k16h16_45 (chainextraL640k16h16_46)))

private theorem chainextraL640k16h16_23 : ChainAt false policyextraL640k16h16 16 16 43868 0 55174 :=
  ChainAt.split (mid:=27587) (ChainAt.cons partextraL640k16h16_24 (ChainAt.cons partextraL640k16h16_25 (ChainAt.cons partextraL640k16h16_26 (chainextraL640k16h16_27)))) (ChainAt.cons partextraL640k16h16_40 (ChainAt.cons partextraL640k16h16_41 (ChainAt.cons partextraL640k16h16_42 (chainextraL640k16h16_43))))

private theorem partextraL640k16h16_47 : entry false policyextraL640k16h16 16 16 52130 47985 4 749839 55174 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_48 : entry false policyextraL640k16h16 16 16 47985 44536 4 695395 55174 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_49 : entry false policyextraL640k16h16 16 16 44536 40989 5 645867 55174 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_50 : entry false policyextraL640k16h16 16 16 40989 35381 4 589584 55174 1000000 = true := by
  decide +kernel

private theorem partextraL640k16h16_51 : entry false policyextraL640k16h16 16 16 35381 21468 4 483522 55174 1000000 = true := by
  decide +kernel

private theorem chainextraL640k16h16_52 : ChainAt false policyextraL640k16h16 16 16 21468 55174 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 21468) < 55174)

private theorem chainextraL640k16h16_16 : ChainAt false policyextraL640k16h16 16 16 52130 0 1000000 :=
  ChainAt.split (mid:=55174) (ChainAt.cons partextraL640k16h16_17 (ChainAt.cons partextraL640k16h16_18 (ChainAt.cons partextraL640k16h16_19 (ChainAt.cons partextraL640k16h16_20 (ChainAt.cons partextraL640k16h16_21 (ChainAt.cons partextraL640k16h16_22 (chainextraL640k16h16_23))))))) (ChainAt.cons partextraL640k16h16_47 (ChainAt.cons partextraL640k16h16_48 (ChainAt.cons partextraL640k16h16_49 (ChainAt.cons partextraL640k16h16_50 (ChainAt.cons partextraL640k16h16_51 (chainextraL640k16h16_52))))))

private theorem chainextraL640k16h16_13 : ChainAt false policyextraL640k16h16 16 16 53309 0 1000000 :=
  ChainAt.cons partextraL640k16h16_13 (ChainAt.cons partextraL640k16h16_14 (ChainAt.cons partextraL640k16h16_15 (chainextraL640k16h16_16)))

private theorem coverextraL640k16h16 : Covers false policyextraL640k16h16 16 16 :=
  ChainAt.cons partextraL640k16h16_0 (ChainAt.cons partextraL640k16h16_1 (ChainAt.cons partextraL640k16h16_2 (ChainAt.cons partextraL640k16h16_3 (ChainAt.cons partextraL640k16h16_4 (ChainAt.cons partextraL640k16h16_5 (ChainAt.cons partextraL640k16h16_6 (ChainAt.cons partextraL640k16h16_7 (ChainAt.cons partextraL640k16h16_8 (ChainAt.cons partextraL640k16h16_9 (ChainAt.cons partextraL640k16h16_10 (ChainAt.cons partextraL640k16h16_11 (ChainAt.cons partextraL640k16h16_12 (chainextraL640k16h16_13)))))))))))))

theorem rangeextraL640k16h16 : Section 640 646 16 16 :=
  section_of (p:=9186) (u:=99945) (P:=37486) coverextraL640k16h16 tollextraL640k16h16 gainextraL640k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
