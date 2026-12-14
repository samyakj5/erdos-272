module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 640 to 646, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL640k18h18 : Mid.Policy := ⟨640, 646, 8, 5, 9837, 102122, false⟩

private theorem gainL640k18h18 : WorstPoint.Gram.checkGain true 17 43110 640 7 = true := by
  decide +kernel

private theorem tollL640k18h18 : WorstPoint.hitToll policyL640k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL640k18h18_0 : entry false policyL640k18h18 18 18 254000 151772 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_1 : entry false policyL640k18h18 18 18 151772 132564 4 1561519 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_2 : entry false policyL640k18h18 18 18 132564 122876 4 1459575 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_3 : entry false policyL640k18h18 18 18 122876 112981 4 1405349 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_4 : entry false policyL640k18h18 18 18 112981 105215 4 1347707 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_5 : entry false policyL640k18h18 18 18 105215 100379 4 1300677 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_6 : entry false policyL640k18h18 18 18 100379 97407 4 1270507 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_7 : entry false policyL640k18h18 18 18 97407 95031 5 1251605 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_8 : entry false policyL640k18h18 18 18 95031 93395 5 1236285 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_9 : entry false policyL640k18h18 18 18 93395 92244 5 1225625 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_10 : entry false policyL640k18h18 18 18 92244 91435 5 1218069 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_11 : entry false policyL640k18h18 18 18 91435 90690 5 1212731 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_12 : entry false policyL640k18h18 18 18 90690 90184 5 1207793 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_13 : entry false policyL640k18h18 18 18 90184 89765 5 1204429 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_14 : entry false policyL640k18h18 18 18 89765 89494 5 1201635 0 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_16 : entry false policyL640k18h18 18 18 89494 83780 5 1199823 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_17 : entry false policyL640k18h18 18 18 83780 80103 5 1160993 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_18 : entry false policyL640k18h18 18 18 80103 77969 5 1135301 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_19 : entry false policyL640k18h18 18 18 77969 76654 5 1120119 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_20 : entry false policyL640k18h18 18 18 76654 75665 5 1110661 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_21 : entry false policyL640k18h18 18 18 75665 75000 5 1103493 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_22 : entry false policyL640k18h18 18 18 75000 74627 5 1098647 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_23 : entry false policyL640k18h18 18 18 74627 74389 5 1095919 0 99368 = true := by
  decide +kernel

private theorem partL640k18h18_25 : entry false policyL640k18h18 18 18 74389 71350 5 1094175 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_26 : entry false policyL640k18h18 18 18 71350 69508 5 1071659 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_27 : entry false policyL640k18h18 18 18 69508 68226 5 1057777 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_28 : entry false policyL640k18h18 18 18 68226 67451 5 1048007 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_29 : entry false policyL640k18h18 18 18 67451 66390 4 1042054 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_30 : entry false policyL640k18h18 18 18 66390 64664 4 1033852 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_31 : entry false policyL640k18h18 18 18 64664 61809 4 1020366 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_32 : entry false policyL640k18h18 18 18 61809 57124 4 997658 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_33 : entry false policyL640k18h18 18 18 57124 49373 4 959226 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_34 : entry false policyL640k18h18 18 18 49373 36350 4 892002 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_35 : entry false policyL640k18h18 18 18 36350 13691 4 765828 0 49684 = true := by
  decide +kernel

private theorem partL640k18h18_36 : entry false policyL640k18h18 18 18 13691 0 2 471236 0 49684 = true := by
  decide +kernel

private theorem chainL640k18h18_27 : ChainAt false policyL640k18h18 18 18 69508 0 49684 :=
  ChainAt.cons partL640k18h18_27 (ChainAt.cons partL640k18h18_28 (ChainAt.cons partL640k18h18_29 (ChainAt.cons partL640k18h18_30 (ChainAt.cons partL640k18h18_31 (ChainAt.cons partL640k18h18_32 (ChainAt.cons partL640k18h18_33 (ChainAt.cons partL640k18h18_34 (ChainAt.cons partL640k18h18_35 (ChainAt.endAt partL640k18h18_36)))))))))

private theorem partL640k18h18_37 : entry false policyL640k18h18 18 18 74389 71555 5 998463 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_38 : entry false policyL640k18h18 18 18 71555 69733 5 972789 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_39 : entry false policyL640k18h18 18 18 69733 68196 5 955875 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_40 : entry false policyL640k18h18 18 18 68196 67226 5 941341 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_41 : entry false policyL640k18h18 18 18 67226 66575 4 932038 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_42 : entry false policyL640k18h18 18 18 66575 65548 4 925734 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_43 : entry false policyL640k18h18 18 18 65548 63873 4 915692 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_44 : entry false policyL640k18h18 18 18 63873 61121 4 899042 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_45 : entry false policyL640k18h18 18 18 61121 56591 4 870904 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_46 : entry false policyL640k18h18 18 18 56591 49147 4 822192 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_47 : entry false policyL640k18h18 18 18 49147 36722 4 734038 49684 99368 = true := by
  decide +kernel

private theorem partL640k18h18_48 : entry false policyL640k18h18 18 18 36722 12981 4 549732 49684 99368 = true := by
  decide +kernel

private theorem chainL640k18h18_49 : ChainAt false policyL640k18h18 18 18 12981 49684 99368 :=
  ChainAt.close (by decide +kernel : min 99368 (Maple.exteriorCost 12981) < 49684)

private theorem chainL640k18h18_39 : ChainAt false policyL640k18h18 18 18 69733 49684 99368 :=
  ChainAt.cons partL640k18h18_39 (ChainAt.cons partL640k18h18_40 (ChainAt.cons partL640k18h18_41 (ChainAt.cons partL640k18h18_42 (ChainAt.cons partL640k18h18_43 (ChainAt.cons partL640k18h18_44 (ChainAt.cons partL640k18h18_45 (ChainAt.cons partL640k18h18_46 (ChainAt.cons partL640k18h18_47 (ChainAt.cons partL640k18h18_48 (chainL640k18h18_49))))))))))

private theorem chainL640k18h18_24 : ChainAt false policyL640k18h18 18 18 74389 0 99368 :=
  ChainAt.split (mid:=49684) (ChainAt.cons partL640k18h18_25 (ChainAt.cons partL640k18h18_26 (chainL640k18h18_27))) (ChainAt.cons partL640k18h18_37 (ChainAt.cons partL640k18h18_38 (chainL640k18h18_39)))

private theorem partL640k18h18_50 : entry false policyL640k18h18 18 18 89494 83957 5 1024407 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_51 : entry false policyL640k18h18 18 18 83957 79060 5 968661 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_52 : entry false policyL640k18h18 18 18 79060 74833 5 915739 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_53 : entry false policyL640k18h18 18 18 74833 70936 5 866679 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_54 : entry false policyL640k18h18 18 18 70936 67400 5 817997 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_55 : entry false policyL640k18h18 18 18 67400 63884 5 770227 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_56 : entry false policyL640k18h18 18 18 63884 59394 4 718364 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_57 : entry false policyL640k18h18 18 18 59394 50889 5 643362 99368 1000000 = true := by
  decide +kernel

private theorem partL640k18h18_58 : entry false policyL640k18h18 18 18 50889 32638 5 444374 99368 1000000 = true := by
  decide +kernel

private theorem chainL640k18h18_59 : ChainAt false policyL640k18h18 18 18 32638 99368 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 32638) < 99368)

private theorem chainL640k18h18_15 : ChainAt false policyL640k18h18 18 18 89494 0 1000000 :=
  ChainAt.split (mid:=99368) (ChainAt.cons partL640k18h18_16 (ChainAt.cons partL640k18h18_17 (ChainAt.cons partL640k18h18_18 (ChainAt.cons partL640k18h18_19 (ChainAt.cons partL640k18h18_20 (ChainAt.cons partL640k18h18_21 (ChainAt.cons partL640k18h18_22 (ChainAt.cons partL640k18h18_23 (chainL640k18h18_24))))))))) (ChainAt.cons partL640k18h18_50 (ChainAt.cons partL640k18h18_51 (ChainAt.cons partL640k18h18_52 (ChainAt.cons partL640k18h18_53 (ChainAt.cons partL640k18h18_54 (ChainAt.cons partL640k18h18_55 (ChainAt.cons partL640k18h18_56 (ChainAt.cons partL640k18h18_57 (ChainAt.cons partL640k18h18_58 (chainL640k18h18_59))))))))))

private theorem chainL640k18h18_13 : ChainAt false policyL640k18h18 18 18 90184 0 1000000 :=
  ChainAt.cons partL640k18h18_13 (ChainAt.cons partL640k18h18_14 (chainL640k18h18_15))

private theorem coverL640k18h18 : Covers false policyL640k18h18 18 18 :=
  ChainAt.cons partL640k18h18_0 (ChainAt.cons partL640k18h18_1 (ChainAt.cons partL640k18h18_2 (ChainAt.cons partL640k18h18_3 (ChainAt.cons partL640k18h18_4 (ChainAt.cons partL640k18h18_5 (ChainAt.cons partL640k18h18_6 (ChainAt.cons partL640k18h18_7 (ChainAt.cons partL640k18h18_8 (ChainAt.cons partL640k18h18_9 (ChainAt.cons partL640k18h18_10 (ChainAt.cons partL640k18h18_11 (ChainAt.cons partL640k18h18_12 (chainL640k18h18_13)))))))))))))

theorem rangeL640k18h18 : Section 640 646 18 18 :=
  section_of (p:=9837) (u:=102122) (P:=43110) coverL640k18h18 tollL640k18h18 gainL640k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
