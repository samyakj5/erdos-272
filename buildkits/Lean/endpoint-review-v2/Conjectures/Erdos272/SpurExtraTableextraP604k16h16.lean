module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP604k16h16 : Mid.Policy := ⟨604, 631, 29, 16, 9569, 97139, false⟩

private theorem gainextraP604k16h16 : WorstPoint.Gram.checkGain false 16 33317 604 28 = true := by
  decide +kernel

private theorem tollextraP604k16h16 : WorstPoint.crestToll policyextraP604k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP604k16h16_0 : entry false policyextraP604k16h16 16 16 254000 161540 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_1 : entry false policyextraP604k16h16 16 16 161540 133465 3 1611683 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_2 : entry false policyextraP604k16h16 16 16 133465 120256 4 1465317 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_3 : entry false policyextraP604k16h16 16 16 120256 104510 4 1391119 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_4 : entry false policyextraP604k16h16 16 16 104510 90685 4 1297123 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_5 : entry false policyextraP604k16h16 16 16 90685 80544 4 1208561 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_6 : entry false policyextraP604k16h16 16 16 80544 73460 4 1139213 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_7 : entry false policyextraP604k16h16 16 16 73460 68601 4 1088143 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_8 : entry false policyextraP604k16h16 16 16 68601 65165 4 1051673 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_9 : entry false policyextraP604k16h16 16 16 65165 62808 4 1025099 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_10 : entry false policyextraP604k16h16 16 16 62808 61129 4 1006463 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_11 : entry false policyextraP604k16h16 16 16 61129 60013 4 992973 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_12 : entry false policyextraP604k16h16 16 16 60013 59161 4 983905 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_13 : entry false policyextraP604k16h16 16 16 59161 58555 4 976923 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_14 : entry false policyextraP604k16h16 16 16 58555 58111 4 971927 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_15 : entry false policyextraP604k16h16 16 16 58111 57820 4 968251 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_17 : entry false policyextraP604k16h16 16 16 57820 53937 4 965833 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_18 : entry false policyextraP604k16h16 16 16 53937 51690 4 932975 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_19 : entry false policyextraP604k16h16 16 16 51690 50359 4 913419 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_20 : entry false policyextraP604k16h16 16 16 50359 49672 4 901635 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_21 : entry false policyextraP604k16h16 16 16 49672 49297 4 895491 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_22 : entry false policyextraP604k16h16 16 16 49297 48933 5 892119 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_23 : entry false policyextraP604k16h16 16 16 48933 48680 5 888835 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_24 : entry false policyextraP604k16h16 16 16 48680 48426 5 886543 0 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_26 : entry false policyextraP604k16h16 16 16 48426 46080 5 884239 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_27 : entry false policyextraP604k16h16 16 16 46080 44293 5 862653 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_28 : entry false policyextraP604k16h16 16 16 44293 42848 5 845839 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_29 : entry false policyextraP604k16h16 16 16 42848 41752 5 831993 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_30 : entry false policyextraP604k16h16 16 16 41752 40814 5 821335 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_31 : entry false policyextraP604k16h16 16 16 40814 40096 5 812101 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_32 : entry false policyextraP604k16h16 16 16 40096 39534 5 804961 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_33 : entry false policyextraP604k16h16 16 16 39534 39013 5 799329 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_34 : entry false policyextraP604k16h16 16 16 39013 38212 4 930465724534 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_35 : entry false policyextraP604k16h16 16 16 38212 36786 4 934161720076 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_36 : entry false policyextraP604k16h16 16 16 36786 34300 4 940757711944 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_37 : entry false policyextraP604k16h16 16 16 34300 29951 4 952319697130 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_38 : entry false policyextraP604k16h16 16 16 29951 21385 4 696256 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_39 : entry false policyextraP604k16h16 16 16 21385 2181 4 588946 0 30808 = true := by
  decide +kernel

private theorem partextraP604k16h16_40 : entry false policyextraP604k16h16 16 16 2181 0 2 190806 0 30808 = true := by
  decide +kernel

private theorem chainextraP604k16h16_27 : ChainAt false policyextraP604k16h16 16 16 46080 0 30808 :=
  ChainAt.cons partextraP604k16h16_27 (ChainAt.cons partextraP604k16h16_28 (ChainAt.cons partextraP604k16h16_29 (ChainAt.cons partextraP604k16h16_30 (ChainAt.cons partextraP604k16h16_31 (ChainAt.cons partextraP604k16h16_32 (ChainAt.cons partextraP604k16h16_33 (ChainAt.cons partextraP604k16h16_34 (ChainAt.cons partextraP604k16h16_35 (ChainAt.cons partextraP604k16h16_36 (ChainAt.cons partextraP604k16h16_37 (ChainAt.cons partextraP604k16h16_38 (ChainAt.cons partextraP604k16h16_39 (ChainAt.endAt partextraP604k16h16_40)))))))))))))

private theorem partextraP604k16h16_41 : entry false policyextraP604k16h16 16 16 48426 45735 5 795103 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_42 : entry false policyextraP604k16h16 16 16 45735 43498 5 764969 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_43 : entry false policyextraP604k16h16 16 16 43498 41565 5 738893 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_44 : entry false policyextraP604k16h16 16 16 41565 39783 5 715519 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_45 : entry false policyextraP604k16h16 16 16 39783 38365 5 693201 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_46 : entry false policyextraP604k16h16 16 16 38365 37117 5 674857 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_47 : entry false policyextraP604k16h16 16 16 37117 34827 4 658242 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_48 : entry false policyextraP604k16h16 16 16 34827 29914 4 626478 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_49 : entry false policyextraP604k16h16 16 16 29914 18841 4 551370 30808 61617 = true := by
  decide +kernel

private theorem partextraP604k16h16_50 : entry false policyextraP604k16h16 16 16 18841 0 3 308080 30808 61617 = true := by
  decide +kernel

private theorem chainextraP604k16h16_42 : ChainAt false policyextraP604k16h16 16 16 45735 30808 61617 :=
  ChainAt.cons partextraP604k16h16_42 (ChainAt.cons partextraP604k16h16_43 (ChainAt.cons partextraP604k16h16_44 (ChainAt.cons partextraP604k16h16_45 (ChainAt.cons partextraP604k16h16_46 (ChainAt.cons partextraP604k16h16_47 (ChainAt.cons partextraP604k16h16_48 (ChainAt.cons partextraP604k16h16_49 (ChainAt.endAt partextraP604k16h16_50))))))))

private theorem chainextraP604k16h16_25 : ChainAt false policyextraP604k16h16 16 16 48426 0 61617 :=
  ChainAt.split (mid:=30808) (ChainAt.cons partextraP604k16h16_26 (chainextraP604k16h16_27)) (ChainAt.cons partextraP604k16h16_41 (chainextraP604k16h16_42))

private theorem partextraP604k16h16_51 : entry false policyextraP604k16h16 16 16 57820 54096 4 796093 61617 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_52 : entry false policyextraP604k16h16 16 16 54096 50753 5 749961 61617 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_53 : entry false policyextraP604k16h16 16 16 50753 47119 5 705421 61617 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_54 : entry false policyextraP604k16h16 16 16 47119 43052 5 652741 61617 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_55 : entry false policyextraP604k16h16 16 16 43052 38434 5 586673 61617 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_56 : entry false policyextraP604k16h16 16 16 38434 32747 5 497633 61617 1000000 = true := by
  decide +kernel

private theorem partextraP604k16h16_57 : entry false policyextraP604k16h16 16 16 32747 18618 4 719225061406 61617 1000000 = true := by
  decide +kernel

private theorem chainextraP604k16h16_58 : ChainAt false policyextraP604k16h16 16 16 18618 61617 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18618) < 61617)

private theorem chainextraP604k16h16_16 : ChainAt false policyextraP604k16h16 16 16 57820 0 1000000 :=
  ChainAt.split (mid:=61617) (ChainAt.cons partextraP604k16h16_17 (ChainAt.cons partextraP604k16h16_18 (ChainAt.cons partextraP604k16h16_19 (ChainAt.cons partextraP604k16h16_20 (ChainAt.cons partextraP604k16h16_21 (ChainAt.cons partextraP604k16h16_22 (ChainAt.cons partextraP604k16h16_23 (ChainAt.cons partextraP604k16h16_24 (chainextraP604k16h16_25))))))))) (ChainAt.cons partextraP604k16h16_51 (ChainAt.cons partextraP604k16h16_52 (ChainAt.cons partextraP604k16h16_53 (ChainAt.cons partextraP604k16h16_54 (ChainAt.cons partextraP604k16h16_55 (ChainAt.cons partextraP604k16h16_56 (ChainAt.cons partextraP604k16h16_57 (chainextraP604k16h16_58))))))))

private theorem chainextraP604k16h16_13 : ChainAt false policyextraP604k16h16 16 16 59161 0 1000000 :=
  ChainAt.cons partextraP604k16h16_13 (ChainAt.cons partextraP604k16h16_14 (ChainAt.cons partextraP604k16h16_15 (chainextraP604k16h16_16)))

private theorem coverextraP604k16h16 : Covers false policyextraP604k16h16 16 16 :=
  ChainAt.cons partextraP604k16h16_0 (ChainAt.cons partextraP604k16h16_1 (ChainAt.cons partextraP604k16h16_2 (ChainAt.cons partextraP604k16h16_3 (ChainAt.cons partextraP604k16h16_4 (ChainAt.cons partextraP604k16h16_5 (ChainAt.cons partextraP604k16h16_6 (ChainAt.cons partextraP604k16h16_7 (ChainAt.cons partextraP604k16h16_8 (ChainAt.cons partextraP604k16h16_9 (ChainAt.cons partextraP604k16h16_10 (ChainAt.cons partextraP604k16h16_11 (ChainAt.cons partextraP604k16h16_12 (chainextraP604k16h16_13)))))))))))))

theorem rangeextraP604k16h16 : Section false 604 631 16 16 :=
  section_of (k:=16) (H:=16) (N:=604) (M:=631) (p:=9569) (u:=97139) (P:=33317) coverextraP604k16h16 tollextraP604k16h16 gainextraP604k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
