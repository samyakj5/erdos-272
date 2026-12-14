module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 604 to 631, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS604k16h16 : Mid.Policy := ⟨604, 631, 29, 16, 10027, 99671, false⟩

private theorem gainextraS604k16h16 : WorstPoint.Gram.checkGain true 16 39707 604 28 = true := by
  decide +kernel

private theorem tollextraS604k16h16 : WorstPoint.crestToll policyextraS604k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS604k16h16_0 : entry true policyextraS604k16h16 16 16 254000 155368 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_1 : entry true policyextraS604k16h16 16 16 155368 132067 4 1580671 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_2 : entry true policyextraS604k16h16 16 16 132067 119175 4 1457643 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_3 : entry true policyextraS604k16h16 16 16 119175 103905 4 1384871 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_4 : entry true policyextraS604k16h16 16 16 103905 92353 4 1293373 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_5 : entry true policyextraS604k16h16 16 16 92353 84608 4 1219587 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_6 : entry true policyextraS604k16h16 16 16 84608 79484 4 1167501 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_7 : entry true policyextraS604k16h16 16 16 79484 76228 4 1131719 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_8 : entry true policyextraS604k16h16 16 16 76228 74228 4 1108379 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_9 : entry true policyextraS604k16h16 16 16 74228 72917 4 1093795 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_10 : entry true policyextraS604k16h16 16 16 72917 72077 4 1084127 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_11 : entry true policyextraS604k16h16 16 16 72077 71582 4 1077889 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_12 : entry true policyextraS604k16h16 16 16 71582 71302 4 1074195 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_14 : entry true policyextraS604k16h16 16 16 71302 66547 5 1072099 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_15 : entry true policyextraS604k16h16 16 16 66547 63325 5 1035871 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_16 : entry true policyextraS604k16h16 16 16 63325 61094 5 1010581 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_17 : entry true policyextraS604k16h16 16 16 61094 59615 5 992691 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_18 : entry true policyextraS604k16h16 16 16 59615 58563 5 980649 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_19 : entry true policyextraS604k16h16 16 16 58563 57756 5 971993 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_20 : entry true policyextraS604k16h16 16 16 57756 57174 5 965301 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_21 : entry true policyextraS604k16h16 16 16 57174 56816 5 960445 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_22 : entry true policyextraS604k16h16 16 16 56816 56587 5 957447 0 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_24 : entry true policyextraS604k16h16 16 16 56587 53989 5 955523 0 38636 = true := by
  decide +kernel

private theorem partextraS604k16h16_25 : entry true policyextraS604k16h16 16 16 53989 51339 4 854673788094 0 38636 = true := by
  decide +kernel

private theorem partextraS604k16h16_26 : entry true policyextraS604k16h16 16 16 51339 47282 4 866411776736 0 38636 = true := by
  decide +kernel

private theorem partextraS604k16h16_27 : entry true policyextraS604k16h16 16 16 47282 41068 4 884531758308 0 38636 = true := by
  decide +kernel

private theorem partextraS604k16h16_28 : entry true policyextraS604k16h16 16 16 41068 31546 4 912647727256 0 38636 = true := by
  decide +kernel

private theorem partextraS604k16h16_29 : entry true policyextraS604k16h16 16 16 31546 13172 4 714448 0 38636 = true := by
  decide +kernel

private theorem partextraS604k16h16_30 : entry true policyextraS604k16h16 16 16 13172 0 2 463078 0 38636 = true := by
  decide +kernel

private theorem chainextraS604k16h16_27 : ChainAt true policyextraS604k16h16 16 16 47282 0 38636 :=
  ChainAt.cons partextraS604k16h16_27 (ChainAt.cons partextraS604k16h16_28 (ChainAt.cons partextraS604k16h16_29 (ChainAt.endAt partextraS604k16h16_30)))

private theorem partextraS604k16h16_31 : entry true policyextraS604k16h16 16 16 56587 53814 5 857337 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_32 : entry true policyextraS604k16h16 16 16 53814 51849 5 828205 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_33 : entry true policyextraS604k16h16 16 16 51849 50230 5 806855 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_34 : entry true policyextraS604k16h16 16 16 50230 48220 4 722015510792 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_35 : entry true policyextraS604k16h16 16 16 48220 44607 4 765672 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_36 : entry true policyextraS604k16h16 16 16 44607 37647 4 722050 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_37 : entry true policyextraS604k16h16 16 16 37647 24036 4 628296 38636 77273 = true := by
  decide +kernel

private theorem partextraS604k16h16_38 : entry true policyextraS604k16h16 16 16 24036 0 3 366684 38636 77273 = true := by
  decide +kernel

private theorem chainextraS604k16h16_34 : ChainAt true policyextraS604k16h16 16 16 50230 38636 77273 :=
  ChainAt.cons partextraS604k16h16_34 (ChainAt.cons partextraS604k16h16_35 (ChainAt.cons partextraS604k16h16_36 (ChainAt.cons partextraS604k16h16_37 (ChainAt.endAt partextraS604k16h16_38))))

private theorem chainextraS604k16h16_23 : ChainAt true policyextraS604k16h16 16 16 56587 0 77273 :=
  ChainAt.split (mid:=38636) (ChainAt.cons partextraS604k16h16_24 (ChainAt.cons partextraS604k16h16_25 (ChainAt.cons partextraS604k16h16_26 (chainextraS604k16h16_27)))) (ChainAt.cons partextraS604k16h16_31 (ChainAt.cons partextraS604k16h16_32 (ChainAt.cons partextraS604k16h16_33 (chainextraS604k16h16_34))))

private theorem partextraS604k16h16_39 : entry true policyextraS604k16h16 16 16 71302 66265 5 897827 77273 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_40 : entry true policyextraS604k16h16 16 16 66265 61659 5 841147 77273 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_41 : entry true policyextraS604k16h16 16 16 61659 57198 5 784843 77273 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_42 : entry true policyextraS604k16h16 16 16 57198 52775 5 725001 77273 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_43 : entry true policyextraS604k16h16 16 16 52775 48201 5 658649 77273 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_44 : entry true policyextraS604k16h16 16 16 48201 41097 4 579162 77273 1000000 = true := by
  decide +kernel

private theorem partextraS604k16h16_45 : entry true policyextraS604k16h16 16 16 41097 24844 4 614741024788 77273 1000000 = true := by
  decide +kernel

private theorem chainextraS604k16h16_46 : ChainAt true policyextraS604k16h16 16 16 24844 77273 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24844) < 77273)

private theorem chainextraS604k16h16_13 : ChainAt true policyextraS604k16h16 16 16 71302 0 1000000 :=
  ChainAt.split (mid:=77273) (ChainAt.cons partextraS604k16h16_14 (ChainAt.cons partextraS604k16h16_15 (ChainAt.cons partextraS604k16h16_16 (ChainAt.cons partextraS604k16h16_17 (ChainAt.cons partextraS604k16h16_18 (ChainAt.cons partextraS604k16h16_19 (ChainAt.cons partextraS604k16h16_20 (ChainAt.cons partextraS604k16h16_21 (ChainAt.cons partextraS604k16h16_22 (chainextraS604k16h16_23)))))))))) (ChainAt.cons partextraS604k16h16_39 (ChainAt.cons partextraS604k16h16_40 (ChainAt.cons partextraS604k16h16_41 (ChainAt.cons partextraS604k16h16_42 (ChainAt.cons partextraS604k16h16_43 (ChainAt.cons partextraS604k16h16_44 (ChainAt.cons partextraS604k16h16_45 (chainextraS604k16h16_46))))))))

private theorem coverextraS604k16h16 : Covers true policyextraS604k16h16 16 16 :=
  ChainAt.cons partextraS604k16h16_0 (ChainAt.cons partextraS604k16h16_1 (ChainAt.cons partextraS604k16h16_2 (ChainAt.cons partextraS604k16h16_3 (ChainAt.cons partextraS604k16h16_4 (ChainAt.cons partextraS604k16h16_5 (ChainAt.cons partextraS604k16h16_6 (ChainAt.cons partextraS604k16h16_7 (ChainAt.cons partextraS604k16h16_8 (ChainAt.cons partextraS604k16h16_9 (ChainAt.cons partextraS604k16h16_10 (ChainAt.cons partextraS604k16h16_11 (ChainAt.cons partextraS604k16h16_12 (chainextraS604k16h16_13)))))))))))))

theorem rangeextraS604k16h16 : Section true 604 631 16 16 :=
  section_of (k:=16) (H:=16) (N:=604) (M:=631) (p:=10027) (u:=99671) (P:=39707) coverextraS604k16h16 tollextraS604k16h16 gainextraS604k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
