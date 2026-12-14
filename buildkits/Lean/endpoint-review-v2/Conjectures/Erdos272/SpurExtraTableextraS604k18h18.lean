module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 604 to 631, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS604k18h18 : Mid.Policy := ⟨604, 631, 29, 18, 10774, 101895, false⟩

private theorem gainextraS604k18h18 : WorstPoint.Gram.checkGain true 18 45321 604 28 = true := by
  decide +kernel

private theorem tollextraS604k18h18 : WorstPoint.crestToll policyextraS604k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS604k18h18_0 : entry true policyextraS604k18h18 18 18 254000 165378 5 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_1 : entry true policyextraS604k18h18 18 18 165378 147805 4 1630669 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_2 : entry true policyextraS604k18h18 18 18 147805 139323 5 1541819 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_3 : entry true policyextraS604k18h18 18 18 139323 134747 5 1497041 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_4 : entry true policyextraS604k18h18 18 18 134747 132246 5 1472319 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_5 : entry true policyextraS604k18h18 18 18 132246 130643 5 1458627 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_6 : entry true policyextraS604k18h18 18 18 130643 129824 5 1449785 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_7 : entry true policyextraS604k18h18 18 18 129824 129390 5 1445245 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_8 : entry true policyextraS604k18h18 18 18 129390 129166 5 1442835 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_10 : entry true policyextraS604k18h18 18 18 129166 118014 5 1441589 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_11 : entry true policyextraS604k18h18 18 18 118014 106576 5 1378129 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_12 : entry true policyextraS604k18h18 18 18 106576 99040 5 1309841 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_13 : entry true policyextraS604k18h18 18 18 99040 94605 5 1262827 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_14 : entry true policyextraS604k18h18 18 18 94605 92226 5 1234319 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_15 : entry true policyextraS604k18h18 18 18 92226 90948 5 1218751 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_16 : entry true policyextraS604k18h18 18 18 90948 90225 5 1210305 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_17 : entry true policyextraS604k18h18 18 18 90225 89859 5 1205501 0 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_19 : entry true policyextraS604k18h18 18 18 89859 84735 5 647401850460 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_20 : entry true policyextraS604k18h18 18 18 84735 78537 5 667805836176 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_21 : entry true policyextraS604k18h18 18 18 78537 71249 5 692767817746 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_22 : entry true policyextraS604k18h18 18 18 71249 62718 5 722529794230 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_23 : entry true policyextraS604k18h18 18 18 62718 51820 5 1005744 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_24 : entry true policyextraS604k18h18 18 18 51820 36137 5 914562 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_25 : entry true policyextraS604k18h18 18 18 36137 12811 4 764390 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_26 : entry true policyextraS604k18h18 18 18 12811 0 2 456744 0 76194 = true := by
  decide +kernel

private theorem partextraS604k18h18_27 : entry true policyextraS604k18h18 18 18 89859 86562 5 1079111 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_28 : entry true policyextraS604k18h18 18 18 86562 84668 5 1050069 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_29 : entry true policyextraS604k18h18 18 18 84668 83418 5 1032951 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_30 : entry true policyextraS604k18h18 18 18 83418 82721 5 1021467 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_31 : entry true policyextraS604k18h18 18 18 82721 82336 5 1014997 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_32 : entry true policyextraS604k18h18 18 18 82336 82062 5 1011402 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_33 : entry true policyextraS604k18h18 18 18 82062 81695 5 1008834 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_34 : entry true policyextraS604k18h18 18 18 81695 81195 5 1005382 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_35 : entry true policyextraS604k18h18 18 18 81195 80533 5 1000658 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_36 : entry true policyextraS604k18h18 18 18 80533 79559 5 994362 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_37 : entry true policyextraS604k18h18 18 18 79559 78210 5 985010 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_38 : entry true policyextraS604k18h18 18 18 78210 76381 5 971882 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_39 : entry true policyextraS604k18h18 18 18 76381 73881 5 953738 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_40 : entry true policyextraS604k18h18 18 18 73881 70439 5 928248 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_41 : entry true policyextraS604k18h18 18 18 70439 65678 5 891708 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_42 : entry true policyextraS604k18h18 18 18 65678 58008 5 837944 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_43 : entry true policyextraS604k18h18 18 18 58008 45151 5 741024 76194 152388 = true := by
  decide +kernel

private theorem partextraS604k18h18_44 : entry true policyextraS604k18h18 18 18 45151 21889 5 525288 76194 152388 = true := by
  decide +kernel

private theorem chainextraS604k18h18_45 : ChainAt true policyextraS604k18h18 18 18 21889 76194 152388 :=
  ChainAt.close (by decide +kernel : min 152388 (Maple.exteriorCost 21889) < 76194)

private theorem chainextraS604k18h18_35 : ChainAt true policyextraS604k18h18 18 18 81195 76194 152388 :=
  ChainAt.cons partextraS604k18h18_35 (ChainAt.cons partextraS604k18h18_36 (ChainAt.cons partextraS604k18h18_37 (ChainAt.cons partextraS604k18h18_38 (ChainAt.cons partextraS604k18h18_39 (ChainAt.cons partextraS604k18h18_40 (ChainAt.cons partextraS604k18h18_41 (ChainAt.cons partextraS604k18h18_42 (ChainAt.cons partextraS604k18h18_43 (ChainAt.cons partextraS604k18h18_44 (chainextraS604k18h18_45))))))))))

private theorem chainextraS604k18h18_18 : ChainAt true policyextraS604k18h18 18 18 89859 0 152388 :=
  ChainAt.split (mid:=76194) (ChainAt.cons partextraS604k18h18_19 (ChainAt.cons partextraS604k18h18_20 (ChainAt.cons partextraS604k18h18_21 (ChainAt.cons partextraS604k18h18_22 (ChainAt.cons partextraS604k18h18_23 (ChainAt.cons partextraS604k18h18_24 (ChainAt.cons partextraS604k18h18_25 (ChainAt.endAt partextraS604k18h18_26)))))))) (ChainAt.cons partextraS604k18h18_27 (ChainAt.cons partextraS604k18h18_28 (ChainAt.cons partextraS604k18h18_29 (ChainAt.cons partextraS604k18h18_30 (ChainAt.cons partextraS604k18h18_31 (ChainAt.cons partextraS604k18h18_32 (ChainAt.cons partextraS604k18h18_33 (ChainAt.cons partextraS604k18h18_34 (chainextraS604k18h18_35)))))))))

private theorem chainextraS604k18h18_13 : ChainAt true policyextraS604k18h18 18 18 99040 0 152388 :=
  ChainAt.cons partextraS604k18h18_13 (ChainAt.cons partextraS604k18h18_14 (ChainAt.cons partextraS604k18h18_15 (ChainAt.cons partextraS604k18h18_16 (ChainAt.cons partextraS604k18h18_17 (chainextraS604k18h18_18)))))

private theorem partextraS604k18h18_46 : entry true policyextraS604k18h18 18 18 129166 114983 5 1278541 152388 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_47 : entry true policyextraS604k18h18 18 18 114983 103822 5 1153475 152388 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_48 : entry true policyextraS604k18h18 18 18 103822 94788 5 1040171 152388 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_49 : entry true policyextraS604k18h18 18 18 94788 87250 5 933591 152388 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_50 : entry true policyextraS604k18h18 18 18 87250 80576 5 828185 152388 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_51 : entry true policyextraS604k18h18 18 18 80576 73747 5 126154838664 152388 1000000 = true := by
  decide +kernel

private theorem partextraS604k18h18_52 : entry true policyextraS604k18h18 18 18 73747 59321 5 151908692496 152388 1000000 = true := by
  decide +kernel

private theorem chainextraS604k18h18_53 : ChainAt true policyextraS604k18h18 18 18 59321 152388 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 59321) < 152388)

private theorem chainextraS604k18h18_49 : ChainAt true policyextraS604k18h18 18 18 94788 152388 1000000 :=
  ChainAt.cons partextraS604k18h18_49 (ChainAt.cons partextraS604k18h18_50 (ChainAt.cons partextraS604k18h18_51 (ChainAt.cons partextraS604k18h18_52 (chainextraS604k18h18_53))))

private theorem chainextraS604k18h18_9 : ChainAt true policyextraS604k18h18 18 18 129166 0 1000000 :=
  ChainAt.split (mid:=152388) (ChainAt.cons partextraS604k18h18_10 (ChainAt.cons partextraS604k18h18_11 (ChainAt.cons partextraS604k18h18_12 (chainextraS604k18h18_13)))) (ChainAt.cons partextraS604k18h18_46 (ChainAt.cons partextraS604k18h18_47 (ChainAt.cons partextraS604k18h18_48 (chainextraS604k18h18_49))))

private theorem coverextraS604k18h18 : Covers true policyextraS604k18h18 18 18 :=
  ChainAt.cons partextraS604k18h18_0 (ChainAt.cons partextraS604k18h18_1 (ChainAt.cons partextraS604k18h18_2 (ChainAt.cons partextraS604k18h18_3 (ChainAt.cons partextraS604k18h18_4 (ChainAt.cons partextraS604k18h18_5 (ChainAt.cons partextraS604k18h18_6 (ChainAt.cons partextraS604k18h18_7 (ChainAt.cons partextraS604k18h18_8 (chainextraS604k18h18_9)))))))))

theorem rangeextraS604k18h18 : Section true 604 631 18 18 :=
  section_of (k:=18) (H:=18) (N:=604) (M:=631) (p:=10774) (u:=101895) (P:=45321) coverextraS604k18h18 tollextraS604k18h18 gainextraS604k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
