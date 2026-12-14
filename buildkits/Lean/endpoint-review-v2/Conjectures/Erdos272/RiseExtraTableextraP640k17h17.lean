module

public import Conjectures.Erdos272.RiseExtraForceChain

/-! Refined column bounds for boards 640 to 646, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
open Conjectures.Erdos272.ShortBound.RiseForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP640k17h17 : Mid.Policy := ⟨640, 646, 7, 4, 9618, 97944, false⟩

private theorem gainextraP640k17h17 : WorstPoint.Gram.checkGain false 17 36065 640 7 = true := by
  decide +kernel

private theorem tollextraP640k17h17 : WorstPoint.hitToll policyextraP640k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraP640k17h17_0 : entry false policyextraP640k17h17 17 17 254000 151565 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_1 : entry false policyextraP640k17h17 17 17 151565 125575 4 1560455 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_2 : entry false policyextraP640k17h17 17 17 125575 111517 4 1420665 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_3 : entry false policyextraP640k17h17 17 17 111517 95639 4 1338969 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_4 : entry false policyextraP640k17h17 17 17 95639 84898 4 1240225 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_5 : entry false policyextraP640k17h17 17 17 84898 78001 4 1168693 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_6 : entry false policyextraP640k17h17 17 17 78001 73206 4 1120349 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_7 : entry false policyextraP640k17h17 17 17 73206 70091 4 1085467 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_8 : entry false policyextraP640k17h17 17 17 70091 68141 4 1062191 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_9 : entry false policyextraP640k17h17 17 17 68141 66828 4 1047355 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_10 : entry false policyextraP640k17h17 17 17 66828 65975 4 1037247 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_11 : entry false policyextraP640k17h17 17 17 65975 65438 4 1030625 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_12 : entry false policyextraP640k17h17 17 17 65438 65078 4 1026437 0 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_14 : entry false policyextraP640k17h17 17 17 65078 61093 4 1023617 0 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_15 : entry false policyextraP640k17h17 17 17 61093 58970 4 991881 0 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_16 : entry false policyextraP640k17h17 17 17 58970 57853 4 974551 0 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_17 : entry false policyextraP640k17h17 17 17 57853 57133 4 965309 0 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_18 : entry false policyextraP640k17h17 17 17 57133 56760 4 959303 0 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_20 : entry false policyextraP640k17h17 17 17 56760 54630 4 956177 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_21 : entry false policyextraP640k17h17 17 17 54630 53475 4 938125 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_22 : entry false policyextraP640k17h17 17 17 53475 52724 5 928189 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_23 : entry false policyextraP640k17h17 17 17 52724 52205 5 921671 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_24 : entry false policyextraP640k17h17 17 17 52205 51728 5 917139 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_25 : entry false policyextraP640k17h17 17 17 51728 51352 5 912953 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_26 : entry false policyextraP640k17h17 17 17 51352 51092 5 909641 0 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_28 : entry false policyextraP640k17h17 17 17 51092 49651 5 907343 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_29 : entry false policyextraP640k17h17 17 17 49651 48563 5 894503 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_30 : entry false policyextraP640k17h17 17 17 48563 47395 4 884682 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_31 : entry false policyextraP640k17h17 17 17 47395 45154 4 874016 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_32 : entry false policyextraP640k17h17 17 17 45154 40887 4 853180 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_33 : entry false policyextraP640k17h17 17 17 40887 32544 4 812022 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_34 : entry false policyextraP640k17h17 17 17 32544 15971 4 724800 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_35 : entry false policyextraP640k17h17 17 17 15971 0 2 508706 0 17493 = true := by
  decide +kernel

private theorem partextraP640k17h17_36 : entry false policyextraP640k17h17 17 17 51092 49365 5 862053 17493 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_37 : entry false policyextraP640k17h17 17 17 49365 48048 5 845109 17493 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_38 : entry false policyextraP640k17h17 17 17 48048 45749 4 831942 17493 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_39 : entry false policyextraP640k17h17 17 17 45749 41358 4 808424 17493 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_40 : entry false policyextraP640k17h17 17 17 41358 32864 4 761380 17493 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_41 : entry false policyextraP640k17h17 17 17 32864 15863 4 660364 17493 34987 = true := by
  decide +kernel

private theorem partextraP640k17h17_42 : entry false policyextraP640k17h17 17 17 15863 0 2 377434 17493 34987 = true := by
  decide +kernel

private theorem chainextraP640k17h17_27 : ChainAt false policyextraP640k17h17 17 17 51092 0 34987 :=
  ChainAt.split (mid:=17493) (ChainAt.cons partextraP640k17h17_28 (ChainAt.cons partextraP640k17h17_29 (ChainAt.cons partextraP640k17h17_30 (ChainAt.cons partextraP640k17h17_31 (ChainAt.cons partextraP640k17h17_32 (ChainAt.cons partextraP640k17h17_33 (ChainAt.cons partextraP640k17h17_34 (ChainAt.endAt partextraP640k17h17_35)))))))) (ChainAt.cons partextraP640k17h17_36 (ChainAt.cons partextraP640k17h17_37 (ChainAt.cons partextraP640k17h17_38 (ChainAt.cons partextraP640k17h17_39 (ChainAt.cons partextraP640k17h17_40 (ChainAt.cons partextraP640k17h17_41 (ChainAt.endAt partextraP640k17h17_42)))))))

private theorem partextraP640k17h17_43 : entry false policyextraP640k17h17 17 17 56760 54509 5 868889 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_44 : entry false policyextraP640k17h17 17 17 54509 52748 5 845927 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_45 : entry false policyextraP640k17h17 17 17 52748 51404 5 827475 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_46 : entry false policyextraP640k17h17 17 17 51404 50224 5 813085 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_47 : entry false policyextraP640k17h17 17 17 50224 49243 5 800215 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_48 : entry false policyextraP640k17h17 17 17 49243 48164 4 789338 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_49 : entry false policyextraP640k17h17 17 17 48164 46095 4 777180 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_50 : entry false policyextraP640k17h17 17 17 46095 42080 4 753264 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_51 : entry false policyextraP640k17h17 17 17 42080 34259 4 704270 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_52 : entry false policyextraP640k17h17 17 17 34259 18433 4 595808 34987 69975 = true := by
  decide +kernel

private theorem partextraP640k17h17_53 : entry false policyextraP640k17h17 17 17 18433 0 2 214342 34987 69975 = true := by
  decide +kernel

private theorem chainextraP640k17h17_50 : ChainAt false policyextraP640k17h17 17 17 46095 34987 69975 :=
  ChainAt.cons partextraP640k17h17_50 (ChainAt.cons partextraP640k17h17_51 (ChainAt.cons partextraP640k17h17_52 (ChainAt.endAt partextraP640k17h17_53)))

private theorem chainextraP640k17h17_19 : ChainAt false policyextraP640k17h17 17 17 56760 0 69975 :=
  ChainAt.split (mid:=34987) (ChainAt.cons partextraP640k17h17_20 (ChainAt.cons partextraP640k17h17_21 (ChainAt.cons partextraP640k17h17_22 (ChainAt.cons partextraP640k17h17_23 (ChainAt.cons partextraP640k17h17_24 (ChainAt.cons partextraP640k17h17_25 (ChainAt.cons partextraP640k17h17_26 (chainextraP640k17h17_27)))))))) (ChainAt.cons partextraP640k17h17_43 (ChainAt.cons partextraP640k17h17_44 (ChainAt.cons partextraP640k17h17_45 (ChainAt.cons partextraP640k17h17_46 (ChainAt.cons partextraP640k17h17_47 (ChainAt.cons partextraP640k17h17_48 (ChainAt.cons partextraP640k17h17_49 (chainextraP640k17h17_50))))))))

private theorem partextraP640k17h17_54 : entry false policyextraP640k17h17 17 17 65078 61060 4 850989 69975 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_55 : entry false policyextraP640k17h17 17 17 61060 57777 5 804019 69975 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_56 : entry false policyextraP640k17h17 17 17 57777 54318 5 763005 69975 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_57 : entry false policyextraP640k17h17 17 17 54318 50731 5 716627 69975 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_58 : entry false policyextraP640k17h17 17 17 50731 46685 5 664191 69975 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_59 : entry false policyextraP640k17h17 17 17 46685 39824 4 597844 69975 1000000 = true := by
  decide +kernel

private theorem partextraP640k17h17_60 : entry false policyextraP640k17h17 17 17 39824 24494 4 454552 69975 1000000 = true := by
  decide +kernel

private theorem chainextraP640k17h17_61 : ChainAt false policyextraP640k17h17 17 17 24494 69975 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24494) < 69975)

private theorem chainextraP640k17h17_13 : ChainAt false policyextraP640k17h17 17 17 65078 0 1000000 :=
  ChainAt.split (mid:=69975) (ChainAt.cons partextraP640k17h17_14 (ChainAt.cons partextraP640k17h17_15 (ChainAt.cons partextraP640k17h17_16 (ChainAt.cons partextraP640k17h17_17 (ChainAt.cons partextraP640k17h17_18 (chainextraP640k17h17_19)))))) (ChainAt.cons partextraP640k17h17_54 (ChainAt.cons partextraP640k17h17_55 (ChainAt.cons partextraP640k17h17_56 (ChainAt.cons partextraP640k17h17_57 (ChainAt.cons partextraP640k17h17_58 (ChainAt.cons partextraP640k17h17_59 (ChainAt.cons partextraP640k17h17_60 (chainextraP640k17h17_61))))))))

private theorem coverextraP640k17h17 : Covers false policyextraP640k17h17 17 17 :=
  ChainAt.cons partextraP640k17h17_0 (ChainAt.cons partextraP640k17h17_1 (ChainAt.cons partextraP640k17h17_2 (ChainAt.cons partextraP640k17h17_3 (ChainAt.cons partextraP640k17h17_4 (ChainAt.cons partextraP640k17h17_5 (ChainAt.cons partextraP640k17h17_6 (ChainAt.cons partextraP640k17h17_7 (ChainAt.cons partextraP640k17h17_8 (ChainAt.cons partextraP640k17h17_9 (ChainAt.cons partextraP640k17h17_10 (ChainAt.cons partextraP640k17h17_11 (ChainAt.cons partextraP640k17h17_12 (chainextraP640k17h17_13)))))))))))))

theorem rangeextraP640k17h17 : Section false 640 646 17 17 :=
  section_of (p:=9618) (u:=97944) (P:=36065) coverextraP640k17h17 tollextraP640k17h17 gainextraP640k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
