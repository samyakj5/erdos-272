module

public import Conjectures.Erdos272.RiseExtraForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
open Conjectures.Erdos272.ShortBound.RiseForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP661k17h17 : Mid.Policy := ⟨661, 689, 7, 4, 9436, 97126, false⟩

private theorem gainextraP661k17h17 : WorstPoint.Gram.checkGain false 17 35864 661 29 = true := by
  decide +kernel

private theorem tollextraP661k17h17 : WorstPoint.hitToll policyextraP661k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraP661k17h17_0 : entry false policyextraP661k17h17 17 17 254000 151821 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_1 : entry false policyextraP661k17h17 17 17 151821 124871 4 1561771 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_2 : entry false policyextraP661k17h17 17 17 124871 105926 4 1416685 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_3 : entry false policyextraP661k17h17 17 17 105926 90474 4 1305053 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_4 : entry false policyextraP661k17h17 17 17 90474 80153 4 1206357 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_5 : entry false policyextraP661k17h17 17 17 80153 73249 4 1135655 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_6 : entry false policyextraP661k17h17 17 17 73249 68488 4 1085785 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_7 : entry false policyextraP661k17h17 17 17 68488 65362 4 1050011 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_8 : entry false policyextraP661k17h17 17 17 65362 63304 4 1025841 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_9 : entry false policyextraP661k17h17 17 17 63304 61936 4 1009613 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_10 : entry false policyextraP661k17h17 17 17 61936 61049 4 998679 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_11 : entry false policyextraP661k17h17 17 17 61049 60497 4 991525 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_12 : entry false policyextraP661k17h17 17 17 60497 60076 4 987047 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_13 : entry false policyextraP661k17h17 17 17 60076 59802 4 983619 0 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_15 : entry false policyextraP661k17h17 17 17 59802 56075 4 981379 0 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_16 : entry false policyextraP661k17h17 17 17 56075 54080 4 950409 0 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_17 : entry false policyextraP661k17h17 17 17 54080 52868 4 933407 0 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_18 : entry false policyextraP661k17h17 17 17 52868 52249 4 922923 0 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_19 : entry false policyextraP661k17h17 17 17 52249 51879 4 917523 0 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_21 : entry false policyextraP661k17h17 17 17 51879 49812 4 914281 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_22 : entry false policyextraP661k17h17 17 17 49812 48608 5 895947 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_23 : entry false policyextraP661k17h17 17 17 48608 47626 5 885091 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_24 : entry false policyextraP661k17h17 17 17 47626 46829 5 876137 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_25 : entry false policyextraP661k17h17 17 17 46829 46259 5 868803 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_26 : entry false policyextraP661k17h17 17 17 46259 45857 5 863519 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_27 : entry false policyextraP661k17h17 17 17 45857 45528 5 859771 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_28 : entry false policyextraP661k17h17 17 17 45528 45213 5 856693 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_29 : entry false policyextraP661k17h17 17 17 45213 44946 5 853735 0 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_31 : entry false policyextraP661k17h17 17 17 44946 43607 5 851221 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_32 : entry false policyextraP661k17h17 17 17 43607 42537 5 838493 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_33 : entry false policyextraP661k17h17 17 17 42537 40515 4 828180 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_34 : entry false policyextraP661k17h17 17 17 40515 36444 4 808334 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_35 : entry false policyextraP661k17h17 17 17 36444 28202 4 766814 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_36 : entry false policyextraP661k17h17 17 17 28202 10967 4 674940 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_37 : entry false policyextraP661k17h17 17 17 10967 0 2 422094 0 15970 = true := by
  decide +kernel

private theorem partextraP661k17h17_38 : entry false policyextraP661k17h17 17 17 44946 43223 5 804815 15970 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_39 : entry false policyextraP661k17h17 17 17 43223 41198 4 786692 15970 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_40 : entry false policyextraP661k17h17 17 17 41198 37134 4 764818 15970 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_41 : entry false policyextraP661k17h17 17 17 37134 28955 4 718810 15970 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_42 : entry false policyextraP661k17h17 17 17 28955 11777 4 615262 15970 31941 = true := by
  decide +kernel

private theorem partextraP661k17h17_43 : entry false policyextraP661k17h17 17 17 11777 0 2 283520 15970 31941 = true := by
  decide +kernel

private theorem chainextraP661k17h17_30 : ChainAt false policyextraP661k17h17 17 17 44946 0 31941 :=
  ChainAt.split (mid:=15970) (ChainAt.cons partextraP661k17h17_31 (ChainAt.cons partextraP661k17h17_32 (ChainAt.cons partextraP661k17h17_33 (ChainAt.cons partextraP661k17h17_34 (ChainAt.cons partextraP661k17h17_35 (ChainAt.cons partextraP661k17h17_36 (ChainAt.endAt partextraP661k17h17_37))))))) (ChainAt.cons partextraP661k17h17_38 (ChainAt.cons partextraP661k17h17_39 (ChainAt.cons partextraP661k17h17_40 (ChainAt.cons partextraP661k17h17_41 (ChainAt.cons partextraP661k17h17_42 (ChainAt.endAt partextraP661k17h17_43))))))

private theorem chainextraP661k17h17_27 : ChainAt false policyextraP661k17h17 17 17 45857 0 31941 :=
  ChainAt.cons partextraP661k17h17_27 (ChainAt.cons partextraP661k17h17_28 (ChainAt.cons partextraP661k17h17_29 (chainextraP661k17h17_30)))

private theorem partextraP661k17h17_44 : entry false policyextraP661k17h17 17 17 51879 49422 5 827753 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_45 : entry false policyextraP661k17h17 17 17 49422 47350 5 801457 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_46 : entry false policyextraP661k17h17 17 17 47350 45642 5 778529 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_47 : entry false policyextraP661k17h17 17 17 45642 44284 5 759055 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_48 : entry false policyextraP661k17h17 17 17 44284 42991 5 743173 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_49 : entry false policyextraP661k17h17 17 17 42991 40816 4 727696 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_50 : entry false policyextraP661k17h17 17 17 40816 36362 4 700810 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_51 : entry false policyextraP661k17h17 17 17 36362 27197 4 641840 31941 63883 = true := by
  decide +kernel

private theorem partextraP661k17h17_52 : entry false policyextraP661k17h17 17 17 27197 7092 4 495692 31941 63883 = true := by
  decide +kernel

private theorem chainextraP661k17h17_53 : ChainAt false policyextraP661k17h17 17 17 7092 31941 63883 :=
  ChainAt.close (by decide +kernel : min 63883 (Maple.exteriorCost 7092) < 31941)

private theorem chainextraP661k17h17_50 : ChainAt false policyextraP661k17h17 17 17 40816 31941 63883 :=
  ChainAt.cons partextraP661k17h17_50 (ChainAt.cons partextraP661k17h17_51 (ChainAt.cons partextraP661k17h17_52 (chainextraP661k17h17_53)))

private theorem chainextraP661k17h17_20 : ChainAt false policyextraP661k17h17 17 17 51879 0 63883 :=
  ChainAt.split (mid:=31941) (ChainAt.cons partextraP661k17h17_21 (ChainAt.cons partextraP661k17h17_22 (ChainAt.cons partextraP661k17h17_23 (ChainAt.cons partextraP661k17h17_24 (ChainAt.cons partextraP661k17h17_25 (ChainAt.cons partextraP661k17h17_26 (chainextraP661k17h17_27))))))) (ChainAt.cons partextraP661k17h17_44 (ChainAt.cons partextraP661k17h17_45 (ChainAt.cons partextraP661k17h17_46 (ChainAt.cons partextraP661k17h17_47 (ChainAt.cons partextraP661k17h17_48 (ChainAt.cons partextraP661k17h17_49 (chainextraP661k17h17_50)))))))

private theorem partextraP661k17h17_54 : entry false policyextraP661k17h17 17 17 59802 55771 4 810741 63883 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_55 : entry false policyextraP661k17h17 17 17 55771 52136 5 761521 63883 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_56 : entry false policyextraP661k17h17 17 17 52136 48187 5 713579 63883 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_57 : entry false policyextraP661k17h17 17 17 48187 43745 5 656565 63883 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_58 : entry false policyextraP661k17h17 17 17 43745 38493 5 583937 63883 1000000 = true := by
  decide +kernel

private theorem partextraP661k17h17_59 : entry false policyextraP661k17h17 17 17 38493 27113 4 479030 63883 1000000 = true := by
  decide +kernel

private theorem chainextraP661k17h17_60 : ChainAt false policyextraP661k17h17 17 17 27113 63883 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 27113) < 63883)

private theorem chainextraP661k17h17_14 : ChainAt false policyextraP661k17h17 17 17 59802 0 1000000 :=
  ChainAt.split (mid:=63883) (ChainAt.cons partextraP661k17h17_15 (ChainAt.cons partextraP661k17h17_16 (ChainAt.cons partextraP661k17h17_17 (ChainAt.cons partextraP661k17h17_18 (ChainAt.cons partextraP661k17h17_19 (chainextraP661k17h17_20)))))) (ChainAt.cons partextraP661k17h17_54 (ChainAt.cons partextraP661k17h17_55 (ChainAt.cons partextraP661k17h17_56 (ChainAt.cons partextraP661k17h17_57 (ChainAt.cons partextraP661k17h17_58 (ChainAt.cons partextraP661k17h17_59 (chainextraP661k17h17_60)))))))

private theorem chainextraP661k17h17_13 : ChainAt false policyextraP661k17h17 17 17 60076 0 1000000 :=
  ChainAt.cons partextraP661k17h17_13 (chainextraP661k17h17_14)

private theorem coverextraP661k17h17 : Covers false policyextraP661k17h17 17 17 :=
  ChainAt.cons partextraP661k17h17_0 (ChainAt.cons partextraP661k17h17_1 (ChainAt.cons partextraP661k17h17_2 (ChainAt.cons partextraP661k17h17_3 (ChainAt.cons partextraP661k17h17_4 (ChainAt.cons partextraP661k17h17_5 (ChainAt.cons partextraP661k17h17_6 (ChainAt.cons partextraP661k17h17_7 (ChainAt.cons partextraP661k17h17_8 (ChainAt.cons partextraP661k17h17_9 (ChainAt.cons partextraP661k17h17_10 (ChainAt.cons partextraP661k17h17_11 (ChainAt.cons partextraP661k17h17_12 (chainextraP661k17h17_13)))))))))))))

theorem rangeextraP661k17h17 : Section false 661 689 17 17 :=
  section_of (p:=9436) (u:=97126) (P:=35864) coverextraP661k17h17 tollextraP661k17h17 gainextraP661k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
