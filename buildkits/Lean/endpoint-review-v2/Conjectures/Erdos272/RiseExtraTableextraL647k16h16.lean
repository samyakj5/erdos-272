module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 647 to 660, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL647k16h16 : Mid.Policy := ⟨647, 660, 7, 4, 9113, 99626, false⟩

private theorem gainextraL647k16h16 : WorstPoint.Gram.checkGain true 15 37423 647 14 = true := by
  decide +kernel

private theorem tollextraL647k16h16 : WorstPoint.hitToll policyextraL647k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL647k16h16_0 : entry false policyextraL647k16h16 16 16 254000 144683 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_1 : entry false policyextraL647k16h16 16 16 144683 121420 3 1524691 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_2 : entry false policyextraL647k16h16 16 16 121420 103011 4 1397017 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_3 : entry false policyextraL647k16h16 16 16 103011 88452 4 1287015 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_4 : entry false policyextraL647k16h16 16 16 88452 77849 4 1192837 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_5 : entry false policyextraL647k16h16 16 16 77849 70287 4 1119259 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_6 : entry false policyextraL647k16h16 16 16 70287 64751 4 1063669 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_7 : entry false policyextraL647k16h16 16 16 64751 60637 4 1021051 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_8 : entry false policyextraL647k16h16 16 16 60637 57681 4 988185 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_9 : entry false policyextraL647k16h16 16 16 57681 55608 4 963877 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_10 : entry false policyextraL647k16h16 16 16 55608 54093 4 946455 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_11 : entry false policyextraL647k16h16 16 16 54093 52914 4 933519 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_12 : entry false policyextraL647k16h16 16 16 52914 52085 4 923323 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_13 : entry false policyextraL647k16h16 16 16 52085 51525 4 916087 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_14 : entry false policyextraL647k16h16 16 16 51525 51050 4 911167 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_15 : entry false policyextraL647k16h16 16 16 51050 50716 4 906971 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_16 : entry false policyextraL647k16h16 16 16 50716 50475 4 904011 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_18 : entry false policyextraL647k16h16 16 16 50475 47169 4 901867 0 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_19 : entry false policyextraL647k16h16 16 16 47169 45167 4 871939 0 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_20 : entry false policyextraL647k16h16 16 16 45167 43866 4 853303 0 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_21 : entry false policyextraL647k16h16 16 16 43866 43082 4 840971 0 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_22 : entry false policyextraL647k16h16 16 16 43082 42620 4 833451 0 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_23 : entry false policyextraL647k16h16 16 16 42620 42330 4 828987 0 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_25 : entry false policyextraL647k16h16 16 16 42330 40521 4 826173 0 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_26 : entry false policyextraL647k16h16 16 16 40521 39404 4 808395 0 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_27 : entry false policyextraL647k16h16 16 16 39404 38641 4 797219 0 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_28 : entry false policyextraL647k16h16 16 16 38641 38160 4 789495 0 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_29 : entry false policyextraL647k16h16 16 16 38160 37886 4 784585 0 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_31 : entry false policyextraL647k16h16 16 16 37886 36856 4 781775 0 13329 = true := by
  decide +kernel

private theorem partextraL647k16h16_32 : entry false policyextraL647k16h16 16 16 36856 34717 4 771118 0 13329 = true := by
  decide +kernel

private theorem partextraL647k16h16_33 : entry false policyextraL647k16h16 16 16 34717 30059 4 748500 0 13329 = true := by
  decide +kernel

private theorem partextraL647k16h16_34 : entry false policyextraL647k16h16 16 16 30059 19679 4 696702 0 13329 = true := by
  decide +kernel

private theorem partextraL647k16h16_35 : entry false policyextraL647k16h16 16 16 19679 0 3 564328 0 13329 = true := by
  decide +kernel

private theorem partextraL647k16h16_36 : entry false policyextraL647k16h16 16 16 37886 35439 4 737146 13329 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_37 : entry false policyextraL647k16h16 16 16 35439 30062 4 708904 13329 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_38 : entry false policyextraL647k16h16 16 16 30062 17984 4 642290 13329 26659 = true := by
  decide +kernel

private theorem partextraL647k16h16_39 : entry false policyextraL647k16h16 16 16 17984 0 3 456266 13329 26659 = true := by
  decide +kernel

private theorem chainextraL647k16h16_30 : ChainAt false policyextraL647k16h16 16 16 37886 0 26659 :=
  ChainAt.split (mid:=13329) (ChainAt.cons partextraL647k16h16_31 (ChainAt.cons partextraL647k16h16_32 (ChainAt.cons partextraL647k16h16_33 (ChainAt.cons partextraL647k16h16_34 (ChainAt.endAt partextraL647k16h16_35))))) (ChainAt.cons partextraL647k16h16_36 (ChainAt.cons partextraL647k16h16_37 (ChainAt.cons partextraL647k16h16_38 (ChainAt.endAt partextraL647k16h16_39))))

private theorem chainextraL647k16h16_27 : ChainAt false policyextraL647k16h16 16 16 39404 0 26659 :=
  ChainAt.cons partextraL647k16h16_27 (ChainAt.cons partextraL647k16h16_28 (ChainAt.cons partextraL647k16h16_29 (chainextraL647k16h16_30)))

private theorem partextraL647k16h16_40 : entry false policyextraL647k16h16 16 16 42330 40241 4 739785 26659 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_41 : entry false policyextraL647k16h16 16 16 40241 38788 4 714871 26659 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_42 : entry false policyextraL647k16h16 16 16 38788 36505 4 696972 26659 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_43 : entry false policyextraL647k16h16 16 16 36505 31441 4 667788 26659 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_44 : entry false policyextraL647k16h16 16 16 31441 19914 4 597468 26659 53318 = true := by
  decide +kernel

private theorem partextraL647k16h16_45 : entry false policyextraL647k16h16 16 16 19914 0 3 385448 26659 53318 = true := by
  decide +kernel

private theorem chainextraL647k16h16_42 : ChainAt false policyextraL647k16h16 16 16 38788 26659 53318 :=
  ChainAt.cons partextraL647k16h16_42 (ChainAt.cons partextraL647k16h16_43 (ChainAt.cons partextraL647k16h16_44 (ChainAt.endAt partextraL647k16h16_45)))

private theorem chainextraL647k16h16_24 : ChainAt false policyextraL647k16h16 16 16 42330 0 53318 :=
  ChainAt.split (mid:=26659) (ChainAt.cons partextraL647k16h16_25 (ChainAt.cons partextraL647k16h16_26 (chainextraL647k16h16_27))) (ChainAt.cons partextraL647k16h16_40 (ChainAt.cons partextraL647k16h16_41 (chainextraL647k16h16_42)))

private theorem partextraL647k16h16_46 : entry false policyextraL647k16h16 16 16 50475 46407 4 736279 53318 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_47 : entry false policyextraL647k16h16 16 16 46407 42978 4 681973 53318 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_48 : entry false policyextraL647k16h16 16 16 42978 39239 5 631829 53318 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_49 : entry false policyextraL647k16h16 16 16 39239 33308 4 570978 53318 1000000 = true := by
  decide +kernel

private theorem partextraL647k16h16_50 : entry false policyextraL647k16h16 16 16 33308 18238 4 452992 53318 1000000 = true := by
  decide +kernel

private theorem chainextraL647k16h16_51 : ChainAt false policyextraL647k16h16 16 16 18238 53318 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18238) < 53318)

private theorem chainextraL647k16h16_17 : ChainAt false policyextraL647k16h16 16 16 50475 0 1000000 :=
  ChainAt.split (mid:=53318) (ChainAt.cons partextraL647k16h16_18 (ChainAt.cons partextraL647k16h16_19 (ChainAt.cons partextraL647k16h16_20 (ChainAt.cons partextraL647k16h16_21 (ChainAt.cons partextraL647k16h16_22 (ChainAt.cons partextraL647k16h16_23 (chainextraL647k16h16_24))))))) (ChainAt.cons partextraL647k16h16_46 (ChainAt.cons partextraL647k16h16_47 (ChainAt.cons partextraL647k16h16_48 (ChainAt.cons partextraL647k16h16_49 (ChainAt.cons partextraL647k16h16_50 (chainextraL647k16h16_51))))))

private theorem chainextraL647k16h16_13 : ChainAt false policyextraL647k16h16 16 16 52085 0 1000000 :=
  ChainAt.cons partextraL647k16h16_13 (ChainAt.cons partextraL647k16h16_14 (ChainAt.cons partextraL647k16h16_15 (ChainAt.cons partextraL647k16h16_16 (chainextraL647k16h16_17))))

private theorem coverextraL647k16h16 : Covers false policyextraL647k16h16 16 16 :=
  ChainAt.cons partextraL647k16h16_0 (ChainAt.cons partextraL647k16h16_1 (ChainAt.cons partextraL647k16h16_2 (ChainAt.cons partextraL647k16h16_3 (ChainAt.cons partextraL647k16h16_4 (ChainAt.cons partextraL647k16h16_5 (ChainAt.cons partextraL647k16h16_6 (ChainAt.cons partextraL647k16h16_7 (ChainAt.cons partextraL647k16h16_8 (ChainAt.cons partextraL647k16h16_9 (ChainAt.cons partextraL647k16h16_10 (ChainAt.cons partextraL647k16h16_11 (ChainAt.cons partextraL647k16h16_12 (chainextraL647k16h16_13)))))))))))))

theorem rangeextraL647k16h16 : Section 647 660 16 16 :=
  section_of (p:=9113) (u:=99626) (P:=37423) coverextraL647k16h16 tollextraL647k16h16 gainextraL647k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
