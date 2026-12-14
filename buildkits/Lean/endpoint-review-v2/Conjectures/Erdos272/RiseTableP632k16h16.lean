module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 632 to 660, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP632k16h16 : Mid.Policy := ⟨632, 660, 8, 5, 9417, 96898, false⟩

private theorem gainP632k16h16 : WorstPoint.Gram.checkGain false 16 33972 632 29 = true := by
  decide +kernel

private theorem tollP632k16h16 : WorstPoint.hitToll policyP632k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP632k16h16_0 : entry false policyP632k16h16 16 16 254000 152163 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_1 : entry false policyP632k16h16 16 16 152163 123466 3 1563525 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_2 : entry false policyP632k16h16 16 16 123466 105130 3 1408711 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_3 : entry false policyP632k16h16 16 16 105130 90237 4 1300153 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_4 : entry false policyP632k16h16 16 16 90237 79153 4 1204781 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_5 : entry false policyP632k16h16 16 16 79153 70848 4 1128567 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_6 : entry false policyP632k16h16 16 16 70848 64699 4 1067893 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_7 : entry false policyP632k16h16 16 16 64699 60096 4 1020641 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_8 : entry false policyP632k16h16 16 16 60096 56731 4 983781 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_9 : entry false policyP632k16h16 16 16 56731 54275 4 955933 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_10 : entry false policyP632k16h16 16 16 54275 52377 4 935081 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_11 : entry false policyP632k16h16 16 16 52377 50995 4 918643 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_12 : entry false policyP632k16h16 16 16 50995 49939 4 906485 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_13 : entry false policyP632k16h16 16 16 49939 49069 4 897083 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_14 : entry false policyP632k16h16 16 16 49069 48449 4 889263 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_15 : entry false policyP632k16h16 16 16 48449 48019 4 883647 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_16 : entry false policyP632k16h16 16 16 48019 47742 4 879731 0 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_18 : entry false policyP632k16h16 16 16 47742 44529 4 877199 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_19 : entry false policyP632k16h16 16 16 44529 42388 4 847277 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_20 : entry false policyP632k16h16 16 16 42388 41062 4 826735 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_21 : entry false policyP632k16h16 16 16 41062 40276 4 813753 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_22 : entry false policyP632k16h16 16 16 40276 39666 4 805957 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_23 : entry false policyP632k16h16 16 16 39666 39255 4 799855 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_24 : entry false policyP632k16h16 16 16 39255 39017 4 795717 0 50269 = true := by
  decide +kernel

private theorem partP632k16h16_26 : entry false policyP632k16h16 16 16 39017 37282 4 793311 0 25134 = true := by
  decide +kernel

private theorem partP632k16h16_27 : entry false policyP632k16h16 16 16 37282 36185 4 775543 0 25134 = true := by
  decide +kernel

private theorem partP632k16h16_28 : entry false policyP632k16h16 16 16 36185 35465 4 764097 0 25134 = true := by
  decide +kernel

private theorem partP632k16h16_29 : entry false policyP632k16h16 16 16 35465 34952 4 756489 0 25134 = true := by
  decide +kernel

private theorem partP632k16h16_30 : entry false policyP632k16h16 16 16 34952 34617 4 751021 0 25134 = true := by
  decide +kernel

private theorem partP632k16h16_32 : entry false policyP632k16h16 16 16 34617 33647 4 747427 0 12567 = true := by
  decide +kernel

private theorem partP632k16h16_33 : entry false policyP632k16h16 16 16 33647 32033 4 736926 0 12567 = true := by
  decide +kernel

private theorem partP632k16h16_34 : entry false policyP632k16h16 16 16 32033 28410 4 719112 0 12567 = true := by
  decide +kernel

private theorem partP632k16h16_35 : entry false policyP632k16h16 16 16 28410 20213 4 677412 0 12567 = true := by
  decide +kernel

private theorem partP632k16h16_36 : entry false policyP632k16h16 16 16 20213 955 4 571890 0 12567 = true := by
  decide +kernel

private theorem partP632k16h16_37 : entry false policyP632k16h16 16 16 955 0 2 126814 0 12567 = true := by
  decide +kernel

private theorem partP632k16h16_38 : entry false policyP632k16h16 16 16 34617 32991 4 702106 12567 25134 = true := by
  decide +kernel

private theorem partP632k16h16_39 : entry false policyP632k16h16 16 16 32991 29301 4 682516 12567 25134 = true := by
  decide +kernel

private theorem partP632k16h16_40 : entry false policyP632k16h16 16 16 29301 20948 4 635716 12567 25134 = true := by
  decide +kernel

private theorem partP632k16h16_41 : entry false policyP632k16h16 16 16 20948 1097 4 513374 12567 25134 = true := by
  decide +kernel

private theorem chainP632k16h16_42 : ChainAt false policyP632k16h16 16 16 1097 12567 25134 :=
  ChainAt.close (by decide +kernel : min 25134 (Maple.exteriorCost 1097) < 12567)

private theorem chainP632k16h16_31 : ChainAt false policyP632k16h16 16 16 34617 0 25134 :=
  ChainAt.split (mid:=12567) (ChainAt.cons partP632k16h16_32 (ChainAt.cons partP632k16h16_33 (ChainAt.cons partP632k16h16_34 (ChainAt.cons partP632k16h16_35 (ChainAt.cons partP632k16h16_36 (ChainAt.endAt partP632k16h16_37)))))) (ChainAt.cons partP632k16h16_38 (ChainAt.cons partP632k16h16_39 (ChainAt.cons partP632k16h16_40 (ChainAt.cons partP632k16h16_41 (chainP632k16h16_42)))))

private theorem chainP632k16h16_27 : ChainAt false policyP632k16h16 16 16 37282 0 25134 :=
  ChainAt.cons partP632k16h16_27 (ChainAt.cons partP632k16h16_28 (ChainAt.cons partP632k16h16_29 (ChainAt.cons partP632k16h16_30 (chainP632k16h16_31))))

private theorem partP632k16h16_43 : entry false policyP632k16h16 16 16 39017 36850 4 705947 25134 50269 = true := by
  decide +kernel

private theorem partP632k16h16_44 : entry false policyP632k16h16 16 16 36850 35397 4 678813 25134 50269 = true := by
  decide +kernel

private theorem partP632k16h16_45 : entry false policyP632k16h16 16 16 35397 34033 4 659940 25134 50269 = true := by
  decide +kernel

private theorem partP632k16h16_46 : entry false policyP632k16h16 16 16 34033 30962 4 641672 25134 50269 = true := by
  decide +kernel

private theorem partP632k16h16_47 : entry false policyP632k16h16 16 16 30962 23911 4 598306 25134 50269 = true := by
  decide +kernel

private theorem partP632k16h16_48 : entry false policyP632k16h16 16 16 23911 7028 4 482458 25134 50269 = true := by
  decide +kernel

private theorem chainP632k16h16_49 : ChainAt false policyP632k16h16 16 16 7028 25134 50269 :=
  ChainAt.close (by decide +kernel : min 50269 (Maple.exteriorCost 7028) < 25134)

private theorem chainP632k16h16_44 : ChainAt false policyP632k16h16 16 16 36850 25134 50269 :=
  ChainAt.cons partP632k16h16_44 (ChainAt.cons partP632k16h16_45 (ChainAt.cons partP632k16h16_46 (ChainAt.cons partP632k16h16_47 (ChainAt.cons partP632k16h16_48 (chainP632k16h16_49)))))

private theorem chainP632k16h16_25 : ChainAt false policyP632k16h16 16 16 39017 0 50269 :=
  ChainAt.split (mid:=25134) (ChainAt.cons partP632k16h16_26 (chainP632k16h16_27)) (ChainAt.cons partP632k16h16_43 (chainP632k16h16_44))

private theorem partP632k16h16_50 : entry false policyP632k16h16 16 16 47742 43552 4 713517 50269 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_51 : entry false policyP632k16h16 16 16 43552 39834 4 655815 50269 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_52 : entry false policyP632k16h16 16 16 39834 36249 5 599017 50269 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_53 : entry false policyP632k16h16 16 16 36249 31345 5 537261 50269 1000000 = true := by
  decide +kernel

private theorem partP632k16h16_54 : entry false policyP632k16h16 16 16 31345 19650 4 434610 50269 1000000 = true := by
  decide +kernel

private theorem chainP632k16h16_55 : ChainAt false policyP632k16h16 16 16 19650 50269 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 19650) < 50269)

private theorem chainP632k16h16_17 : ChainAt false policyP632k16h16 16 16 47742 0 1000000 :=
  ChainAt.split (mid:=50269) (ChainAt.cons partP632k16h16_18 (ChainAt.cons partP632k16h16_19 (ChainAt.cons partP632k16h16_20 (ChainAt.cons partP632k16h16_21 (ChainAt.cons partP632k16h16_22 (ChainAt.cons partP632k16h16_23 (ChainAt.cons partP632k16h16_24 (chainP632k16h16_25)))))))) (ChainAt.cons partP632k16h16_50 (ChainAt.cons partP632k16h16_51 (ChainAt.cons partP632k16h16_52 (ChainAt.cons partP632k16h16_53 (ChainAt.cons partP632k16h16_54 (chainP632k16h16_55))))))

private theorem chainP632k16h16_13 : ChainAt false policyP632k16h16 16 16 49939 0 1000000 :=
  ChainAt.cons partP632k16h16_13 (ChainAt.cons partP632k16h16_14 (ChainAt.cons partP632k16h16_15 (ChainAt.cons partP632k16h16_16 (chainP632k16h16_17))))

private theorem coverP632k16h16 : Covers false policyP632k16h16 16 16 :=
  ChainAt.cons partP632k16h16_0 (ChainAt.cons partP632k16h16_1 (ChainAt.cons partP632k16h16_2 (ChainAt.cons partP632k16h16_3 (ChainAt.cons partP632k16h16_4 (ChainAt.cons partP632k16h16_5 (ChainAt.cons partP632k16h16_6 (ChainAt.cons partP632k16h16_7 (ChainAt.cons partP632k16h16_8 (ChainAt.cons partP632k16h16_9 (ChainAt.cons partP632k16h16_10 (ChainAt.cons partP632k16h16_11 (ChainAt.cons partP632k16h16_12 (chainP632k16h16_13)))))))))))))

theorem rangeP632k16h16 : Section false 632 660 16 16 :=
  section_of (p:=9417) (u:=96898) (P:=33972) coverP632k16h16 tollP632k16h16 gainP632k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
