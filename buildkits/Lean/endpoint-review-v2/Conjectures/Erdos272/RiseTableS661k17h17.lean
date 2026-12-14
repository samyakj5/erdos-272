module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS661k17h17 : Mid.Policy := ⟨661, 689, 8, 5, 9655, 99638, false⟩

private theorem gainS661k17h17 : WorstPoint.Gram.checkGain true 17 42788 661 29 = true := by
  decide +kernel

private theorem tollS661k17h17 : WorstPoint.hitToll policyS661k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS661k17h17_0 : entry true policyS661k17h17 17 17 254000 145083 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_1 : entry true policyS661k17h17 17 17 145083 121464 4 1526793 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_2 : entry true policyS661k17h17 17 17 121464 103808 4 1397269 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_3 : entry true policyS661k17h17 17 17 103808 91156 4 1291971 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_4 : entry true policyS661k17h17 17 17 91156 83105 4 1210885 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_5 : entry true policyS661k17h17 17 17 83105 78068 5 1156319 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_6 : entry true policyS661k17h17 17 17 78068 74115 5 1120829 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_7 : entry true policyS661k17h17 17 17 74115 71096 5 1092165 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_8 : entry true policyS661k17h17 17 17 71096 68669 5 1069755 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_9 : entry true policyS661k17h17 17 17 68669 66813 5 1051393 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_10 : entry true policyS661k17h17 17 17 66813 65431 5 1037131 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_11 : entry true policyS661k17h17 17 17 65431 64092 5 1026381 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_12 : entry true policyS661k17h17 17 17 64092 63097 5 1015857 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_13 : entry true policyS661k17h17 17 17 63097 62370 5 1007967 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_14 : entry true policyS661k17h17 17 17 62370 61807 5 1002161 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_15 : entry true policyS661k17h17 17 17 61807 61407 5 997643 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_16 : entry true policyS661k17h17 17 17 61407 61021 5 994419 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_17 : entry true policyS661k17h17 17 17 61021 60694 5 991299 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_18 : entry true policyS661k17h17 17 17 60694 60463 5 988649 0 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_20 : entry true policyS661k17h17 17 17 60463 56541 5 986771 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_21 : entry true policyS661k17h17 17 17 56541 54012 5 954337 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_22 : entry true policyS661k17h17 17 17 54012 50702 4 932820 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_23 : entry true policyS661k17h17 17 17 50702 44805 4 903886 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_24 : entry true policyS661k17h17 17 17 44805 34040 4 849888 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_25 : entry true policyS661k17h17 17 17 34040 14143 4 741198 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_26 : entry true policyS661k17h17 17 17 14143 0 2 478898 0 64642 = true := by
  decide +kernel

private theorem partS661k17h17_27 : entry true policyS661k17h17 17 17 60463 55214 5 815849 64642 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_28 : entry true policyS661k17h17 17 17 55214 50405 5 751357 64642 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_29 : entry true policyS661k17h17 17 17 50405 41657 4 685710 64642 1000000 = true := by
  decide +kernel

private theorem partS661k17h17_30 : entry true policyS661k17h17 17 17 41657 23989 4 540026 64642 1000000 = true := by
  decide +kernel

private theorem chainS661k17h17_31 : ChainAt true policyS661k17h17 17 17 23989 64642 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23989) < 64642)

private theorem chainS661k17h17_19 : ChainAt true policyS661k17h17 17 17 60463 0 1000000 :=
  ChainAt.split (mid:=64642) (ChainAt.cons partS661k17h17_20 (ChainAt.cons partS661k17h17_21 (ChainAt.cons partS661k17h17_22 (ChainAt.cons partS661k17h17_23 (ChainAt.cons partS661k17h17_24 (ChainAt.cons partS661k17h17_25 (ChainAt.endAt partS661k17h17_26))))))) (ChainAt.cons partS661k17h17_27 (ChainAt.cons partS661k17h17_28 (ChainAt.cons partS661k17h17_29 (ChainAt.cons partS661k17h17_30 (chainS661k17h17_31)))))

private theorem chainS661k17h17_13 : ChainAt true policyS661k17h17 17 17 63097 0 1000000 :=
  ChainAt.cons partS661k17h17_13 (ChainAt.cons partS661k17h17_14 (ChainAt.cons partS661k17h17_15 (ChainAt.cons partS661k17h17_16 (ChainAt.cons partS661k17h17_17 (ChainAt.cons partS661k17h17_18 (chainS661k17h17_19))))))

private theorem coverS661k17h17 : Covers true policyS661k17h17 17 17 :=
  ChainAt.cons partS661k17h17_0 (ChainAt.cons partS661k17h17_1 (ChainAt.cons partS661k17h17_2 (ChainAt.cons partS661k17h17_3 (ChainAt.cons partS661k17h17_4 (ChainAt.cons partS661k17h17_5 (ChainAt.cons partS661k17h17_6 (ChainAt.cons partS661k17h17_7 (ChainAt.cons partS661k17h17_8 (ChainAt.cons partS661k17h17_9 (ChainAt.cons partS661k17h17_10 (ChainAt.cons partS661k17h17_11 (ChainAt.cons partS661k17h17_12 (chainS661k17h17_13)))))))))))))

theorem rangeS661k17h17 : Section true 661 689 17 17 :=
  section_of (p:=9655) (u:=99638) (P:=42788) coverS661k17h17 tollS661k17h17 gainS661k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
