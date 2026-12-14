module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 769, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k20h20 : Mid.Policy := ⟨740, 769, 8, 5, 9652, 101213, false⟩

private theorem gainS740k20h20 : WorstPoint.Gram.checkGain true 20 51998 740 30 = true := by
  decide +kernel

private theorem tollS740k20h20 : WorstPoint.hitToll policyS740k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k20h20_0 : entry true policyS740k20h20 20 20 254000 142040 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_1 : entry true policyS740k20h20 20 20 142040 123412 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_2 : entry true policyS740k20h20 20 20 123412 110780 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_3 : entry true policyS740k20h20 20 20 110780 102030 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_4 : entry true policyS740k20h20 20 20 102030 97116 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_5 : entry true policyS740k20h20 20 20 97116 94437 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_6 : entry true policyS740k20h20 20 20 94437 93140 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_7 : entry true policyS740k20h20 20 20 93140 92240 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_8 : entry true policyS740k20h20 20 20 92240 91826 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_10 : entry true policyS740k20h20 20 20 91826 86769 5 1999 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_11 : entry true policyS740k20h20 20 20 86769 83260 5 1000 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_12 : entry true policyS740k20h20 20 20 83260 78888 5 1000 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_13 : entry true policyS740k20h20 20 20 78888 70923 5 1189174 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_14 : entry true policyS740k20h20 20 20 70923 59676 5 1080608 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_15 : entry true policyS740k20h20 20 20 59676 43948 5 979948 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_16 : entry true policyS740k20h20 20 20 43948 19848 5 841352 0 102289 = true := by
  decide +kernel

private theorem partS740k20h20_17 : entry true policyS740k20h20 20 20 19848 0 2 566332 0 102289 = true := by
  decide +kernel

private theorem chainS740k20h20_13 : ChainAt true policyS740k20h20 20 20 78888 0 102289 :=
  ChainAt.cons partS740k20h20_13 (ChainAt.cons partS740k20h20_14 (ChainAt.cons partS740k20h20_15 (ChainAt.cons partS740k20h20_16 (ChainAt.endAt partS740k20h20_17))))

private theorem partS740k20h20_18 : entry true policyS740k20h20 20 20 91826 90578 5 1999 102289 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_19 : entry true policyS740k20h20 20 20 90578 89917 5 1999 102289 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_20 : entry true policyS740k20h20 20 20 89917 89374 5 1999 102289 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_21 : entry true policyS740k20h20 20 20 89374 88924 5 1999 102289 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_23 : entry true policyS740k20h20 20 20 88924 86460 5 1999 102289 149802 = true := by
  decide +kernel

private theorem partS740k20h20_24 : entry true policyS740k20h20 20 20 86460 83899 5 1000 102289 149802 = true := by
  decide +kernel

private theorem partS740k20h20_25 : entry true policyS740k20h20 20 20 83899 80640 5 1000 102289 149802 = true := by
  decide +kernel

private theorem partS740k20h20_26 : entry true policyS740k20h20 20 20 80640 74391 5 1227390 102289 149802 = true := by
  decide +kernel

private theorem partS740k20h20_27 : entry true policyS740k20h20 20 20 74391 65056 5 1120852 102289 149802 = true := by
  decide +kernel

private theorem partS740k20h20_28 : entry true policyS740k20h20 20 20 65056 50702 5 1024342 102289 149802 = true := by
  decide +kernel

private theorem partS740k20h20_29 : entry true policyS740k20h20 20 20 50702 25159 5 903486 102289 149802 = true := by
  decide +kernel

private theorem chainS740k20h20_30 : ChainAt true policyS740k20h20 20 20 25159 102289 149802 :=
  ChainAt.close (by decide +kernel : min 149802 (Maple.exteriorCost 25159) < 102289)

private theorem partS740k20h20_31 : entry true policyS740k20h20 20 20 88924 87069 5 1999 149802 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_32 : entry true policyS740k20h20 20 20 87069 84903 5 1000 149802 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_33 : entry true policyS740k20h20 20 20 84903 81764 5 1000 149802 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_34 : entry true policyS740k20h20 20 20 81764 75178 5 1262386 149802 1000000 = true := by
  decide +kernel

private theorem partS740k20h20_35 : entry true policyS740k20h20 20 20 75178 63405 5 1131112 149802 1000000 = true := by
  decide +kernel

private theorem chainS740k20h20_36 : ChainAt true policyS740k20h20 20 20 63405 149802 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 63405) < 149802)

private theorem chainS740k20h20_22 : ChainAt true policyS740k20h20 20 20 88924 102289 1000000 :=
  ChainAt.split (mid:=149802) (ChainAt.cons partS740k20h20_23 (ChainAt.cons partS740k20h20_24 (ChainAt.cons partS740k20h20_25 (ChainAt.cons partS740k20h20_26 (ChainAt.cons partS740k20h20_27 (ChainAt.cons partS740k20h20_28 (ChainAt.cons partS740k20h20_29 (chainS740k20h20_30)))))))) (ChainAt.cons partS740k20h20_31 (ChainAt.cons partS740k20h20_32 (ChainAt.cons partS740k20h20_33 (ChainAt.cons partS740k20h20_34 (ChainAt.cons partS740k20h20_35 (chainS740k20h20_36))))))

private theorem chainS740k20h20_21 : ChainAt true policyS740k20h20 20 20 89374 102289 1000000 :=
  ChainAt.cons partS740k20h20_21 (chainS740k20h20_22)

private theorem chainS740k20h20_9 : ChainAt true policyS740k20h20 20 20 91826 0 1000000 :=
  ChainAt.split (mid:=102289) (ChainAt.cons partS740k20h20_10 (ChainAt.cons partS740k20h20_11 (ChainAt.cons partS740k20h20_12 (chainS740k20h20_13)))) (ChainAt.cons partS740k20h20_18 (ChainAt.cons partS740k20h20_19 (ChainAt.cons partS740k20h20_20 (chainS740k20h20_21))))

private theorem coverS740k20h20 : Covers true policyS740k20h20 20 20 :=
  ChainAt.cons partS740k20h20_0 (ChainAt.cons partS740k20h20_1 (ChainAt.cons partS740k20h20_2 (ChainAt.cons partS740k20h20_3 (ChainAt.cons partS740k20h20_4 (ChainAt.cons partS740k20h20_5 (ChainAt.cons partS740k20h20_6 (ChainAt.cons partS740k20h20_7 (ChainAt.cons partS740k20h20_8 (chainS740k20h20_9)))))))))

theorem rangeS740k20h20 : Section true 740 769 20 20 :=
  section_of (p:=9652) (u:=101213) (P:=51998) coverS740k20h20 tollS740k20h20 gainS740k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
