module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 769, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k22h22 : Mid.Policy := ⟨740, 769, 8, 5, 9798, 99467, false⟩

private theorem gainW740k22h22 : WorstPoint.Gram.checkGain false 22 46626 740 30 = true := by
  decide +kernel

private theorem tollW740k22h22 : WorstPoint.hitToll policyW740k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k22h22_0 : entry false policyW740k22h22 22 22 254000 156232 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_1 : entry false policyW740k22h22 22 22 156232 143392 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_2 : entry false policyW740k22h22 22 22 143392 138804 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_3 : entry false policyW740k22h22 22 22 138804 137037 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_4 : entry false policyW740k22h22 22 22 137037 136424 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_5 : entry false policyW740k22h22 22 22 136424 136203 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_7 : entry false policyW740k22h22 22 22 136203 127537 6 1999 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_8 : entry false policyW740k22h22 22 22 127537 124973 6 1999 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_9 : entry false policyW740k22h22 22 22 124973 123892 6 1999 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_10 : entry false policyW740k22h22 22 22 123892 119900 6 1999 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_11 : entry false policyW740k22h22 22 22 119900 117263 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_12 : entry false policyW740k22h22 22 22 117263 113475 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_13 : entry false policyW740k22h22 22 22 113475 108651 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_14 : entry false policyW740k22h22 22 22 108651 102864 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_15 : entry false policyW740k22h22 22 22 102864 96080 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_16 : entry false policyW740k22h22 22 22 96080 87687 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_17 : entry false policyW740k22h22 22 22 87687 77799 5 1000 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_18 : entry false policyW740k22h22 22 22 77799 63333 5 1169938 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_19 : entry false policyW740k22h22 22 22 63333 43332 5 1009688 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_20 : entry false policyW740k22h22 22 22 43332 13342 5 835454 0 162662 = true := by
  decide +kernel

private theorem partW740k22h22_21 : entry false policyW740k22h22 22 22 13342 0 2 464832 0 162662 = true := by
  decide +kernel

private theorem chainW740k22h22_13 : ChainAt false policyW740k22h22 22 22 113475 0 162662 :=
  ChainAt.cons partW740k22h22_13 (ChainAt.cons partW740k22h22_14 (ChainAt.cons partW740k22h22_15 (ChainAt.cons partW740k22h22_16 (ChainAt.cons partW740k22h22_17 (ChainAt.cons partW740k22h22_18 (ChainAt.cons partW740k22h22_19 (ChainAt.cons partW740k22h22_20 (ChainAt.endAt partW740k22h22_21))))))))

private theorem partW740k22h22_22 : entry false policyW740k22h22 22 22 136203 128856 5 1999 162662 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_23 : entry false policyW740k22h22 22 22 128856 125286 6 1999 162662 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_24 : entry false policyW740k22h22 22 22 125286 123278 6 1999 162662 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_25 : entry false policyW740k22h22 22 22 123278 122191 6 1999 162662 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_26 : entry false policyW740k22h22 22 22 122191 121567 6 1999 162662 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_27 : entry false policyW740k22h22 22 22 121567 121265 6 1999 162662 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_29 : entry false policyW740k22h22 22 22 121265 118214 6 1999 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_30 : entry false policyW740k22h22 22 22 118214 115280 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_31 : entry false policyW740k22h22 22 22 115280 111786 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_32 : entry false policyW740k22h22 22 22 111786 107459 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_33 : entry false policyW740k22h22 22 22 107459 102153 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_34 : entry false policyW740k22h22 22 22 102153 95828 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_35 : entry false policyW740k22h22 22 22 95828 87310 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_36 : entry false policyW740k22h22 22 22 87310 75378 5 1000 162662 222535 = true := by
  decide +kernel

private theorem partW740k22h22_37 : entry false policyW740k22h22 22 22 75378 53589 5 1133804 162662 222535 = true := by
  decide +kernel

private theorem chainW740k22h22_38 : ChainAt false policyW740k22h22 22 22 53589 162662 222535 :=
  ChainAt.close (by decide +kernel : min 222535 (Maple.exteriorCost 53589) < 162662)

private theorem partW740k22h22_39 : entry false policyW740k22h22 22 22 121265 119182 6 1999 222535 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_40 : entry false policyW740k22h22 22 22 119182 116890 5 1000 222535 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_41 : entry false policyW740k22h22 22 22 116890 113686 5 1000 222535 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_42 : entry false policyW740k22h22 22 22 113686 109099 5 1000 222535 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_43 : entry false policyW740k22h22 22 22 109099 102608 5 1000 222535 1000000 = true := by
  decide +kernel

private theorem partW740k22h22_44 : entry false policyW740k22h22 22 22 102608 92748 5 1000 222535 1000000 = true := by
  decide +kernel

private theorem chainW740k22h22_45 : ChainAt false policyW740k22h22 22 22 92748 222535 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 92748) < 222535)

private theorem chainW740k22h22_28 : ChainAt false policyW740k22h22 22 22 121265 162662 1000000 :=
  ChainAt.split (mid:=222535) (ChainAt.cons partW740k22h22_29 (ChainAt.cons partW740k22h22_30 (ChainAt.cons partW740k22h22_31 (ChainAt.cons partW740k22h22_32 (ChainAt.cons partW740k22h22_33 (ChainAt.cons partW740k22h22_34 (ChainAt.cons partW740k22h22_35 (ChainAt.cons partW740k22h22_36 (ChainAt.cons partW740k22h22_37 (chainW740k22h22_38)))))))))) (ChainAt.cons partW740k22h22_39 (ChainAt.cons partW740k22h22_40 (ChainAt.cons partW740k22h22_41 (ChainAt.cons partW740k22h22_42 (ChainAt.cons partW740k22h22_43 (ChainAt.cons partW740k22h22_44 (chainW740k22h22_45)))))))

private theorem chainW740k22h22_6 : ChainAt false policyW740k22h22 22 22 136203 0 1000000 :=
  ChainAt.split (mid:=162662) (ChainAt.cons partW740k22h22_7 (ChainAt.cons partW740k22h22_8 (ChainAt.cons partW740k22h22_9 (ChainAt.cons partW740k22h22_10 (ChainAt.cons partW740k22h22_11 (ChainAt.cons partW740k22h22_12 (chainW740k22h22_13))))))) (ChainAt.cons partW740k22h22_22 (ChainAt.cons partW740k22h22_23 (ChainAt.cons partW740k22h22_24 (ChainAt.cons partW740k22h22_25 (ChainAt.cons partW740k22h22_26 (ChainAt.cons partW740k22h22_27 (chainW740k22h22_28)))))))

private theorem coverW740k22h22 : Covers false policyW740k22h22 22 22 :=
  ChainAt.cons partW740k22h22_0 (ChainAt.cons partW740k22h22_1 (ChainAt.cons partW740k22h22_2 (ChainAt.cons partW740k22h22_3 (ChainAt.cons partW740k22h22_4 (ChainAt.cons partW740k22h22_5 (chainW740k22h22_6))))))

theorem rangeW740k22h22 : Section false 740 769 22 22 :=
  section_of (p:=9798) (u:=99467) (P:=46626) coverW740k22h22 tollW740k22h22 gainW740k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
