module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 813 to 824, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW813k20h20 : Mid.Policy := ⟨813, 824, 3, 2, 8357, 97895, false⟩

private theorem gainW813k20h20 : WorstPoint.Gram.checkGain false 20 44407 813 12 = true := by
  decide +kernel

private theorem tollW813k20h20 : WorstPoint.hitToll policyW813k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW813k20h20_0 : entry false policyW813k20h20 20 20 254000 130308 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_1 : entry false policyW813k20h20 20 20 130308 109388 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_2 : entry false policyW813k20h20 20 20 109388 90360 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_3 : entry false policyW813k20h20 20 20 90360 79820 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_4 : entry false policyW813k20h20 20 20 79820 73814 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_5 : entry false policyW813k20h20 20 20 73814 70295 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_6 : entry false policyW813k20h20 20 20 70295 68400 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_7 : entry false policyW813k20h20 20 20 68400 67338 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_8 : entry false policyW813k20h20 20 20 67338 66440 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_9 : entry false policyW813k20h20 20 20 66440 65975 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_11 : entry false policyW813k20h20 20 20 65975 62248 5 1999 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_12 : entry false policyW813k20h20 20 20 62248 60505 5 1999 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_13 : entry false policyW813k20h20 20 20 60505 59706 5 1999 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_14 : entry false policyW813k20h20 20 20 59706 58601 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_15 : entry false policyW813k20h20 20 20 58601 56920 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_16 : entry false policyW813k20h20 20 20 56920 54485 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_17 : entry false policyW813k20h20 20 20 54485 50843 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_18 : entry false policyW813k20h20 20 20 50843 45292 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_19 : entry false policyW813k20h20 20 20 45292 36775 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_20 : entry false policyW813k20h20 20 20 36775 22899 5 1000 0 71019 = true := by
  decide +kernel

private theorem partW813k20h20_21 : entry false policyW813k20h20 20 20 22899 0 4 1000 0 71019 = true := by
  decide +kernel

private theorem chainW813k20h20_13 : ChainAt false policyW813k20h20 20 20 60505 0 71019 :=
  ChainAt.cons partW813k20h20_13 (ChainAt.cons partW813k20h20_14 (ChainAt.cons partW813k20h20_15 (ChainAt.cons partW813k20h20_16 (ChainAt.cons partW813k20h20_17 (ChainAt.cons partW813k20h20_18 (ChainAt.cons partW813k20h20_19 (ChainAt.cons partW813k20h20_20 (ChainAt.endAt partW813k20h20_21))))))))

private theorem partW813k20h20_22 : entry false policyW813k20h20 20 20 65975 64389 5 1999 71019 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_23 : entry false policyW813k20h20 20 20 64389 63389 5 1999 71019 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_24 : entry false policyW813k20h20 20 20 63389 62828 5 1999 71019 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_26 : entry false policyW813k20h20 20 20 62828 60940 5 1999 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_27 : entry false policyW813k20h20 20 20 60940 59989 5 1999 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_28 : entry false policyW813k20h20 20 20 59989 59083 5 1000 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_29 : entry false policyW813k20h20 20 20 59083 57594 5 1000 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_30 : entry false policyW813k20h20 20 20 57594 55373 5 1000 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_31 : entry false policyW813k20h20 20 20 55373 51789 5 1000 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_32 : entry false policyW813k20h20 20 20 51789 46144 5 1000 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_33 : entry false policyW813k20h20 20 20 46144 36429 5 1000 71019 102876 = true := by
  decide +kernel

private theorem partW813k20h20_34 : entry false policyW813k20h20 20 20 36429 17532 5 1000 71019 102876 = true := by
  decide +kernel

private theorem chainW813k20h20_35 : ChainAt false policyW813k20h20 20 20 17532 71019 102876 :=
  ChainAt.close (by decide +kernel : min 102876 (Maple.exteriorCost 17532) < 71019)

private theorem partW813k20h20_36 : entry false policyW813k20h20 20 20 62828 60664 5 1999 102876 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_37 : entry false policyW813k20h20 20 20 60664 59066 5 1999 102876 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_38 : entry false policyW813k20h20 20 20 59066 56576 5 1000 102876 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_39 : entry false policyW813k20h20 20 20 56576 51895 5 1000 102876 1000000 = true := by
  decide +kernel

private theorem partW813k20h20_40 : entry false policyW813k20h20 20 20 51895 42832 5 1000 102876 1000000 = true := by
  decide +kernel

private theorem chainW813k20h20_41 : ChainAt false policyW813k20h20 20 20 42832 102876 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 42832) < 102876)

private theorem chainW813k20h20_25 : ChainAt false policyW813k20h20 20 20 62828 71019 1000000 :=
  ChainAt.split (mid:=102876) (ChainAt.cons partW813k20h20_26 (ChainAt.cons partW813k20h20_27 (ChainAt.cons partW813k20h20_28 (ChainAt.cons partW813k20h20_29 (ChainAt.cons partW813k20h20_30 (ChainAt.cons partW813k20h20_31 (ChainAt.cons partW813k20h20_32 (ChainAt.cons partW813k20h20_33 (ChainAt.cons partW813k20h20_34 (chainW813k20h20_35)))))))))) (ChainAt.cons partW813k20h20_36 (ChainAt.cons partW813k20h20_37 (ChainAt.cons partW813k20h20_38 (ChainAt.cons partW813k20h20_39 (ChainAt.cons partW813k20h20_40 (chainW813k20h20_41))))))

private theorem chainW813k20h20_24 : ChainAt false policyW813k20h20 20 20 63389 71019 1000000 :=
  ChainAt.cons partW813k20h20_24 (chainW813k20h20_25)

private theorem chainW813k20h20_10 : ChainAt false policyW813k20h20 20 20 65975 0 1000000 :=
  ChainAt.split (mid:=71019) (ChainAt.cons partW813k20h20_11 (ChainAt.cons partW813k20h20_12 (chainW813k20h20_13))) (ChainAt.cons partW813k20h20_22 (ChainAt.cons partW813k20h20_23 (chainW813k20h20_24)))

private theorem coverW813k20h20 : Covers false policyW813k20h20 20 20 :=
  ChainAt.cons partW813k20h20_0 (ChainAt.cons partW813k20h20_1 (ChainAt.cons partW813k20h20_2 (ChainAt.cons partW813k20h20_3 (ChainAt.cons partW813k20h20_4 (ChainAt.cons partW813k20h20_5 (ChainAt.cons partW813k20h20_6 (ChainAt.cons partW813k20h20_7 (ChainAt.cons partW813k20h20_8 (ChainAt.cons partW813k20h20_9 (chainW813k20h20_10))))))))))

theorem rangeW813k20h20 : Section false 813 824 20 20 :=
  section_of (p:=8357) (u:=97895) (P:=44407) coverW813k20h20 tollW813k20h20 gainW813k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
