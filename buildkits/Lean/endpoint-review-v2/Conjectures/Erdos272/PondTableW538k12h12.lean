module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW538k12h12 : Mid.Policy := ⟨538, 574, 37, 12, 8798, 93756, false⟩

private theorem gainW538k12h12 : WorstPoint.Gram.checkGain false 12 23008 538 37 = true := by
  decide +kernel

private theorem tollW538k12h12 : WorstPoint.crestToll policyW538k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW538k12h12_0 : entry false policyW538k12h12 12 12 254000 237948 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_1 : entry false policyW538k12h12 12 12 237948 222522 2 1956199 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_2 : entry false policyW538k12h12 12 12 222522 209274 2 1891891 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_3 : entry false policyW538k12h12 12 12 209274 199760 2 1834861 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_4 : entry false policyW538k12h12 12 12 199760 194096 2 1792783 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_5 : entry false policyW538k12h12 12 12 194096 190120 2 1767255 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_6 : entry false policyW538k12h12 12 12 190120 187726 2 1749113 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_7 : entry false policyW538k12h12 12 12 187726 185953 2 1738097 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_8 : entry false policyW538k12h12 12 12 185953 184424 2 1729893 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_9 : entry false policyW538k12h12 12 12 184424 179624 2 1722787 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_10 : entry false policyW538k12h12 12 12 179624 175365 2 1700285 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_11 : entry false policyW538k12h12 12 12 175365 172514 2 1680067 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_12 : entry false policyW538k12h12 12 12 172514 170105 2 1666395 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_13 : entry false policyW538k12h12 12 12 170105 168023 2 1654753 0 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_15 : entry false policyW538k12h12 12 12 168023 154992 2 1644627 0 213684 = true := by
  decide +kernel

private theorem partW538k12h12_16 : entry false policyW538k12h12 12 12 154992 145346 2 1579763 0 213684 = true := by
  decide +kernel

private theorem partW538k12h12_17 : entry false policyW538k12h12 12 12 145346 139582 2 1529973 0 213684 = true := by
  decide +kernel

private theorem partW538k12h12_18 : entry false policyW538k12h12 12 12 139582 136469 2 1499429 0 213684 = true := by
  decide +kernel

private theorem partW538k12h12_19 : entry false policyW538k12h12 12 12 136469 134621 2 1482671 0 213684 = true := by
  decide +kernel

private theorem partW538k12h12_21 : entry false policyW538k12h12 12 12 134621 122579 2 1472631 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_22 : entry false policyW538k12h12 12 12 122579 109722 3 1405453 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_23 : entry false policyW538k12h12 12 12 109722 93185 3 1329975 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_24 : entry false policyW538k12h12 12 12 93185 79043 3 1226051 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_25 : entry false policyW538k12h12 12 12 79043 67739 3 1129585 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_26 : entry false policyW538k12h12 12 12 67739 59721 3 1046071 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_27 : entry false policyW538k12h12 12 12 59721 54950 3 982517 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_28 : entry false policyW538k12h12 12 12 54950 52070 3 942659 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_29 : entry false policyW538k12h12 12 12 52070 50400 3 917757 0 106842 = true := by
  decide +kernel

private theorem partW538k12h12_31 : entry false policyW538k12h12 12 12 50400 41396 4 902999 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_32 : entry false policyW538k12h12 12 12 41396 32999 4 818843 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_33 : entry false policyW538k12h12 12 12 32999 25737 4 731627 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_34 : entry false policyW538k12h12 12 12 25737 19686 4 646713 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_35 : entry false policyW538k12h12 12 12 19686 13420 4 566229 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_36 : entry false policyW538k12h12 12 12 13420 7896 4 468381 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_37 : entry false policyW538k12h12 12 12 7896 0 3 360438 0 53234 = true := by
  decide +kernel

private theorem partW538k12h12_38 : entry false policyW538k12h12 12 12 50400 37446 4 737459 53234 106842 = true := by
  decide +kernel

private theorem partW538k12h12_39 : entry false policyW538k12h12 12 12 37446 20811 4 541121 53234 106842 = true := by
  decide +kernel

private theorem chainW538k12h12_40 : ChainAt false policyW538k12h12 12 12 20811 53234 106842 :=
  ChainAt.close (by decide +kernel : min 106842 (Maple.exteriorCost 20811) < 53234)

private theorem chainW538k12h12_30 : ChainAt false policyW538k12h12 12 12 50400 0 106842 :=
  ChainAt.split (mid:=53234) (ChainAt.cons partW538k12h12_31 (ChainAt.cons partW538k12h12_32 (ChainAt.cons partW538k12h12_33 (ChainAt.cons partW538k12h12_34 (ChainAt.cons partW538k12h12_35 (ChainAt.cons partW538k12h12_36 (ChainAt.endAt partW538k12h12_37))))))) (ChainAt.cons partW538k12h12_38 (ChainAt.cons partW538k12h12_39 (chainW538k12h12_40)))

private theorem chainW538k12h12_27 : ChainAt false policyW538k12h12 12 12 59721 0 106842 :=
  ChainAt.cons partW538k12h12_27 (ChainAt.cons partW538k12h12_28 (ChainAt.cons partW538k12h12_29 (chainW538k12h12_30)))

private theorem partW538k12h12_41 : entry false policyW538k12h12 12 12 134621 112594 3 1378367 106842 213684 = true := by
  decide +kernel

private theorem partW538k12h12_42 : entry false policyW538k12h12 12 12 112594 90966 3 1214893 106842 213684 = true := by
  decide +kernel

private theorem partW538k12h12_43 : entry false policyW538k12h12 12 12 90966 71839 3 1022665 106842 213684 = true := by
  decide +kernel

private theorem partW538k12h12_44 : entry false policyW538k12h12 12 12 71839 53304 3 802081 106842 213684 = true := by
  decide +kernel

private theorem partW538k12h12_45 : entry false policyW538k12h12 12 12 53304 24993 4 427943 106842 213684 = true := by
  decide +kernel

private theorem chainW538k12h12_46 : ChainAt false policyW538k12h12 12 12 24993 106842 213684 :=
  ChainAt.close (by decide +kernel : min 213684 (Maple.exteriorCost 24993) < 106842)

private theorem chainW538k12h12_20 : ChainAt false policyW538k12h12 12 12 134621 0 213684 :=
  ChainAt.split (mid:=106842) (ChainAt.cons partW538k12h12_21 (ChainAt.cons partW538k12h12_22 (ChainAt.cons partW538k12h12_23 (ChainAt.cons partW538k12h12_24 (ChainAt.cons partW538k12h12_25 (ChainAt.cons partW538k12h12_26 (chainW538k12h12_27))))))) (ChainAt.cons partW538k12h12_41 (ChainAt.cons partW538k12h12_42 (ChainAt.cons partW538k12h12_43 (ChainAt.cons partW538k12h12_44 (ChainAt.cons partW538k12h12_45 (chainW538k12h12_46))))))

private theorem partW538k12h12_47 : entry false policyW538k12h12 12 12 168023 144840 2 1510117 213684 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_48 : entry false policyW538k12h12 12 12 144840 120827 3 1321533 213684 1000000 = true := by
  decide +kernel

private theorem partW538k12h12_49 : entry false policyW538k12h12 12 12 120827 89542 3 1069867 213684 1000000 = true := by
  decide +kernel

private theorem chainW538k12h12_50 : ChainAt false policyW538k12h12 12 12 89542 213684 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 89542) < 213684)

private theorem chainW538k12h12_14 : ChainAt false policyW538k12h12 12 12 168023 0 1000000 :=
  ChainAt.split (mid:=213684) (ChainAt.cons partW538k12h12_15 (ChainAt.cons partW538k12h12_16 (ChainAt.cons partW538k12h12_17 (ChainAt.cons partW538k12h12_18 (ChainAt.cons partW538k12h12_19 (chainW538k12h12_20)))))) (ChainAt.cons partW538k12h12_47 (ChainAt.cons partW538k12h12_48 (ChainAt.cons partW538k12h12_49 (chainW538k12h12_50))))

private theorem chainW538k12h12_13 : ChainAt false policyW538k12h12 12 12 170105 0 1000000 :=
  ChainAt.cons partW538k12h12_13 (chainW538k12h12_14)

private theorem coverW538k12h12 : Covers false policyW538k12h12 12 12 :=
  ChainAt.cons partW538k12h12_0 (ChainAt.cons partW538k12h12_1 (ChainAt.cons partW538k12h12_2 (ChainAt.cons partW538k12h12_3 (ChainAt.cons partW538k12h12_4 (ChainAt.cons partW538k12h12_5 (ChainAt.cons partW538k12h12_6 (ChainAt.cons partW538k12h12_7 (ChainAt.cons partW538k12h12_8 (ChainAt.cons partW538k12h12_9 (ChainAt.cons partW538k12h12_10 (ChainAt.cons partW538k12h12_11 (ChainAt.cons partW538k12h12_12 (chainW538k12h12_13)))))))))))))

theorem rangeW538k12h12 : Section false 538 574 12 12 :=
  section_of (N:=538) (M:=574) (k:=12) (H:=12) (p:=8798) (u:=93756) (P:=23008) coverW538k12h12 tollW538k12h12 gainW538k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
