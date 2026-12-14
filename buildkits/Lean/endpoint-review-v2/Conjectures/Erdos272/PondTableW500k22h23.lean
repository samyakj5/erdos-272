module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k22h23 : Mid.Policy := ⟨500, 574, 37, 22, 15227, 101321, false⟩

private theorem gainW500k22h23 : WorstPoint.Gram.checkGain false 22 40379 500 75 = true := by
  decide +kernel

private theorem tollW500k22h23 : WorstPoint.crestToll policyW500k22h23 23 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k22h23_1 : entry false policyW500k22h23 22 23 254000 235677 5 1000 0 500000 = true := by
  decide +kernel

private theorem partW500k22h23_2 : entry false policyW500k22h23 22 23 235677 230838 5 1946864 0 500000 = true := by
  decide +kernel

private theorem partW500k22h23_3 : entry false policyW500k22h23 22 23 230838 228683 5 1926826 0 500000 = true := by
  decide +kernel

private theorem partW500k22h23_4 : entry false policyW500k22h23 22 23 228683 225190 5 1917834 0 500000 = true := by
  decide +kernel

private theorem partW500k22h23_5 : entry false policyW500k22h23 22 23 225190 223418 5 1903168 0 500000 = true := by
  decide +kernel

private theorem partW500k22h23_7 : entry false policyW500k22h23 22 23 223418 220288 5 103345999030 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_8 : entry false policyW500k22h23 22 23 220288 217323 5 113133995526 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_9 : entry false policyW500k22h23 22 23 217323 213459 5 122439992156 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_10 : entry false policyW500k22h23 22 23 213459 209487 5 134617987682 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_11 : entry false policyW500k22h23 22 23 209487 205424 5 147199982988 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_12 : entry false policyW500k22h23 22 23 205424 201957 5 160133978082 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_13 : entry false policyW500k22h23 22 23 201957 198415 5 171223973808 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_14 : entry false policyW500k22h23 22 23 198415 195327 5 182603969354 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_15 : entry false policyW500k22h23 22 23 195327 192102 5 192569965402 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_16 : entry false policyW500k22h23 22 23 192102 186862 5 203019961196 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_17 : entry false policyW500k22h23 22 23 186862 182170 5 220093954194 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_18 : entry false policyW500k22h23 22 23 182170 174447 5 235485947740 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_19 : entry false policyW500k22h23 22 23 174447 165542 5 261031936706 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_20 : entry false policyW500k22h23 22 23 165542 156433 5 290829923304 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_21 : entry false policyW500k22h23 22 23 156433 146959 5 321703908768 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_22 : entry false policyW500k22h23 22 23 146959 136879 5 354249892658 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_23 : entry false policyW500k22h23 22 23 136879 127503 5 389389874276 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_24 : entry false policyW500k22h23 22 23 127503 117857 5 1433304 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_25 : entry false policyW500k22h23 22 23 117857 97140 5 1378214 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_26 : entry false policyW500k22h23 22 23 97140 69807 5 1251692 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_27 : entry false policyW500k22h23 22 23 69807 35490 5 1061842 0 250000 = true := by
  decide +kernel

private theorem partW500k22h23_28 : entry false policyW500k22h23 22 23 35490 0 4 758552 0 250000 = true := by
  decide +kernel

private theorem chainW500k22h23_27 : ChainAt false policyW500k22h23 22 23 69807 0 250000 :=
  ChainAt.cons partW500k22h23_27 (ChainAt.endAt partW500k22h23_28)

private theorem chainW500k22h23_13 : ChainAt false policyW500k22h23 22 23 201957 0 250000 :=
  ChainAt.cons partW500k22h23_13 (ChainAt.cons partW500k22h23_14 (ChainAt.cons partW500k22h23_15 (ChainAt.cons partW500k22h23_16 (ChainAt.cons partW500k22h23_17 (ChainAt.cons partW500k22h23_18 (ChainAt.cons partW500k22h23_19 (ChainAt.cons partW500k22h23_20 (ChainAt.cons partW500k22h23_21 (ChainAt.cons partW500k22h23_22 (ChainAt.cons partW500k22h23_23 (ChainAt.cons partW500k22h23_24 (ChainAt.cons partW500k22h23_25 (ChainAt.cons partW500k22h23_26 (chainW500k22h23_27))))))))))))))

private theorem partW500k22h23_29 : entry false policyW500k22h23 22 23 223418 204406 6 1855812 250000 500000 = true := by
  decide +kernel

private theorem partW500k22h23_30 : entry false policyW500k22h23 22 23 204406 189124 5 1738084 250000 500000 = true := by
  decide +kernel

private theorem partW500k22h23_31 : entry false policyW500k22h23 22 23 189124 176198 5 1634596 250000 500000 = true := by
  decide +kernel

private theorem partW500k22h23_32 : entry false policyW500k22h23 22 23 176198 153238 5 1539006 250000 500000 = true := by
  decide +kernel

private theorem partW500k22h23_33 : entry false policyW500k22h23 22 23 153238 120917 5 1342740 250000 500000 = true := by
  decide +kernel

private theorem partW500k22h23_34 : entry false policyW500k22h23 22 23 120917 73887 6 934736 250000 500000 = true := by
  decide +kernel

private theorem chainW500k22h23_35 : ChainAt false policyW500k22h23 22 23 73887 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 73887) < 250000)

private theorem chainW500k22h23_6 : ChainAt false policyW500k22h23 22 23 223418 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW500k22h23_7 (ChainAt.cons partW500k22h23_8 (ChainAt.cons partW500k22h23_9 (ChainAt.cons partW500k22h23_10 (ChainAt.cons partW500k22h23_11 (ChainAt.cons partW500k22h23_12 (chainW500k22h23_13))))))) (ChainAt.cons partW500k22h23_29 (ChainAt.cons partW500k22h23_30 (ChainAt.cons partW500k22h23_31 (ChainAt.cons partW500k22h23_32 (ChainAt.cons partW500k22h23_33 (ChainAt.cons partW500k22h23_34 (chainW500k22h23_35)))))))

private theorem partW500k22h23_36 : entry false policyW500k22h23 22 23 254000 220124 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partW500k22h23_37 : entry false policyW500k22h23 22 23 220124 183567 5 1727486 500000 1000000 = true := by
  decide +kernel

private theorem chainW500k22h23_38 : ChainAt false policyW500k22h23 22 23 183567 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 183567) < 500000)

private theorem chainW500k22h23_0 : ChainAt false policyW500k22h23 22 23 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW500k22h23_1 (ChainAt.cons partW500k22h23_2 (ChainAt.cons partW500k22h23_3 (ChainAt.cons partW500k22h23_4 (ChainAt.cons partW500k22h23_5 (chainW500k22h23_6)))))) (ChainAt.cons partW500k22h23_36 (ChainAt.cons partW500k22h23_37 (chainW500k22h23_38)))

private theorem coverW500k22h23 : Covers false policyW500k22h23 22 23 :=
  chainW500k22h23_0

theorem rangeW500k22h23 : Section false 500 574 22 23 :=
  section_of (N:=500) (M:=574) (k:=22) (H:=23) (p:=15227) (u:=101321) (P:=40379) coverW500k22h23 tollW500k22h23 gainW500k22h23
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
