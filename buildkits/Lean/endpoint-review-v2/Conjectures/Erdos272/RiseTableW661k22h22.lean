module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW661k22h22 : Mid.Policy := ⟨661, 689, 8, 5, 10959, 100267, false⟩

private theorem gainW661k22h22 : WorstPoint.Gram.checkGain false 22 44520 661 29 = true := by
  decide +kernel

private theorem tollW661k22h22 : WorstPoint.hitToll policyW661k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW661k22h22_0 : entry false policyW661k22h22 22 22 254000 174847 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_1 : entry false policyW661k22h22 22 22 174847 167471 5 1675791 0 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_2 : entry false policyW661k22h22 22 22 167471 164480 5 1640131 0 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_3 : entry false policyW661k22h22 22 22 164480 163190 5 1625447 0 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_4 : entry false policyW661k22h22 22 22 163190 162581 5 1619073 0 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_6 : entry false policyW661k22h22 22 22 162581 153064 5 1616055 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_7 : entry false policyW661k22h22 22 22 153064 147465 5 1568136 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_8 : entry false policyW661k22h22 22 22 147465 141574 5 1539248 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_9 : entry false policyW661k22h22 22 22 141574 135003 5 1508254 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_10 : entry false policyW661k22h22 22 22 135003 127784 5 1472912 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_11 : entry false policyW661k22h22 22 22 127784 119649 5 1433076 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_12 : entry false policyW661k22h22 22 22 119649 105041 5 1386814 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_13 : entry false policyW661k22h22 22 22 105041 86420 5 1299602 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_14 : entry false policyW661k22h22 22 22 86420 65115 5 1179092 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_15 : entry false policyW661k22h22 22 22 65115 37701 5 1023906 0 204333 = true := by
  decide +kernel

private theorem partW661k22h22_16 : entry false policyW661k22h22 22 22 37701 0 5 779870 0 204333 = true := by
  decide +kernel

private theorem chainW661k22h22_13 : ChainAt false policyW661k22h22 22 22 105041 0 204333 :=
  ChainAt.cons partW661k22h22_13 (ChainAt.cons partW661k22h22_14 (ChainAt.cons partW661k22h22_15 (ChainAt.endAt partW661k22h22_16)))

private theorem partW661k22h22_17 : entry false policyW661k22h22 22 22 162581 156201 5 1476593 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_18 : entry false policyW661k22h22 22 22 156201 151907 5 1427525 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_19 : entry false policyW661k22h22 22 22 151907 147265 5 1393120 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_20 : entry false policyW661k22h22 22 22 147265 141214 5 1354514 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_21 : entry false policyW661k22h22 22 22 141214 133047 5 1301680 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_22 : entry false policyW661k22h22 22 22 133047 122008 5 1224946 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_23 : entry false policyW661k22h22 22 22 122008 106555 5 1107908 204333 1000000 = true := by
  decide +kernel

private theorem partW661k22h22_24 : entry false policyW661k22h22 22 22 106555 79833 5 898924 204333 1000000 = true := by
  decide +kernel

private theorem chainW661k22h22_25 : ChainAt false policyW661k22h22 22 22 79833 204333 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 79833) < 204333)

private theorem chainW661k22h22_24 : ChainAt false policyW661k22h22 22 22 106555 204333 1000000 :=
  ChainAt.cons partW661k22h22_24 (chainW661k22h22_25)

private theorem chainW661k22h22_5 : ChainAt false policyW661k22h22 22 22 162581 0 1000000 :=
  ChainAt.split (mid:=204333) (ChainAt.cons partW661k22h22_6 (ChainAt.cons partW661k22h22_7 (ChainAt.cons partW661k22h22_8 (ChainAt.cons partW661k22h22_9 (ChainAt.cons partW661k22h22_10 (ChainAt.cons partW661k22h22_11 (ChainAt.cons partW661k22h22_12 (chainW661k22h22_13)))))))) (ChainAt.cons partW661k22h22_17 (ChainAt.cons partW661k22h22_18 (ChainAt.cons partW661k22h22_19 (ChainAt.cons partW661k22h22_20 (ChainAt.cons partW661k22h22_21 (ChainAt.cons partW661k22h22_22 (ChainAt.cons partW661k22h22_23 (chainW661k22h22_24))))))))

private theorem coverW661k22h22 : Covers false policyW661k22h22 22 22 :=
  ChainAt.cons partW661k22h22_0 (ChainAt.cons partW661k22h22_1 (ChainAt.cons partW661k22h22_2 (ChainAt.cons partW661k22h22_3 (ChainAt.cons partW661k22h22_4 (chainW661k22h22_5)))))

theorem rangeW661k22h22 : Section false 661 689 22 22 :=
  section_of (p:=10959) (u:=100267) (P:=44520) coverW661k22h22 tollW661k22h22 gainW661k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
