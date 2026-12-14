module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 799, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW770k22h22 : Mid.Policy := ⟨770, 799, 8, 5, 9423, 99183, false⟩

private theorem gainW770k22h22 : WorstPoint.Gram.checkGain false 22 47333 770 30 = true := by
  decide +kernel

private theorem tollW770k22h22 : WorstPoint.hitToll policyW770k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW770k22h22_0 : entry false policyW770k22h22 22 22 254000 150151 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_1 : entry false policyW770k22h22 22 22 150151 135004 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_2 : entry false policyW770k22h22 22 22 135004 129440 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_3 : entry false policyW770k22h22 22 22 129440 127396 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_4 : entry false policyW770k22h22 22 22 127396 126574 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_5 : entry false policyW770k22h22 22 22 126574 126139 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_7 : entry false policyW770k22h22 22 22 126139 117669 6 1999 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_8 : entry false policyW770k22h22 22 22 117669 109292 6 1999 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_9 : entry false policyW770k22h22 22 22 109292 104510 5 1000 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_10 : entry false policyW770k22h22 22 22 104510 98678 5 1000 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_11 : entry false policyW770k22h22 22 22 98678 91916 5 1000 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_12 : entry false policyW770k22h22 22 22 91916 83488 5 1000 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_13 : entry false policyW770k22h22 22 22 83488 73391 5 1000 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_14 : entry false policyW770k22h22 22 22 73391 58238 5 1108498 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_15 : entry false policyW770k22h22 22 22 58238 37026 5 968104 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_16 : entry false policyW770k22h22 22 22 37026 3878 5 772486 0 148061 = true := by
  decide +kernel

private theorem partW770k22h22_17 : entry false policyW770k22h22 22 22 3878 0 2 251896 0 148061 = true := by
  decide +kernel

private theorem chainW770k22h22_13 : ChainAt false policyW770k22h22 22 22 83488 0 148061 :=
  ChainAt.cons partW770k22h22_13 (ChainAt.cons partW770k22h22_14 (ChainAt.cons partW770k22h22_15 (ChainAt.cons partW770k22h22_16 (ChainAt.endAt partW770k22h22_17))))

private theorem partW770k22h22_18 : entry false policyW770k22h22 22 22 126139 117952 5 1999 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_19 : entry false policyW770k22h22 22 22 117952 113548 6 1999 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_20 : entry false policyW770k22h22 22 22 113548 110817 6 1999 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_21 : entry false policyW770k22h22 22 22 110817 109089 6 1999 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_22 : entry false policyW770k22h22 22 22 109089 107170 5 1000 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_23 : entry false policyW770k22h22 22 22 107170 104690 5 1000 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_24 : entry false policyW770k22h22 22 22 104690 101248 5 1000 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_25 : entry false policyW770k22h22 22 22 101248 96753 5 1000 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_26 : entry false policyW770k22h22 22 22 96753 90716 5 1000 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_27 : entry false policyW770k22h22 22 22 90716 82241 5 1000 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_28 : entry false policyW770k22h22 22 22 82241 68587 5 1284706 148061 1000000 = true := by
  decide +kernel

private theorem partW770k22h22_29 : entry false policyW770k22h22 22 22 68587 44680 5 1056816 148061 1000000 = true := by
  decide +kernel

private theorem chainW770k22h22_30 : ChainAt false policyW770k22h22 22 22 44680 148061 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44680) < 148061)

private theorem chainW770k22h22_24 : ChainAt false policyW770k22h22 22 22 104690 148061 1000000 :=
  ChainAt.cons partW770k22h22_24 (ChainAt.cons partW770k22h22_25 (ChainAt.cons partW770k22h22_26 (ChainAt.cons partW770k22h22_27 (ChainAt.cons partW770k22h22_28 (ChainAt.cons partW770k22h22_29 (chainW770k22h22_30))))))

private theorem chainW770k22h22_6 : ChainAt false policyW770k22h22 22 22 126139 0 1000000 :=
  ChainAt.split (mid:=148061) (ChainAt.cons partW770k22h22_7 (ChainAt.cons partW770k22h22_8 (ChainAt.cons partW770k22h22_9 (ChainAt.cons partW770k22h22_10 (ChainAt.cons partW770k22h22_11 (ChainAt.cons partW770k22h22_12 (chainW770k22h22_13))))))) (ChainAt.cons partW770k22h22_18 (ChainAt.cons partW770k22h22_19 (ChainAt.cons partW770k22h22_20 (ChainAt.cons partW770k22h22_21 (ChainAt.cons partW770k22h22_22 (ChainAt.cons partW770k22h22_23 (chainW770k22h22_24)))))))

private theorem coverW770k22h22 : Covers false policyW770k22h22 22 22 :=
  ChainAt.cons partW770k22h22_0 (ChainAt.cons partW770k22h22_1 (ChainAt.cons partW770k22h22_2 (ChainAt.cons partW770k22h22_3 (ChainAt.cons partW770k22h22_4 (ChainAt.cons partW770k22h22_5 (chainW770k22h22_6))))))

theorem rangeW770k22h22 : Section false 770 799 22 22 :=
  section_of (p:=9423) (u:=99183) (P:=47333) coverW770k22h22 tollW770k22h22 gainW770k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
