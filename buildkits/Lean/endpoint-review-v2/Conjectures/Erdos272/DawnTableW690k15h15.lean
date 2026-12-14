module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k15h15 : Mid.Policy := ⟨690, 739, 8, 5, 8530, 95121, false⟩

private theorem gainW690k15h15 : WorstPoint.Gram.checkGain false 15 32163 690 50 = true := by
  decide +kernel

private theorem tollW690k15h15 : WorstPoint.hitToll policyW690k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k15h15_0 : entry false policyW690k15h15 15 15 254000 138251 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_1 : entry false policyW690k15h15 15 15 138251 112127 3 1490487 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_2 : entry false policyW690k15h15 15 15 112127 90976 3 1342617 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_3 : entry false policyW690k15h15 15 15 90976 77104 3 1209691 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_4 : entry false policyW690k15h15 15 15 77104 68412 3 1113907 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_5 : entry false policyW690k15h15 15 15 68412 62610 3 1049429 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_6 : entry false policyW690k15h15 15 15 62610 58180 4 1004081 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_7 : entry false policyW690k15h15 15 15 58180 54370 4 968023 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_8 : entry false policyW690k15h15 15 15 54370 50764 4 935897 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_9 : entry false policyW690k15h15 15 15 50764 47514 4 904437 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_10 : entry false policyW690k15h15 15 15 47514 44619 4 875111 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_11 : entry false policyW690k15h15 15 15 44619 41959 4 848131 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_12 : entry false policyW690k15h15 15 15 41959 39477 4 822557 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_13 : entry false policyW690k15h15 15 15 39477 37175 4 797955 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_14 : entry false policyW690k15h15 15 15 37175 35012 4 774435 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_15 : entry false policyW690k15h15 15 15 35012 32839 4 751661 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_16 : entry false policyW690k15h15 15 15 32839 30787 4 728063 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_17 : entry false policyW690k15h15 15 15 30787 28689 4 705051 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_18 : entry false policyW690k15h15 15 15 28689 26679 4 680715 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_19 : entry false policyW690k15h15 15 15 26679 24707 4 656551 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_20 : entry false policyW690k15h15 15 15 24707 22761 4 631941 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_21 : entry false policyW690k15h15 15 15 22761 20851 4 606671 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_22 : entry false policyW690k15h15 15 15 20851 18901 4 580797 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_23 : entry false policyW690k15h15 15 15 18901 15664 3 553124 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_24 : entry false policyW690k15h15 15 15 15664 5180 3 503824 0 1000000 = true := by
  decide +kernel

private theorem partW690k15h15_25 : entry false policyW690k15h15 15 15 5180 0 2 291090 0 1000000 = true := by
  decide +kernel

private theorem chainW690k15h15_13 : ChainAt false policyW690k15h15 15 15 39477 0 1000000 :=
  ChainAt.cons partW690k15h15_13 (ChainAt.cons partW690k15h15_14 (ChainAt.cons partW690k15h15_15 (ChainAt.cons partW690k15h15_16 (ChainAt.cons partW690k15h15_17 (ChainAt.cons partW690k15h15_18 (ChainAt.cons partW690k15h15_19 (ChainAt.cons partW690k15h15_20 (ChainAt.cons partW690k15h15_21 (ChainAt.cons partW690k15h15_22 (ChainAt.cons partW690k15h15_23 (ChainAt.cons partW690k15h15_24 (ChainAt.endAt partW690k15h15_25))))))))))))

private theorem coverW690k15h15 : Covers false policyW690k15h15 15 15 :=
  ChainAt.cons partW690k15h15_0 (ChainAt.cons partW690k15h15_1 (ChainAt.cons partW690k15h15_2 (ChainAt.cons partW690k15h15_3 (ChainAt.cons partW690k15h15_4 (ChainAt.cons partW690k15h15_5 (ChainAt.cons partW690k15h15_6 (ChainAt.cons partW690k15h15_7 (ChainAt.cons partW690k15h15_8 (ChainAt.cons partW690k15h15_9 (ChainAt.cons partW690k15h15_10 (ChainAt.cons partW690k15h15_11 (ChainAt.cons partW690k15h15_12 (chainW690k15h15_13)))))))))))))

theorem rangeW690k15h15 : Section false 690 739 15 15 :=
  section_of (p:=8530) (u:=95121) (P:=32163) coverW690k15h15 tollW690k15h15 gainW690k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
