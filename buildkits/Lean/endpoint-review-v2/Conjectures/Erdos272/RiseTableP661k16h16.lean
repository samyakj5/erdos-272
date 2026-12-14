module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP661k16h16 : Mid.Policy := ⟨661, 689, 8, 5, 9017, 96362, false⟩

private theorem gainP661k16h16 : WorstPoint.Gram.checkGain false 16 33758 661 29 = true := by
  decide +kernel

private theorem tollP661k16h16 : WorstPoint.hitToll policyP661k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP661k16h16_0 : entry false policyP661k16h16 16 16 254000 145812 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_1 : entry false policyP661k16h16 16 16 145812 114679 3 1530615 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_2 : entry false policyP661k16h16 16 16 114679 92440 4 1357773 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_3 : entry false policyP661k16h16 16 16 92440 75768 4 1219359 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_4 : entry false policyP661k16h16 16 16 75768 63591 4 1104241 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_5 : entry false policyP661k16h16 16 16 63591 54596 4 1011893 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_6 : entry false policyP661k16h16 16 16 54596 47993 4 937833 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_7 : entry false policyP661k16h16 16 16 47993 42975 4 879495 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_8 : entry false policyP661k16h16 16 16 42975 39192 4 832419 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_9 : entry false policyP661k16h16 16 16 39192 36390 4 795081 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_10 : entry false policyP661k16h16 16 16 36390 34083 4 766249 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_11 : entry false policyP661k16h16 16 16 34083 32234 4 741665 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_12 : entry false policyP661k16h16 16 16 32234 30834 4 721355 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_13 : entry false policyP661k16h16 16 16 30834 29706 4 705587 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_14 : entry false policyP661k16h16 16 16 29706 27103 4 692618 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_15 : entry false policyP661k16h16 16 16 27103 20756 4 661720 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_16 : entry false policyP661k16h16 16 16 20756 4895 4 579478 0 1000000 = true := by
  decide +kernel

private theorem partP661k16h16_17 : entry false policyP661k16h16 16 16 4895 0 2 283058 0 1000000 = true := by
  decide +kernel

private theorem chainP661k16h16_13 : ChainAt false policyP661k16h16 16 16 30834 0 1000000 :=
  ChainAt.cons partP661k16h16_13 (ChainAt.cons partP661k16h16_14 (ChainAt.cons partP661k16h16_15 (ChainAt.cons partP661k16h16_16 (ChainAt.endAt partP661k16h16_17))))

private theorem coverP661k16h16 : Covers false policyP661k16h16 16 16 :=
  ChainAt.cons partP661k16h16_0 (ChainAt.cons partP661k16h16_1 (ChainAt.cons partP661k16h16_2 (ChainAt.cons partP661k16h16_3 (ChainAt.cons partP661k16h16_4 (ChainAt.cons partP661k16h16_5 (ChainAt.cons partP661k16h16_6 (ChainAt.cons partP661k16h16_7 (ChainAt.cons partP661k16h16_8 (ChainAt.cons partP661k16h16_9 (ChainAt.cons partP661k16h16_10 (ChainAt.cons partP661k16h16_11 (ChainAt.cons partP661k16h16_12 (chainP661k16h16_13)))))))))))))

theorem rangeP661k16h16 : Section false 661 689 16 16 :=
  section_of (p:=9017) (u:=96362) (P:=33758) coverP661k16h16 tollP661k16h16 gainP661k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
