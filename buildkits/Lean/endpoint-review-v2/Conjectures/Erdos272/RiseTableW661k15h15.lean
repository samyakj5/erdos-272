module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW661k15h15 : Mid.Policy := ⟨661, 689, 8, 5, 8795, 95555, false⟩

private theorem gainW661k15h15 : WorstPoint.Gram.checkGain false 15 31535 661 29 = true := by
  decide +kernel

private theorem tollW661k15h15 : WorstPoint.hitToll policyW661k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW661k15h15_0 : entry false policyW661k15h15 15 15 254000 140622 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_1 : entry false policyW661k15h15 15 15 140622 113205 3 1503185 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_2 : entry false policyW661k15h15 15 15 113205 91488 3 1349041 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_3 : entry false policyW661k15h15 15 15 91488 78149 3 1213081 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_4 : entry false policyW661k15h15 15 15 78149 67744 4 1121407 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_5 : entry false policyW661k15h15 15 15 67744 59404 4 1044309 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_6 : entry false policyW661k15h15 15 15 59404 52353 4 978119 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_7 : entry false policyW661k15h15 15 15 52353 46688 4 918433 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_8 : entry false policyW661k15h15 15 15 46688 42053 4 867499 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_9 : entry false policyW661k15h15 15 15 42053 38195 4 823475 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_10 : entry false policyW661k15h15 15 15 38195 34776 4 784943 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_11 : entry false policyW661k15h15 15 15 34776 31854 4 749135 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_12 : entry false policyW661k15h15 15 15 31854 29190 4 717109 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_13 : entry false policyW661k15h15 15 15 29190 26914 4 686605 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_14 : entry false policyW661k15h15 15 15 26914 24921 4 659421 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_15 : entry false policyW661k15h15 15 15 24921 23153 4 634657 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_16 : entry false policyW661k15h15 15 15 23153 21525 4 611847 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_17 : entry false policyW661k15h15 15 15 21525 18161 4 590058 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_18 : entry false policyW661k15h15 15 15 18161 8620 4 542252 0 1000000 = true := by
  decide +kernel

private theorem partW661k15h15_19 : entry false policyW661k15h15 15 15 8620 0 2 374576 0 1000000 = true := by
  decide +kernel

private theorem chainW661k15h15_13 : ChainAt false policyW661k15h15 15 15 29190 0 1000000 :=
  ChainAt.cons partW661k15h15_13 (ChainAt.cons partW661k15h15_14 (ChainAt.cons partW661k15h15_15 (ChainAt.cons partW661k15h15_16 (ChainAt.cons partW661k15h15_17 (ChainAt.cons partW661k15h15_18 (ChainAt.endAt partW661k15h15_19))))))

private theorem coverW661k15h15 : Covers false policyW661k15h15 15 15 :=
  ChainAt.cons partW661k15h15_0 (ChainAt.cons partW661k15h15_1 (ChainAt.cons partW661k15h15_2 (ChainAt.cons partW661k15h15_3 (ChainAt.cons partW661k15h15_4 (ChainAt.cons partW661k15h15_5 (ChainAt.cons partW661k15h15_6 (ChainAt.cons partW661k15h15_7 (ChainAt.cons partW661k15h15_8 (ChainAt.cons partW661k15h15_9 (ChainAt.cons partW661k15h15_10 (ChainAt.cons partW661k15h15_11 (ChainAt.cons partW661k15h15_12 (chainW661k15h15_13)))))))))))))

theorem rangeW661k15h15 : Section false 661 689 15 15 :=
  section_of (p:=8795) (u:=95555) (P:=31535) coverW661k15h15 tollW661k15h15 gainW661k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
