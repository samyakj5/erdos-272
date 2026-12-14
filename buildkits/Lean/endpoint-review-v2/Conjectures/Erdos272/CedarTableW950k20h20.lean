module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k20h20 : Mid.Policy := ⟨950, 999, 8, 5, 7273, 96275, false⟩

private theorem gainW950k20h20 : WorstPoint.Gram.checkGain false 20 46259 950 50 = true := by
  decide +kernel

private theorem tollW950k20h20 : WorstPoint.hitToll policyW950k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k20h20_0 : entry false policyW950k20h20 20 20 254000 132850 4 999 = true := by
  decide +kernel

private theorem partW950k20h20_1 : entry false policyW950k20h20 20 20 132850 114575 4 999 = true := by
  decide +kernel

private theorem partW950k20h20_2 : entry false policyW950k20h20 20 20 114575 97664 4 999 = true := by
  decide +kernel

private theorem partW950k20h20_3 : entry false policyW950k20h20 20 20 97664 72527 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_4 : entry false policyW950k20h20 20 20 72527 58669 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_5 : entry false policyW950k20h20 20 20 58669 50629 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_6 : entry false policyW950k20h20 20 20 50629 45837 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_7 : entry false policyW950k20h20 20 20 45837 42845 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_8 : entry false policyW950k20h20 20 20 42845 40850 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_9 : entry false policyW950k20h20 20 20 40850 39603 5 999 = true := by
  decide +kernel

private theorem partW950k20h20_10 : entry false policyW950k20h20 20 20 39603 37915 5 0 = true := by
  decide +kernel

private theorem partW950k20h20_11 : entry false policyW950k20h20 20 20 37915 34840 5 0 = true := by
  decide +kernel

private theorem partW950k20h20_12 : entry false policyW950k20h20 20 20 34840 28989 5 0 = true := by
  decide +kernel

private theorem partW950k20h20_13 : entry false policyW950k20h20 20 20 28989 17558 5 0 = true := by
  decide +kernel

private theorem partW950k20h20_14 : entry false policyW950k20h20 20 20 17558 0 3 0 = true := by
  decide +kernel

private theorem coverW950k20h20 : Covers false policyW950k20h20 20 20 :=
  ChainAt.cons partW950k20h20_0 (ChainAt.cons partW950k20h20_1 (ChainAt.cons partW950k20h20_2 (ChainAt.cons partW950k20h20_3 (ChainAt.cons partW950k20h20_4 (ChainAt.cons partW950k20h20_5 (ChainAt.cons partW950k20h20_6 (ChainAt.cons partW950k20h20_7 (ChainAt.cons partW950k20h20_8 (ChainAt.cons partW950k20h20_9 (ChainAt.cons partW950k20h20_10 (ChainAt.cons partW950k20h20_11 (ChainAt.cons partW950k20h20_12 (ChainAt.cons partW950k20h20_13 (ChainAt.endAt partW950k20h20_14))))))))))))))

theorem rangeW950k20h20 : Section false 950 999 20 20 :=
  section_of (p:=7273) (u:=96275) (P:=46259) coverW950k20h20 tollW950k20h20 gainW950k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
