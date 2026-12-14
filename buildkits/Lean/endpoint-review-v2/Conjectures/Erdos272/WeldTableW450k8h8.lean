module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 450 to 499, witness sizes 8 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k8h8 : Mid.Policy := ⟨450, 499, 16, 8, 7962, 89272, false⟩

private theorem gainW450k8h8 : WorstPoint.Gram.checkGain false 8 11731 450 50 = true := by
  decide +kernel

private theorem tollW450k8h8 : WorstPoint.crestToll policyW450k8h8 8 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k8h8_0 : entry false policyW450k8h8 8 8 254000 55173 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW450k8h8_1 : entry false policyW450k8h8 8 8 55173 39719 2 944559 0 1000000 = true := by
  decide +kernel

private theorem partW450k8h8_2 : entry false policyW450k8h8 8 8 39719 23481 2 802187 0 1000000 = true := by
  decide +kernel

private theorem partW450k8h8_3 : entry false policyW450k8h8 8 8 23481 7910 2 617943 0 1000000 = true := by
  decide +kernel

private theorem partW450k8h8_4 : entry false policyW450k8h8 8 8 7910 0 2 360755 0 1000000 = true := by
  decide +kernel

private theorem coverW450k8h8 : Covers false policyW450k8h8 8 8 :=
  ChainAt.cons partW450k8h8_0 (ChainAt.cons partW450k8h8_1 (ChainAt.cons partW450k8h8_2 (ChainAt.cons partW450k8h8_3 (ChainAt.endAt partW450k8h8_4))))

theorem rangeW450k8h8 : Section false 450 499 8 8 :=
  section_of (N:=450) (M:=499) (k:=8) (H:=8) (p:=7962) (u:=89272) (P:=11731) coverW450k8h8 tollW450k8h8 gainW450k8h8
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
