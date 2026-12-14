module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 450 to 499, witness sizes 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k9h9 : Mid.Policy := ⟨450, 499, 18, 9, 9054, 90715, false⟩

private theorem gainW450k9h9 : WorstPoint.Gram.checkGain false 9 14612 450 50 = true := by
  decide +kernel

private theorem tollW450k9h9 : WorstPoint.crestToll policyW450k9h9 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k9h9_0 : entry false policyW450k9h9 9 9 254000 91508 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_1 : entry false policyW450k9h9 9 9 91508 82325 2 1215013 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_2 : entry false policyW450k9h9 9 9 82325 72196 2 1152695 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_3 : entry false policyW450k9h9 9 9 72196 61026 2 1079775 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_4 : entry false policyW450k9h9 9 9 61026 50830 2 993139 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_5 : entry false policyW450k9h9 9 9 50830 41803 2 906823 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_6 : entry false policyW450k9h9 9 9 41803 34476 2 822833 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_7 : entry false policyW450k9h9 9 9 34476 28770 2 747711 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_8 : entry false policyW450k9h9 9 9 28770 20821 3 683471 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_9 : entry false policyW450k9h9 9 9 20821 9118 3 582181 0 1000000 = true := by
  decide +kernel

private theorem partW450k9h9_10 : entry false policyW450k9h9 9 9 9118 0 3 386955 0 1000000 = true := by
  decide +kernel

private theorem coverW450k9h9 : Covers false policyW450k9h9 9 9 :=
  ChainAt.cons partW450k9h9_0 (ChainAt.cons partW450k9h9_1 (ChainAt.cons partW450k9h9_2 (ChainAt.cons partW450k9h9_3 (ChainAt.cons partW450k9h9_4 (ChainAt.cons partW450k9h9_5 (ChainAt.cons partW450k9h9_6 (ChainAt.cons partW450k9h9_7 (ChainAt.cons partW450k9h9_8 (ChainAt.cons partW450k9h9_9 (ChainAt.endAt partW450k9h9_10))))))))))

theorem rangeW450k9h9 : Section false 450 499 9 9 :=
  section_of (N:=450) (M:=499) (k:=9) (H:=9) (p:=9054) (u:=90715) (P:=14612) coverW450k9h9 tollW450k9h9 gainW450k9h9
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
