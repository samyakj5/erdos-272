module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 450 to 499, witness sizes 6 to 7. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k6h7 : Mid.Policy := ⟨450, 499, 12, 6, 7207, 86147, false⟩

private theorem gainW450k6h7 : WorstPoint.Gram.checkGain false 6 5494 450 50 = true := by
  decide +kernel

private theorem tollW450k6h7 : WorstPoint.crestToll policyW450k6h7 7 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k6h7_0 : entry false policyW450k6h7 6 7 254000 24965 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW450k6h7_2 : entry false policyW450k6h7 6 7 24965 20421 2 637015 0 25622 = true := by
  decide +kernel

private theorem partW450k6h7_3 : entry false policyW450k6h7 6 7 20421 11745 2 576611 0 25622 = true := by
  decide +kernel

private theorem partW450k6h7_4 : entry false policyW450k6h7 6 7 11745 0 2 438499 0 25622 = true := by
  decide +kernel

private theorem partW450k6h7_5 : entry false policyW450k6h7 6 7 24965 13110 2 500195 25622 1000000 = true := by
  decide +kernel

private theorem partW450k6h7_6 : entry false policyW450k6h7 6 7 13110 0 2 142327 25622 1000000 = true := by
  decide +kernel

private theorem chainW450k6h7_1 : ChainAt false policyW450k6h7 6 7 24965 0 1000000 :=
  ChainAt.split (mid:=25622) (ChainAt.cons partW450k6h7_2 (ChainAt.cons partW450k6h7_3 (ChainAt.endAt partW450k6h7_4))) (ChainAt.cons partW450k6h7_5 (ChainAt.endAt partW450k6h7_6))

private theorem coverW450k6h7 : Covers false policyW450k6h7 6 7 :=
  ChainAt.cons partW450k6h7_0 (chainW450k6h7_1)

theorem rangeW450k6h7 : Section false 450 499 6 7 :=
  section_of (N:=450) (M:=499) (k:=6) (H:=7) (p:=7207) (u:=86147) (P:=5494) coverW450k6h7 tollW450k6h7 gainW450k6h7
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
