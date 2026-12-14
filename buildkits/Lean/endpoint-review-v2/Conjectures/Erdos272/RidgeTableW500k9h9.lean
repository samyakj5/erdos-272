module

public import Conjectures.Erdos272.RidgeChain

/-! Refined column bounds for boards 500 to 574, witness sizes 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RidgeCheck
open Conjectures.Erdos272.ShortBound.BasinCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k9h9 : Mid.Policy := ⟨500, 574, 2, 1, 8357, 90254, false⟩

private theorem gainW500k9h9 : WorstPoint.Gram.checkGain false 9 14969 500 75 = true := by
  decide +kernel

private theorem tollW500k9h9 : WorstPoint.crestToll policyW500k9h9 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k9h9_0 : entry false policyW500k9h9 9 9 254000 73746 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW500k9h9_1 : entry false policyW500k9h9 9 9 73746 55888 2 1091251 0 1000000 = true := by
  decide +kernel

private theorem partW500k9h9_2 : entry false policyW500k9h9 9 9 55888 38304 2 950627 0 1000000 = true := by
  decide +kernel

private theorem partW500k9h9_3 : entry false policyW500k9h9 9 9 38304 23569 2 787859 0 1000000 = true := by
  decide +kernel

private theorem partW500k9h9_4 : entry false policyW500k9h9 9 9 23569 9220 3 619089 0 1000000 = true := by
  decide +kernel

private theorem partW500k9h9_5 : entry false policyW500k9h9 9 9 9220 0 3 389085 0 1000000 = true := by
  decide +kernel

private theorem coverW500k9h9 : Covers false policyW500k9h9 9 9 :=
  ChainAt.cons partW500k9h9_0 (ChainAt.cons partW500k9h9_1 (ChainAt.cons partW500k9h9_2 (ChainAt.cons partW500k9h9_3 (ChainAt.cons partW500k9h9_4 (ChainAt.endAt partW500k9h9_5)))))

theorem rangeW500k9h9 : Section false 500 574 9 9 :=
  section_of (N:=500) (M:=574) (k:=9) (H:=9) (p:=8357) (u:=90254) (P:=14969) coverW500k9h9 tollW500k9h9 gainW500k9h9
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.RidgeCheck
