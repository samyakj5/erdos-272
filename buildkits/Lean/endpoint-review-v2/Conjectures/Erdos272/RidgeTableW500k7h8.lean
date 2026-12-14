module

public import Conjectures.Erdos272.RidgeChain

/-! Refined column bounds for boards 500 to 574, witness sizes 7 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RidgeCheck
open Conjectures.Erdos272.ShortBound.BasinCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k7h8 : Mid.Policy := ⟨500, 574, 2, 1, 7356, 87644, false⟩

private theorem gainW500k7h8 : WorstPoint.Gram.checkGain false 7 8975 500 75 = true := by
  decide +kernel

private theorem tollW500k7h8 : WorstPoint.crestToll policyW500k7h8 8 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k7h8_0 : entry false policyW500k7h8 7 8 254000 42356 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW500k7h8_1 : entry false policyW500k7h8 7 8 42356 36728 2 828225 0 1000000 = true := by
  decide +kernel

private theorem partW500k7h8_2 : entry false policyW500k7h8 7 8 36728 27976 2 771585 0 1000000 = true := by
  decide +kernel

private theorem partW500k7h8_3 : entry false policyW500k7h8 7 8 27976 16001 2 674043 0 1000000 = true := by
  decide +kernel

private theorem partW500k7h8_4 : entry false policyW500k7h8 7 8 16001 838 2 510983 0 1000000 = true := by
  decide +kernel

private theorem partW500k7h8_5 : entry false policyW500k7h8 7 8 838 0 2 120795 0 1000000 = true := by
  decide +kernel

private theorem coverW500k7h8 : Covers false policyW500k7h8 7 8 :=
  ChainAt.cons partW500k7h8_0 (ChainAt.cons partW500k7h8_1 (ChainAt.cons partW500k7h8_2 (ChainAt.cons partW500k7h8_3 (ChainAt.cons partW500k7h8_4 (ChainAt.endAt partW500k7h8_5)))))

theorem rangeW500k7h8 : Section false 500 574 7 8 :=
  section_of (N:=500) (M:=574) (k:=7) (H:=8) (p:=7356) (u:=87644) (P:=8975) coverW500k7h8 tollW500k7h8 gainW500k7h8
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.RidgeCheck
