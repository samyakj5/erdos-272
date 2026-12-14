module

public import Conjectures.Erdos272.RidgeChain

/-! Refined column bounds for boards 500 to 574, witness sizes 7 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RidgeCheck
open Conjectures.Erdos272.ShortBound.BasinCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k7h8 : Mid.Policy := ⟨500, 574, 2, 1, 8357, 89160, false⟩

private theorem gainS500k7h8 : WorstPoint.Gram.checkGain true 7 12457 500 75 = true := by
  decide +kernel

private theorem tollS500k7h8 : WorstPoint.crestToll policyS500k7h8 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k7h8_0 : entry true policyS500k7h8 7 8 254000 40840 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS500k7h8_1 : entry true policyS500k7h8 7 8 40840 22995 2 813359 0 1000000 = true := by
  decide +kernel

private theorem partS500k7h8_2 : entry true policyS500k7h8 7 8 22995 5369 2 611567 0 1000000 = true := by
  decide +kernel

private theorem partS500k7h8_3 : entry true policyS500k7h8 7 8 5369 0 2 298095 0 1000000 = true := by
  decide +kernel

private theorem coverS500k7h8 : Covers true policyS500k7h8 7 8 :=
  ChainAt.cons partS500k7h8_0 (ChainAt.cons partS500k7h8_1 (ChainAt.cons partS500k7h8_2 (ChainAt.endAt partS500k7h8_3)))

theorem rangeS500k7h8 : Section true 500 574 7 8 :=
  section_of (N:=500) (M:=574) (k:=7) (H:=8) (p:=8357) (u:=89160) (P:=12457) coverS500k7h8 tollS500k7h8 gainS500k7h8
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.RidgeCheck
