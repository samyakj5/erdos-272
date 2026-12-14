module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k24h24 : Mid.Policy := ⟨900, 949, 8, 5, 8804, 101587, false⟩

private theorem gainS900k24h24 : WorstPoint.Gram.checkGain true 24 64370 900 50 = true := by
  decide +kernel

private theorem tollS900k24h24 : WorstPoint.hitToll policyS900k24h24 25 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k24h24_0 : entry true policyS900k24h24 24 24 254000 146887 6 1 = true := by
  decide +kernel

private theorem partS900k24h24_1 : entry true policyS900k24h24 24 24 146887 131744 6 1 = true := by
  decide +kernel

private theorem partS900k24h24_2 : entry true policyS900k24h24 24 24 131744 125238 6 0 = true := by
  decide +kernel

private theorem partS900k24h24_3 : entry true policyS900k24h24 24 24 125238 119831 6 0 = true := by
  decide +kernel

private theorem partS900k24h24_4 : entry true policyS900k24h24 24 24 119831 105634 6 0 = true := by
  decide +kernel

private theorem partS900k24h24_5 : entry true policyS900k24h24 24 24 105634 78520 6 0 = true := by
  decide +kernel

private theorem partS900k24h24_6 : entry true policyS900k24h24 24 24 78520 48034 6 0 = true := by
  decide +kernel

private theorem partS900k24h24_7 : entry true policyS900k24h24 24 24 48034 10691 5 0 = true := by
  decide +kernel

private theorem partS900k24h24_8 : entry true policyS900k24h24 24 24 10691 0 2 0 = true := by
  decide +kernel

private theorem coverS900k24h24 : Covers true policyS900k24h24 24 24 :=
  ChainAt.cons partS900k24h24_0 (ChainAt.cons partS900k24h24_1 (ChainAt.cons partS900k24h24_2 (ChainAt.cons partS900k24h24_3 (ChainAt.cons partS900k24h24_4 (ChainAt.cons partS900k24h24_5 (ChainAt.cons partS900k24h24_6 (ChainAt.cons partS900k24h24_7 (ChainAt.endAt partS900k24h24_8))))))))

theorem rangeS900k24h24 : Section true 900 949 24 24 :=
  section_of (p:=8804) (u:=101587) (P:=64370) coverS900k24h24 tollS900k24h24 gainS900k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
