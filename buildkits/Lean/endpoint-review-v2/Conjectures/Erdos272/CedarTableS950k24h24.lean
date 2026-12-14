module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS950k24h24 : Mid.Policy := ⟨950, 999, 8, 5, 8337, 100944, false⟩

private theorem gainS950k24h24 : WorstPoint.Gram.checkGain true 24 64918 950 50 = true := by
  decide +kernel

private theorem tollS950k24h24 : WorstPoint.hitToll policyS950k24h24 25 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS950k24h24_0 : entry true policyS950k24h24 24 24 254000 140576 5 1 = true := by
  decide +kernel

private theorem partS950k24h24_1 : entry true policyS950k24h24 24 24 140576 123266 6 1 = true := by
  decide +kernel

private theorem partS950k24h24_2 : entry true policyS950k24h24 24 24 123266 111684 6 1 = true := by
  decide +kernel

private theorem partS950k24h24_3 : entry true policyS950k24h24 24 24 111684 96400 6 0 = true := by
  decide +kernel

private theorem partS950k24h24_4 : entry true policyS950k24h24 24 24 96400 69632 6 0 = true := by
  decide +kernel

private theorem partS950k24h24_5 : entry true policyS950k24h24 24 24 69632 38788 6 0 = true := by
  decide +kernel

private theorem partS950k24h24_6 : entry true policyS950k24h24 24 24 38788 0 5 0 = true := by
  decide +kernel

private theorem coverS950k24h24 : Covers true policyS950k24h24 24 24 :=
  ChainAt.cons partS950k24h24_0 (ChainAt.cons partS950k24h24_1 (ChainAt.cons partS950k24h24_2 (ChainAt.cons partS950k24h24_3 (ChainAt.cons partS950k24h24_4 (ChainAt.cons partS950k24h24_5 (ChainAt.endAt partS950k24h24_6))))))

theorem rangeS950k24h24 : Section true 950 999 24 24 :=
  section_of (p:=8337) (u:=100944) (P:=64918) coverS950k24h24 tollS950k24h24 gainS950k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
