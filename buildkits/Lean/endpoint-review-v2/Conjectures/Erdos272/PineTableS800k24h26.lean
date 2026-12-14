module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k24h26 : Mid.Policy := ⟨800, 849, 3, 2, 10234, 103151, false⟩

private theorem gainS800k24h26 : WorstPoint.Gram.checkGain true 24 63446 800 50 = true := by
  decide +kernel

private theorem tollS800k24h26 : WorstPoint.hitToll policyS800k24h26 27 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k24h26_0 : entry true policyS800k24h26 24 26 254000 159721 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k24h26_1 : entry true policyS800k24h26 24 26 159721 135835 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k24h26_2 : entry true policyS800k24h26 24 26 135835 113729 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k24h26_3 : entry true policyS800k24h26 24 26 113729 82903 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k24h26_4 : entry true policyS800k24h26 24 26 82903 48165 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k24h26_5 : entry true policyS800k24h26 24 26 48165 6237 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k24h26_6 : entry true policyS800k24h26 24 26 6237 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem coverS800k24h26 : Covers true policyS800k24h26 24 26 :=
  ChainAt.cons partS800k24h26_0 (ChainAt.cons partS800k24h26_1 (ChainAt.cons partS800k24h26_2 (ChainAt.cons partS800k24h26_3 (ChainAt.cons partS800k24h26_4 (ChainAt.cons partS800k24h26_5 (ChainAt.endAt partS800k24h26_6))))))

theorem rangeS800k24h26 : Section true 800 849 24 26 :=
  section_of (p:=10234) (u:=103151) (P:=63446) coverS800k24h26 tollS800k24h26 gainS800k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
