module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 23 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k23h26 : Mid.Policy := ⟨632, 689, 8, 5, 12997, 105616, false⟩

private theorem gainS632k23h26 : WorstPoint.Gram.checkGain true 23 59263 632 58 = true := by
  decide +kernel

private theorem tollS632k23h26 : WorstPoint.hitToll policyS632k23h26 27 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k23h26_0 : entry true policyS632k23h26 23 26 254000 167767 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_1 : entry true policyS632k23h26 23 26 167767 147309 5 1641576 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_2 : entry true policyS632k23h26 23 26 147309 126261 5 1538436 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_3 : entry true policyS632k23h26 23 26 126261 103681 5 1424530 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_4 : entry true policyS632k23h26 23 26 103681 67218 5 1291182 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_5 : entry true policyS632k23h26 23 26 67218 24819 5 1040258 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_6 : entry true policyS632k23h26 23 26 24819 0 2 633362 0 1000000 = true := by
  decide +kernel

private theorem coverS632k23h26 : Covers true policyS632k23h26 23 26 :=
  ChainAt.cons partS632k23h26_0 (ChainAt.cons partS632k23h26_1 (ChainAt.cons partS632k23h26_2 (ChainAt.cons partS632k23h26_3 (ChainAt.cons partS632k23h26_4 (ChainAt.cons partS632k23h26_5 (ChainAt.endAt partS632k23h26_6))))))

theorem rangeS632k23h26 : Section true 632 689 23 26 :=
  section_of (p:=12997) (u:=105616) (P:=59263) coverS632k23h26 tollS632k23h26 gainS632k23h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
