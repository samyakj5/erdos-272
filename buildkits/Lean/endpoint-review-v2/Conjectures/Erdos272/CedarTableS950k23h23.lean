module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS950k23h23 : Mid.Policy := ⟨950, 999, 8, 5, 8068, 100254, false⟩

private theorem gainS950k23h23 : WorstPoint.Gram.checkGain true 23 62162 950 50 = true := by
  decide +kernel

private theorem tollS950k23h23 : WorstPoint.hitToll policyS950k23h23 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS950k23h23_0 : entry true policyS950k23h23 23 23 254000 136590 5 1 = true := by
  decide +kernel

private theorem partS950k23h23_1 : entry true policyS950k23h23 23 23 136590 119677 5 1 = true := by
  decide +kernel

private theorem partS950k23h23_2 : entry true policyS950k23h23 23 23 119677 106639 5 1 = true := by
  decide +kernel

private theorem partS950k23h23_3 : entry true policyS950k23h23 23 23 106639 84732 6 999 = true := by
  decide +kernel

private theorem partS950k23h23_4 : entry true policyS950k23h23 23 23 84732 65480 6 0 = true := by
  decide +kernel

private theorem partS950k23h23_5 : entry true policyS950k23h23 23 23 65480 41488 5 0 = true := by
  decide +kernel

private theorem partS950k23h23_6 : entry true policyS950k23h23 23 23 41488 8836 5 0 = true := by
  decide +kernel

private theorem partS950k23h23_7 : entry true policyS950k23h23 23 23 8836 0 2 0 = true := by
  decide +kernel

private theorem coverS950k23h23 : Covers true policyS950k23h23 23 23 :=
  ChainAt.cons partS950k23h23_0 (ChainAt.cons partS950k23h23_1 (ChainAt.cons partS950k23h23_2 (ChainAt.cons partS950k23h23_3 (ChainAt.cons partS950k23h23_4 (ChainAt.cons partS950k23h23_5 (ChainAt.cons partS950k23h23_6 (ChainAt.endAt partS950k23h23_7)))))))

theorem rangeS950k23h23 : Section true 950 999 23 23 :=
  section_of (p:=8068) (u:=100254) (P:=62162) coverS950k23h23 tollS950k23h23 gainS950k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
