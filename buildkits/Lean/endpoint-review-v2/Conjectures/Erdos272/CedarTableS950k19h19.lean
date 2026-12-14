module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS950k19h19 : Mid.Policy := ⟨950, 999, 8, 5, 7273, 97462, false⟩

private theorem gainS950k19h19 : WorstPoint.Gram.checkGain true 19 51004 950 50 = true := by
  decide +kernel

private theorem tollS950k19h19 : WorstPoint.hitToll policyS950k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS950k19h19_0 : entry true policyS950k19h19 19 19 254000 125587 4 1 = true := by
  decide +kernel

private theorem partS950k19h19_1 : entry true policyS950k19h19 19 19 125587 106046 4 1 = true := by
  decide +kernel

private theorem partS950k19h19_2 : entry true policyS950k19h19 19 19 106046 70887 5 999 = true := by
  decide +kernel

private theorem partS950k19h19_3 : entry true policyS950k19h19 19 19 70887 51292 5 999 = true := by
  decide +kernel

private theorem partS950k19h19_4 : entry true policyS950k19h19 19 19 51292 39800 5 999 = true := by
  decide +kernel

private theorem partS950k19h19_5 : entry true policyS950k19h19 19 19 39800 32491 5 999 = true := by
  decide +kernel

private theorem partS950k19h19_6 : entry true policyS950k19h19 19 19 32491 23397 5 0 = true := by
  decide +kernel

private theorem partS950k19h19_7 : entry true policyS950k19h19 19 19 23397 4346 5 0 = true := by
  decide +kernel

private theorem partS950k19h19_8 : entry true policyS950k19h19 19 19 4346 0 1 1 = true := by
  decide +kernel

private theorem coverS950k19h19 : Covers true policyS950k19h19 19 19 :=
  ChainAt.cons partS950k19h19_0 (ChainAt.cons partS950k19h19_1 (ChainAt.cons partS950k19h19_2 (ChainAt.cons partS950k19h19_3 (ChainAt.cons partS950k19h19_4 (ChainAt.cons partS950k19h19_5 (ChainAt.cons partS950k19h19_6 (ChainAt.cons partS950k19h19_7 (ChainAt.endAt partS950k19h19_8))))))))

theorem rangeS950k19h19 : Section true 950 999 19 19 :=
  section_of (p:=7273) (u:=97462) (P:=51004) coverS950k19h19 tollS950k19h19 gainS950k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
