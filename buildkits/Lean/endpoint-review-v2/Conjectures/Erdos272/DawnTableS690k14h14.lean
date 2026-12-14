module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k14h14 : Mid.Policy := ⟨690, 739, 8, 5, 8530, 95975, false⟩

private theorem gainS690k14h14 : WorstPoint.Gram.checkGain true 14 34687 690 50 = true := by
  decide +kernel

private theorem tollS690k14h14 : WorstPoint.hitToll policyS690k14h14 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k14h14_0 : entry true policyS690k14h14 14 14 254000 128465 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_1 : entry true policyS690k14h14 14 14 128465 97881 3 1436883 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_2 : entry true policyS690k14h14 14 14 97881 71945 3 1254639 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_3 : entry true policyS690k14h14 14 14 71945 55162 3 1076105 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_4 : entry true policyS690k14h14 14 14 55162 43538 4 942665 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_5 : entry true policyS690k14h14 14 14 43538 33128 4 837833 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_6 : entry true policyS690k14h14 14 14 33128 23181 4 731245 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_7 : entry true policyS690k14h14 14 14 23181 13399 4 612215 0 1000000 = true := by
  decide +kernel

private theorem partS690k14h14_8 : entry true policyS690k14h14 14 14 13399 0 3 466218 0 1000000 = true := by
  decide +kernel

private theorem coverS690k14h14 : Covers true policyS690k14h14 14 14 :=
  ChainAt.cons partS690k14h14_0 (ChainAt.cons partS690k14h14_1 (ChainAt.cons partS690k14h14_2 (ChainAt.cons partS690k14h14_3 (ChainAt.cons partS690k14h14_4 (ChainAt.cons partS690k14h14_5 (ChainAt.cons partS690k14h14_6 (ChainAt.cons partS690k14h14_7 (ChainAt.endAt partS690k14h14_8))))))))

theorem rangeS690k14h14 : Section true 690 739 14 14 :=
  section_of (p:=8530) (u:=95975) (P:=34687) coverS690k14h14 tollS690k14h14 gainS690k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
