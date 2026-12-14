module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k12h12 : Mid.Policy := ⟨690, 739, 8, 5, 7736, 94003, false⟩

private theorem gainS690k12h12 : WorstPoint.Gram.checkGain true 12 28859 690 50 = true := by
  decide +kernel

private theorem tollS690k12h12 : WorstPoint.hitToll policyS690k12h12 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k12h12_0 : entry true policyS690k12h12 12 12 254000 108615 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_1 : entry true policyS690k12h12 12 12 108615 71382 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_2 : entry true policyS690k12h12 12 12 71382 52388 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_3 : entry true policyS690k12h12 12 12 52388 38848 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_4 : entry true policyS690k12h12 12 12 38848 28940 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_5 : entry true policyS690k12h12 12 12 28940 21621 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_6 : entry true policyS690k12h12 12 12 21621 15347 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_7 : entry true policyS690k12h12 12 12 15347 6785 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k12h12_8 : entry true policyS690k12h12 12 12 6785 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverS690k12h12 : Covers true policyS690k12h12 12 12 :=
  ChainAt.cons partS690k12h12_0 (ChainAt.cons partS690k12h12_1 (ChainAt.cons partS690k12h12_2 (ChainAt.cons partS690k12h12_3 (ChainAt.cons partS690k12h12_4 (ChainAt.cons partS690k12h12_5 (ChainAt.cons partS690k12h12_6 (ChainAt.cons partS690k12h12_7 (ChainAt.endAt partS690k12h12_8))))))))

theorem rangeS690k12h12 : Section true 690 739 12 12 :=
  section_of (p:=7736) (u:=94003) (P:=28859) coverS690k12h12 tollS690k12h12 gainS690k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
