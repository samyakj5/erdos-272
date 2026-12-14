module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k15h15 : Mid.Policy := ⟨800, 849, 3, 2, 7528, 95709, false⟩

private theorem gainS800k15h15 : WorstPoint.Gram.checkGain true 15 38172 800 50 = true := by
  decide +kernel

private theorem tollS800k15h15 : WorstPoint.hitToll policyS800k15h15 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k15h15_0 : entry true policyS800k15h15 15 15 254000 114691 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_1 : entry true policyS800k15h15 15 15 114691 75506 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_2 : entry true policyS800k15h15 15 15 75506 53772 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_3 : entry true policyS800k15h15 15 15 53772 38814 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_4 : entry true policyS800k15h15 15 15 38814 28469 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_5 : entry true policyS800k15h15 15 15 28469 21290 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_6 : entry true policyS800k15h15 15 15 21290 14320 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_7 : entry true policyS800k15h15 15 15 14320 5517 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k15h15_8 : entry true policyS800k15h15 15 15 5517 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem coverS800k15h15 : Covers true policyS800k15h15 15 15 :=
  ChainAt.cons partS800k15h15_0 (ChainAt.cons partS800k15h15_1 (ChainAt.cons partS800k15h15_2 (ChainAt.cons partS800k15h15_3 (ChainAt.cons partS800k15h15_4 (ChainAt.cons partS800k15h15_5 (ChainAt.cons partS800k15h15_6 (ChainAt.cons partS800k15h15_7 (ChainAt.endAt partS800k15h15_8))))))))

theorem rangeS800k15h15 : Section true 800 849 15 15 :=
  section_of (p:=7528) (u:=95709) (P:=38172) coverS800k15h15 tollS800k15h15 gainS800k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
