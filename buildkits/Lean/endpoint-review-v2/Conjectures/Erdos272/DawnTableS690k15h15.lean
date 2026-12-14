module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k15h15 : Mid.Policy := ⟨690, 739, 8, 5, 8744, 96946, false⟩

private theorem gainS690k15h15 : WorstPoint.Gram.checkGain true 15 37557 690 50 = true := by
  decide +kernel

private theorem tollS690k15h15 : WorstPoint.hitToll policyS690k15h15 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k15h15_0 : entry true policyS690k15h15 15 15 254000 133069 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_1 : entry true policyS690k15h15 15 15 133069 105907 3 1462347 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_2 : entry true policyS690k15h15 15 15 105907 84508 3 1304937 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_3 : entry true policyS690k15h15 15 15 84508 71039 4 1166013 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_4 : entry true policyS690k15h15 15 15 71039 60703 4 1069327 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_5 : entry true policyS690k15h15 15 15 60703 52103 4 988721 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_6 : entry true policyS690k15h15 15 15 52103 45247 4 916245 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_7 : entry true policyS690k15h15 15 15 45247 39710 4 854055 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_8 : entry true policyS690k15h15 15 15 39710 34920 4 800297 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_9 : entry true policyS690k15h15 15 15 34920 30772 4 750677 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_10 : entry true policyS690k15h15 15 15 30772 27130 4 704879 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_11 : entry true policyS690k15h15 15 15 27130 23837 4 662049 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_12 : entry true policyS690k15h15 15 15 23837 17148 4 620770 0 1000000 = true := by
  decide +kernel

private theorem partS690k15h15_13 : entry true policyS690k15h15 15 15 17148 0 3 527002 0 1000000 = true := by
  decide +kernel

private theorem coverS690k15h15 : Covers true policyS690k15h15 15 15 :=
  ChainAt.cons partS690k15h15_0 (ChainAt.cons partS690k15h15_1 (ChainAt.cons partS690k15h15_2 (ChainAt.cons partS690k15h15_3 (ChainAt.cons partS690k15h15_4 (ChainAt.cons partS690k15h15_5 (ChainAt.cons partS690k15h15_6 (ChainAt.cons partS690k15h15_7 (ChainAt.cons partS690k15h15_8 (ChainAt.cons partS690k15h15_9 (ChainAt.cons partS690k15h15_10 (ChainAt.cons partS690k15h15_11 (ChainAt.cons partS690k15h15_12 (ChainAt.endAt partS690k15h15_13)))))))))))))

theorem rangeS690k15h15 : Section true 690 739 15 15 :=
  section_of (p:=8744) (u:=96946) (P:=37557) coverS690k15h15 tollS690k15h15 gainS690k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
