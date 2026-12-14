module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k13h13 : Mid.Policy := ⟨690, 739, 8, 5, 7991, 94995, false⟩

private theorem gainS690k13h13 : WorstPoint.Gram.checkGain true 13 31790 690 50 = true := by
  decide +kernel

private theorem tollS690k13h13 : WorstPoint.hitToll policyS690k13h13 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k13h13_0 : entry true policyS690k13h13 13 13 254000 116999 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_1 : entry true policyS690k13h13 13 13 116999 85522 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_2 : entry true policyS690k13h13 13 13 85522 64848 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_3 : entry true policyS690k13h13 13 13 64848 51748 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_4 : entry true policyS690k13h13 13 13 51748 43572 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_5 : entry true policyS690k13h13 13 13 43572 38253 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_6 : entry true policyS690k13h13 13 13 38253 34720 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_7 : entry true policyS690k13h13 13 13 34720 32276 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_8 : entry true policyS690k13h13 13 13 32276 30724 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_9 : entry true policyS690k13h13 13 13 30724 29540 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_10 : entry true policyS690k13h13 13 13 29540 28469 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_11 : entry true policyS690k13h13 13 13 28469 27312 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_12 : entry true policyS690k13h13 13 13 27312 26155 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_13 : entry true policyS690k13h13 13 13 26155 24849 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_14 : entry true policyS690k13h13 13 13 24849 23646 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_15 : entry true policyS690k13h13 13 13 23646 21944 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_16 : entry true policyS690k13h13 13 13 21944 19146 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_17 : entry true policyS690k13h13 13 13 19146 15901 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_18 : entry true policyS690k13h13 13 13 15901 10479 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_19 : entry true policyS690k13h13 13 13 10479 2150 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k13h13_20 : entry true policyS690k13h13 13 13 2150 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem chainS690k13h13_13 : ChainAt true policyS690k13h13 13 13 26155 0 1000000 :=
  ChainAt.cons partS690k13h13_13 (ChainAt.cons partS690k13h13_14 (ChainAt.cons partS690k13h13_15 (ChainAt.cons partS690k13h13_16 (ChainAt.cons partS690k13h13_17 (ChainAt.cons partS690k13h13_18 (ChainAt.cons partS690k13h13_19 (ChainAt.endAt partS690k13h13_20)))))))

private theorem coverS690k13h13 : Covers true policyS690k13h13 13 13 :=
  ChainAt.cons partS690k13h13_0 (ChainAt.cons partS690k13h13_1 (ChainAt.cons partS690k13h13_2 (ChainAt.cons partS690k13h13_3 (ChainAt.cons partS690k13h13_4 (ChainAt.cons partS690k13h13_5 (ChainAt.cons partS690k13h13_6 (ChainAt.cons partS690k13h13_7 (ChainAt.cons partS690k13h13_8 (ChainAt.cons partS690k13h13_9 (ChainAt.cons partS690k13h13_10 (ChainAt.cons partS690k13h13_11 (ChainAt.cons partS690k13h13_12 (chainS690k13h13_13)))))))))))))

theorem rangeS690k13h13 : Section true 690 739 13 13 :=
  section_of (p:=7991) (u:=94995) (P:=31790) coverS690k13h13 tollS690k13h13 gainS690k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
