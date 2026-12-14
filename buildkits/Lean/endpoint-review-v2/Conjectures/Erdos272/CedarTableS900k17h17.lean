module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k17h17 : Mid.Policy := ⟨900, 999, 8, 5, 7303, 95906, false⟩

private theorem gainS900k17h17 : WorstPoint.Gram.checkGain true 17 44787 900 100 = true := by
  decide +kernel

private theorem tollS900k17h17 : WorstPoint.hitToll policyS900k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k17h17_0 : entry true policyS900k17h17 17 17 254000 123906 3 1 = true := by
  decide +kernel

private theorem partS900k17h17_1 : entry true policyS900k17h17 17 17 123906 103559 3 1 = true := by
  decide +kernel

private theorem partS900k17h17_2 : entry true policyS900k17h17 17 17 103559 71476 4 999 = true := by
  decide +kernel

private theorem partS900k17h17_3 : entry true policyS900k17h17 17 17 71476 53181 4 999 = true := by
  decide +kernel

private theorem partS900k17h17_4 : entry true policyS900k17h17 17 17 53181 42626 4 999 = true := by
  decide +kernel

private theorem partS900k17h17_5 : entry true policyS900k17h17 17 17 42626 35926 5 999 = true := by
  decide +kernel

private theorem partS900k17h17_6 : entry true policyS900k17h17 17 17 35926 30676 5 999 = true := by
  decide +kernel

private theorem partS900k17h17_7 : entry true policyS900k17h17 17 17 30676 26526 5 999 = true := by
  decide +kernel

private theorem partS900k17h17_8 : entry true policyS900k17h17 17 17 26526 22216 5 999 = true := by
  decide +kernel

private theorem partS900k17h17_9 : entry true policyS900k17h17 17 17 22216 17766 5 999 = true := by
  decide +kernel

private theorem partS900k17h17_10 : entry true policyS900k17h17 17 17 17766 8193 4 0 = true := by
  decide +kernel

private theorem partS900k17h17_11 : entry true policyS900k17h17 17 17 8193 0 2 0 = true := by
  decide +kernel

private theorem coverS900k17h17 : Covers true policyS900k17h17 17 17 :=
  ChainAt.cons partS900k17h17_0 (ChainAt.cons partS900k17h17_1 (ChainAt.cons partS900k17h17_2 (ChainAt.cons partS900k17h17_3 (ChainAt.cons partS900k17h17_4 (ChainAt.cons partS900k17h17_5 (ChainAt.cons partS900k17h17_6 (ChainAt.cons partS900k17h17_7 (ChainAt.cons partS900k17h17_8 (ChainAt.cons partS900k17h17_9 (ChainAt.cons partS900k17h17_10 (ChainAt.endAt partS900k17h17_11)))))))))))

theorem rangeS900k17h17 : Section true 900 999 17 17 :=
  section_of (p:=7303) (u:=95906) (P:=44787) coverS900k17h17 tollS900k17h17 gainS900k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
