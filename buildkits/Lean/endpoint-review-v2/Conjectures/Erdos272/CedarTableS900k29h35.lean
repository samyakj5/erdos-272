module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 29 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k29h35 : Mid.Policy := ⟨900, 999, 8, 5, 10483, 104212, false⟩

private theorem gainS900k29h35 : WorstPoint.Gram.checkGain true 29 77978 900 100 = true := by
  decide +kernel

private theorem tollS900k29h35 : WorstPoint.hitToll policyS900k29h35 36 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k29h35_0 : entry true policyS900k29h35 29 35 254000 121912 7 0 = true := by
  decide +kernel

private theorem partS900k29h35_1 : entry true policyS900k29h35 29 35 121912 71161 6 0 = true := by
  decide +kernel

private theorem partS900k29h35_2 : entry true policyS900k29h35 29 35 71161 14072 6 0 = true := by
  decide +kernel

private theorem partS900k29h35_3 : entry true policyS900k29h35 29 35 14072 0 2 0 = true := by
  decide +kernel

private theorem coverS900k29h35 : Covers true policyS900k29h35 29 35 :=
  ChainAt.cons partS900k29h35_0 (ChainAt.cons partS900k29h35_1 (ChainAt.cons partS900k29h35_2 (ChainAt.endAt partS900k29h35_3)))

theorem rangeS900k29h35 : Section true 900 999 29 35 :=
  section_of (p:=10483) (u:=104212) (P:=77978) coverS900k29h35 tollS900k29h35 gainS900k29h35
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
