module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 924, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k23h23 : Mid.Policy := ⟨900, 924, 8, 5, 8430, 101262, false⟩

private theorem gainS900k23h23 : WorstPoint.Gram.checkGain true 23 61612 900 25 = true := by
  decide +kernel

private theorem tollS900k23h23 : WorstPoint.hitToll policyS900k23h23 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k23h23_0 : entry true policyS900k23h23 23 23 254000 142559 5 1 = true := by
  decide +kernel

private theorem partS900k23h23_1 : entry true policyS900k23h23 23 23 142559 125028 5 1 = true := by
  decide +kernel

private theorem partS900k23h23_2 : entry true policyS900k23h23 23 23 125028 122284 6 1 = true := by
  decide +kernel

private theorem partS900k23h23_3 : entry true policyS900k23h23 23 23 122284 112713 6 1 = true := by
  decide +kernel

private theorem partS900k23h23_4 : entry true policyS900k23h23 23 23 112713 102615 6 0 = true := by
  decide +kernel

private theorem partS900k23h23_5 : entry true policyS900k23h23 23 23 102615 81377 6 0 = true := by
  decide +kernel

private theorem partS900k23h23_6 : entry true policyS900k23h23 23 23 81377 56624 6 0 = true := by
  decide +kernel

private theorem partS900k23h23_7 : entry true policyS900k23h23 23 23 56624 25583 5 0 = true := by
  decide +kernel

private theorem partS900k23h23_8 : entry true policyS900k23h23 23 23 25583 0 3 0 = true := by
  decide +kernel

private theorem coverS900k23h23 : Covers true policyS900k23h23 23 23 :=
  ChainAt.cons partS900k23h23_0 (ChainAt.cons partS900k23h23_1 (ChainAt.cons partS900k23h23_2 (ChainAt.cons partS900k23h23_3 (ChainAt.cons partS900k23h23_4 (ChainAt.cons partS900k23h23_5 (ChainAt.cons partS900k23h23_6 (ChainAt.cons partS900k23h23_7 (ChainAt.endAt partS900k23h23_8))))))))

theorem rangeS900k23h23 : Section true 900 924 23 23 :=
  section_of (p:=8430) (u:=101262) (P:=61612) coverS900k23h23 tollS900k23h23 gainS900k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
