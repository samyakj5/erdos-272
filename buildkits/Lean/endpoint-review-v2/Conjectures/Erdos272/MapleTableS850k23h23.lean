module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k23h23 : Mid.Policy := ⟨850, 899, 7, 5, 9015, 101685, false⟩

private theorem gainS850k23h23 : WorstPoint.Gram.checkGain true 23 61605 850 50 = true := by
  decide +kernel

private theorem tollS850k23h23 : WorstPoint.hitToll policyS850k23h23 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k23h23_0 : entry true policyS850k23h23 23 23 254000 135361 6 999 = true := by
  decide +kernel

private theorem partS850k23h23_1 : entry true policyS850k23h23 23 23 135361 117114 6 999 = true := by
  decide +kernel

private theorem partS850k23h23_2 : entry true policyS850k23h23 23 23 117114 100523 6 0 = true := by
  decide +kernel

private theorem partS850k23h23_3 : entry true policyS850k23h23 23 23 100523 80655 6 0 = true := by
  decide +kernel

private theorem partS850k23h23_4 : entry true policyS850k23h23 23 23 80655 56822 5 0 = true := by
  decide +kernel

private theorem partS850k23h23_5 : entry true policyS850k23h23 23 23 56822 26848 5 0 = true := by
  decide +kernel

private theorem partS850k23h23_6 : entry true policyS850k23h23 23 23 26848 0 3 0 = true := by
  decide +kernel

private theorem coverS850k23h23 : Covers true policyS850k23h23 23 23 :=
  ChainAt.cons partS850k23h23_0 (ChainAt.cons partS850k23h23_1 (ChainAt.cons partS850k23h23_2 (ChainAt.cons partS850k23h23_3 (ChainAt.cons partS850k23h23_4 (ChainAt.cons partS850k23h23_5 (ChainAt.endAt partS850k23h23_6))))))

theorem rangeS850k23h23 : Section true 850 899 23 23 :=
  section_of (p:=9015) (u:=101685) (P:=61605) coverS850k23h23 tollS850k23h23 gainS850k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
