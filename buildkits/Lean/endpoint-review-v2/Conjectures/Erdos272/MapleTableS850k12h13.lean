module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k12h13 : Mid.Policy := ⟨850, 899, 7, 5, 6461, 93001, false⟩

private theorem gainS850k12h13 : WorstPoint.Gram.checkGain true 12 30379 850 50 = true := by
  decide +kernel

private theorem tollS850k12h13 : WorstPoint.hitToll policyS850k12h13 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k12h13_0 : entry true policyS850k12h13 12 13 254000 97588 1 1 = true := by
  decide +kernel

private theorem partS850k12h13_1 : entry true policyS850k12h13 12 13 97588 58247 2 999 = true := by
  decide +kernel

private theorem partS850k12h13_2 : entry true policyS850k12h13 12 13 58247 35339 3 999 = true := by
  decide +kernel

private theorem partS850k12h13_3 : entry true policyS850k12h13 12 13 35339 19766 3 999 = true := by
  decide +kernel

private theorem partS850k12h13_4 : entry true policyS850k12h13 12 13 19766 7406 3 999 = true := by
  decide +kernel

private theorem partS850k12h13_5 : entry true policyS850k12h13 12 13 7406 0 3 999 = true := by
  decide +kernel

private theorem coverS850k12h13 : Covers true policyS850k12h13 12 13 :=
  ChainAt.cons partS850k12h13_0 (ChainAt.cons partS850k12h13_1 (ChainAt.cons partS850k12h13_2 (ChainAt.cons partS850k12h13_3 (ChainAt.cons partS850k12h13_4 (ChainAt.endAt partS850k12h13_5)))))

theorem rangeS850k12h13 : Section true 850 899 12 13 :=
  section_of (p:=6461) (u:=93001) (P:=30379) coverS850k12h13 tollS850k12h13 gainS850k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
