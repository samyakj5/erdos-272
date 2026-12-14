module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 14 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k14h15 : Mid.Policy := ⟨850, 899, 7, 5, 7075, 94630, false⟩

private theorem gainS850k14h15 : WorstPoint.Gram.checkGain true 14 36236 850 50 = true := by
  decide +kernel

private theorem tollS850k14h15 : WorstPoint.hitToll policyS850k14h15 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k14h15_0 : entry true policyS850k14h15 14 15 254000 116128 2 999 = true := by
  decide +kernel

private theorem partS850k14h15_1 : entry true policyS850k14h15 14 15 116128 78244 3 999 = true := by
  decide +kernel

private theorem partS850k14h15_2 : entry true policyS850k14h15 14 15 78244 56426 3 999 = true := by
  decide +kernel

private theorem partS850k14h15_3 : entry true policyS850k14h15 14 15 56426 43535 4 999 = true := by
  decide +kernel

private theorem partS850k14h15_4 : entry true policyS850k14h15 14 15 43535 33698 4 999 = true := by
  decide +kernel

private theorem partS850k14h15_5 : entry true policyS850k14h15 14 15 33698 25789 4 999 = true := by
  decide +kernel

private theorem partS850k14h15_6 : entry true policyS850k14h15 14 15 25789 19061 4 999 = true := by
  decide +kernel

private theorem partS850k14h15_7 : entry true policyS850k14h15 14 15 19061 11618 4 999 = true := by
  decide +kernel

private theorem partS850k14h15_8 : entry true policyS850k14h15 14 15 11618 1984 4 999 = true := by
  decide +kernel

private theorem partS850k14h15_9 : entry true policyS850k14h15 14 15 1984 0 1 1 = true := by
  decide +kernel

private theorem coverS850k14h15 : Covers true policyS850k14h15 14 15 :=
  ChainAt.cons partS850k14h15_0 (ChainAt.cons partS850k14h15_1 (ChainAt.cons partS850k14h15_2 (ChainAt.cons partS850k14h15_3 (ChainAt.cons partS850k14h15_4 (ChainAt.cons partS850k14h15_5 (ChainAt.cons partS850k14h15_6 (ChainAt.cons partS850k14h15_7 (ChainAt.cons partS850k14h15_8 (ChainAt.endAt partS850k14h15_9)))))))))

theorem rangeS850k14h15 : Section true 850 899 14 15 :=
  section_of (p:=7075) (u:=94630) (P:=36236) coverS850k14h15 tollS850k14h15 gainS850k14h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
