module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k22h22 : Mid.Policy := ⟨850, 899, 7, 5, 8879, 100918, false⟩

private theorem gainS850k22h22 : WorstPoint.Gram.checkGain true 22 58848 850 50 = true := by
  decide +kernel

private theorem tollS850k22h22 : WorstPoint.hitToll policyS850k22h22 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k22h22_0 : entry true policyS850k22h22 22 22 254000 132161 6 999 = true := by
  decide +kernel

private theorem partS850k22h22_1 : entry true policyS850k22h22 22 22 132161 112386 6 999 = true := by
  decide +kernel

private theorem partS850k22h22_2 : entry true policyS850k22h22 22 22 112386 95554 6 999 = true := by
  decide +kernel

private theorem partS850k22h22_3 : entry true policyS850k22h22 22 22 95554 85532 5 0 = true := by
  decide +kernel

private theorem partS850k22h22_4 : entry true policyS850k22h22 22 22 85532 72584 5 0 = true := by
  decide +kernel

private theorem partS850k22h22_5 : entry true policyS850k22h22 22 22 72584 55608 5 0 = true := by
  decide +kernel

private theorem partS850k22h22_6 : entry true policyS850k22h22 22 22 55608 32686 5 0 = true := by
  decide +kernel

private theorem partS850k22h22_7 : entry true policyS850k22h22 22 22 32686 0 4 0 = true := by
  decide +kernel

private theorem coverS850k22h22 : Covers true policyS850k22h22 22 22 :=
  ChainAt.cons partS850k22h22_0 (ChainAt.cons partS850k22h22_1 (ChainAt.cons partS850k22h22_2 (ChainAt.cons partS850k22h22_3 (ChainAt.cons partS850k22h22_4 (ChainAt.cons partS850k22h22_5 (ChainAt.cons partS850k22h22_6 (ChainAt.endAt partS850k22h22_7)))))))

theorem rangeS850k22h22 : Section true 850 899 22 22 :=
  section_of (p:=8879) (u:=100918) (P:=58848) coverS850k22h22 tollS850k22h22 gainS850k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
