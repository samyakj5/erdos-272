module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k16h16 : Mid.Policy := ⟨850, 899, 7, 5, 7405, 96232, false⟩

private theorem gainS850k16h16 : WorstPoint.Gram.checkGain true 16 41997 850 50 = true := by
  decide +kernel

private theorem tollS850k16h16 : WorstPoint.hitToll policyS850k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k16h16_0 : entry true policyS850k16h16 16 16 254000 111373 3 999 = true := by
  decide +kernel

private theorem partS850k16h16_1 : entry true policyS850k16h16 16 16 111373 73121 4 999 = true := by
  decide +kernel

private theorem partS850k16h16_2 : entry true policyS850k16h16 16 16 73121 49821 4 999 = true := by
  decide +kernel

private theorem partS850k16h16_3 : entry true policyS850k16h16 16 16 49821 35559 4 999 = true := by
  decide +kernel

private theorem partS850k16h16_4 : entry true policyS850k16h16 16 16 35559 26313 4 999 = true := by
  decide +kernel

private theorem partS850k16h16_5 : entry true policyS850k16h16 16 16 26313 19809 4 999 = true := by
  decide +kernel

private theorem partS850k16h16_6 : entry true policyS850k16h16 16 16 19809 13506 4 999 = true := by
  decide +kernel

private theorem partS850k16h16_7 : entry true policyS850k16h16 16 16 13506 0 4 0 = true := by
  decide +kernel

private theorem coverS850k16h16 : Covers true policyS850k16h16 16 16 :=
  ChainAt.cons partS850k16h16_0 (ChainAt.cons partS850k16h16_1 (ChainAt.cons partS850k16h16_2 (ChainAt.cons partS850k16h16_3 (ChainAt.cons partS850k16h16_4 (ChainAt.cons partS850k16h16_5 (ChainAt.cons partS850k16h16_6 (ChainAt.endAt partS850k16h16_7)))))))

theorem rangeS850k16h16 : Section true 850 899 16 16 :=
  section_of (p:=7405) (u:=96232) (P:=41997) coverS850k16h16 tollS850k16h16 gainS850k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
