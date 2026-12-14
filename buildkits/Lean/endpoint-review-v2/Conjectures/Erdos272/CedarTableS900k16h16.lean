module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k16h16 : Mid.Policy := ⟨900, 999, 8, 5, 7135, 95190, false⟩

private theorem gainS900k16h16 : WorstPoint.Gram.checkGain true 16 41927 900 100 = true := by
  decide +kernel

private theorem tollS900k16h16 : WorstPoint.hitToll policyS900k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k16h16_0 : entry true policyS900k16h16 16 16 254000 120200 3 1 = true := by
  decide +kernel

private theorem partS900k16h16_1 : entry true policyS900k16h16 16 16 120200 96974 3 1 = true := by
  decide +kernel

private theorem partS900k16h16_2 : entry true policyS900k16h16 16 16 96974 65064 4 999 = true := by
  decide +kernel

private theorem partS900k16h16_3 : entry true policyS900k16h16 16 16 65064 45311 4 999 = true := by
  decide +kernel

private theorem partS900k16h16_4 : entry true policyS900k16h16 16 16 45311 32597 4 999 = true := by
  decide +kernel

private theorem partS900k16h16_5 : entry true policyS900k16h16 16 16 32597 23842 4 999 = true := by
  decide +kernel

private theorem partS900k16h16_6 : entry true policyS900k16h16 16 16 23842 17113 4 999 = true := by
  decide +kernel

private theorem partS900k16h16_7 : entry true policyS900k16h16 16 16 17113 9679 4 999 = true := by
  decide +kernel

private theorem partS900k16h16_8 : entry true policyS900k16h16 16 16 9679 0 3 0 = true := by
  decide +kernel

private theorem coverS900k16h16 : Covers true policyS900k16h16 16 16 :=
  ChainAt.cons partS900k16h16_0 (ChainAt.cons partS900k16h16_1 (ChainAt.cons partS900k16h16_2 (ChainAt.cons partS900k16h16_3 (ChainAt.cons partS900k16h16_4 (ChainAt.cons partS900k16h16_5 (ChainAt.cons partS900k16h16_6 (ChainAt.cons partS900k16h16_7 (ChainAt.endAt partS900k16h16_8))))))))

theorem rangeS900k16h16 : Section true 900 999 16 16 :=
  section_of (p:=7135) (u:=95190) (P:=41927) coverS900k16h16 tollS900k16h16 gainS900k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
