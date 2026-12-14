module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k22h22 : Mid.Policy := ⟨900, 949, 8, 5, 8391, 100132, false⟩

private theorem gainS900k22h22 : WorstPoint.Gram.checkGain true 22 58846 900 50 = true := by
  decide +kernel

private theorem tollS900k22h22 : WorstPoint.hitToll policyS900k22h22 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k22h22_0 : entry true policyS900k22h22 22 22 254000 139944 5 1 = true := by
  decide +kernel

private theorem partS900k22h22_1 : entry true policyS900k22h22 22 22 139944 123478 5 1 = true := by
  decide +kernel

private theorem partS900k22h22_2 : entry true policyS900k22h22 22 22 123478 112238 5 1 = true := by
  decide +kernel

private theorem partS900k22h22_3 : entry true policyS900k22h22 22 22 112238 104289 5 1 = true := by
  decide +kernel

private theorem partS900k22h22_4 : entry true policyS900k22h22 22 22 104289 86910 6 999 = true := by
  decide +kernel

private theorem partS900k22h22_5 : entry true policyS900k22h22 22 22 86910 76907 5 0 = true := by
  decide +kernel

private theorem partS900k22h22_6 : entry true policyS900k22h22 22 22 76907 63761 5 0 = true := by
  decide +kernel

private theorem partS900k22h22_7 : entry true policyS900k22h22 22 22 63761 46078 5 0 = true := by
  decide +kernel

private theorem partS900k22h22_8 : entry true policyS900k22h22 22 22 46078 21196 5 0 = true := by
  decide +kernel

private theorem partS900k22h22_9 : entry true policyS900k22h22 22 22 21196 0 3 0 = true := by
  decide +kernel

private theorem coverS900k22h22 : Covers true policyS900k22h22 22 22 :=
  ChainAt.cons partS900k22h22_0 (ChainAt.cons partS900k22h22_1 (ChainAt.cons partS900k22h22_2 (ChainAt.cons partS900k22h22_3 (ChainAt.cons partS900k22h22_4 (ChainAt.cons partS900k22h22_5 (ChainAt.cons partS900k22h22_6 (ChainAt.cons partS900k22h22_7 (ChainAt.cons partS900k22h22_8 (ChainAt.endAt partS900k22h22_9)))))))))

theorem rangeS900k22h22 : Section true 900 949 22 22 :=
  section_of (p:=8391) (u:=100132) (P:=58846) coverS900k22h22 tollS900k22h22 gainS900k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
