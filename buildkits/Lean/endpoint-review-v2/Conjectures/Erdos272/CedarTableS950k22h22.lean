module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS950k22h22 : Mid.Policy := ⟨950, 999, 8, 5, 7948, 99561, false⟩

private theorem gainS950k22h22 : WorstPoint.Gram.checkGain true 22 59393 950 50 = true := by
  decide +kernel

private theorem tollS950k22h22 : WorstPoint.hitToll policyS950k22h22 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS950k22h22_0 : entry true policyS950k22h22 22 22 254000 134105 5 1 = true := by
  decide +kernel

private theorem partS950k22h22_1 : entry true policyS950k22h22 22 22 134105 115871 5 1 = true := by
  decide +kernel

private theorem partS950k22h22_2 : entry true policyS950k22h22 22 22 115871 99664 5 1 = true := by
  decide +kernel

private theorem partS950k22h22_3 : entry true policyS950k22h22 22 22 99664 77879 6 999 = true := by
  decide +kernel

private theorem partS950k22h22_4 : entry true policyS950k22h22 22 22 77879 66375 6 999 = true := by
  decide +kernel

private theorem partS950k22h22_5 : entry true policyS950k22h22 22 22 66375 51226 5 0 = true := by
  decide +kernel

private theorem partS950k22h22_6 : entry true policyS950k22h22 22 22 51226 29815 5 0 = true := by
  decide +kernel

private theorem partS950k22h22_7 : entry true policyS950k22h22 22 22 29815 0 4 0 = true := by
  decide +kernel

private theorem coverS950k22h22 : Covers true policyS950k22h22 22 22 :=
  ChainAt.cons partS950k22h22_0 (ChainAt.cons partS950k22h22_1 (ChainAt.cons partS950k22h22_2 (ChainAt.cons partS950k22h22_3 (ChainAt.cons partS950k22h22_4 (ChainAt.cons partS950k22h22_5 (ChainAt.cons partS950k22h22_6 (ChainAt.endAt partS950k22h22_7)))))))

theorem rangeS950k22h22 : Section true 950 999 22 22 :=
  section_of (p:=7948) (u:=99561) (P:=59393) coverS950k22h22 tollS950k22h22 gainS950k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
