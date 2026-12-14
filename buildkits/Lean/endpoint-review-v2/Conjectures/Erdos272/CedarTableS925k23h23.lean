module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 949, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS925k23h23 : Mid.Policy := ⟨925, 949, 8, 5, 8211, 100974, false⟩

private theorem gainS925k23h23 : WorstPoint.Gram.checkGain true 23 62042 925 25 = true := by
  decide +kernel

private theorem tollS925k23h23 : WorstPoint.hitToll policyS925k23h23 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS925k23h23_0 : entry true policyS925k23h23 23 23 254000 139258 5 1 = true := by
  decide +kernel

private theorem partS925k23h23_1 : entry true policyS925k23h23 23 23 139258 120817 5 1 = true := by
  decide +kernel

private theorem partS925k23h23_2 : entry true policyS925k23h23 23 23 120817 108381 6 1 = true := by
  decide +kernel

private theorem partS925k23h23_3 : entry true policyS925k23h23 23 23 108381 86715 6 999 = true := by
  decide +kernel

private theorem partS925k23h23_4 : entry true policyS925k23h23 23 23 86715 63568 6 0 = true := by
  decide +kernel

private theorem partS925k23h23_5 : entry true policyS925k23h23 23 23 63568 35272 5 0 = true := by
  decide +kernel

private theorem partS925k23h23_6 : entry true policyS925k23h23 23 23 35272 0 4 0 = true := by
  decide +kernel

private theorem coverS925k23h23 : Covers true policyS925k23h23 23 23 :=
  ChainAt.cons partS925k23h23_0 (ChainAt.cons partS925k23h23_1 (ChainAt.cons partS925k23h23_2 (ChainAt.cons partS925k23h23_3 (ChainAt.cons partS925k23h23_4 (ChainAt.cons partS925k23h23_5 (ChainAt.endAt partS925k23h23_6))))))

theorem rangeS925k23h23 : Section true 925 949 23 23 :=
  section_of (p:=8211) (u:=100974) (P:=62042) coverS925k23h23 tollS925k23h23 gainS925k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
