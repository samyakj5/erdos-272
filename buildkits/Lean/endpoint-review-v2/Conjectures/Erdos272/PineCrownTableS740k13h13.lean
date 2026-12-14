module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k13h13 : Mid.Policy := ⟨740, 799, 8, 5, 7484, 94422, false⟩

private theorem gainS740k13h13 : WorstPoint.Gram.checkGain true 13 32119 740 60 = true := by
  decide +kernel

private theorem tollS740k13h13 : WorstPoint.hitToll policyS740k13h13 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k13h13_0 : entry true policyS740k13h13 13 13 254000 108741 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_1 : entry true policyS740k13h13 13 13 108741 73840 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_2 : entry true policyS740k13h13 13 13 73840 51535 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_3 : entry true policyS740k13h13 13 13 51535 37272 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_4 : entry true policyS740k13h13 13 13 37272 27907 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_5 : entry true policyS740k13h13 13 13 27907 21535 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_6 : entry true policyS740k13h13 13 13 21535 14610 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_7 : entry true policyS740k13h13 13 13 14610 3838 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k13h13_8 : entry true policyS740k13h13 13 13 3838 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverS740k13h13 : Covers true policyS740k13h13 13 13 :=
  ChainAt.cons partS740k13h13_0 (ChainAt.cons partS740k13h13_1 (ChainAt.cons partS740k13h13_2 (ChainAt.cons partS740k13h13_3 (ChainAt.cons partS740k13h13_4 (ChainAt.cons partS740k13h13_5 (ChainAt.cons partS740k13h13_6 (ChainAt.cons partS740k13h13_7 (ChainAt.endAt partS740k13h13_8))))))))

theorem rangeS740k13h13 : Section true 740 799 13 13 :=
  section_of (p:=7484) (u:=94422) (P:=32119) coverS740k13h13 tollS740k13h13 gainS740k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
