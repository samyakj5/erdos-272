module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k14h14 : Mid.Policy := ⟨740, 799, 8, 5, 7988, 95330, false⟩

private theorem gainS740k14h14 : WorstPoint.Gram.checkGain true 14 35021 740 60 = true := by
  decide +kernel

private theorem tollS740k14h14 : WorstPoint.hitToll policyS740k14h14 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k14h14_0 : entry true policyS740k14h14 14 14 254000 119677 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k14h14_1 : entry true policyS740k14h14 14 14 119677 83740 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k14h14_2 : entry true policyS740k14h14 14 14 83740 61913 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k14h14_3 : entry true policyS740k14h14 14 14 61913 42308 3 998095 0 1000000 = true := by
  decide +kernel

private theorem partS740k14h14_4 : entry true policyS740k14h14 14 14 42308 26485 4 825559 0 1000000 = true := by
  decide +kernel

private theorem partS740k14h14_5 : entry true policyS740k14h14 14 14 26485 11331 4 653771 0 1000000 = true := by
  decide +kernel

private theorem partS740k14h14_6 : entry true policyS740k14h14 14 14 11331 0 4 428591 0 1000000 = true := by
  decide +kernel

private theorem coverS740k14h14 : Covers true policyS740k14h14 14 14 :=
  ChainAt.cons partS740k14h14_0 (ChainAt.cons partS740k14h14_1 (ChainAt.cons partS740k14h14_2 (ChainAt.cons partS740k14h14_3 (ChainAt.cons partS740k14h14_4 (ChainAt.cons partS740k14h14_5 (ChainAt.endAt partS740k14h14_6))))))

theorem rangeS740k14h14 : Section true 740 799 14 14 :=
  section_of (p:=7988) (u:=95330) (P:=35021) coverS740k14h14 tollS740k14h14 gainS740k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
