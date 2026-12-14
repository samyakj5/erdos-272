module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k27h31 : Mid.Policy := ⟨740, 799, 8, 5, 11970, 106610, false⟩

private theorem gainS740k27h31 : WorstPoint.Gram.checkGain true 27 71071 740 60 = true := by
  decide +kernel

private theorem tollS740k27h31 : WorstPoint.hitToll policyS740k27h31 32 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k27h31_0 : entry true policyS740k27h31 27 31 254000 123631 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS740k27h31_1 : entry true policyS740k27h31 27 31 123631 68543 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS740k27h31_2 : entry true policyS740k27h31 27 31 68543 13524 5 0 0 1000000 = true := by
  decide +kernel

private theorem partS740k27h31_3 : entry true policyS740k27h31 27 31 13524 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS740k27h31 : Covers true policyS740k27h31 27 31 :=
  ChainAt.cons partS740k27h31_0 (ChainAt.cons partS740k27h31_1 (ChainAt.cons partS740k27h31_2 (ChainAt.endAt partS740k27h31_3)))

theorem rangeS740k27h31 : Section true 740 799 27 31 :=
  section_of (p:=11970) (u:=106610) (P:=71071) coverS740k27h31 tollS740k27h31 gainS740k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
