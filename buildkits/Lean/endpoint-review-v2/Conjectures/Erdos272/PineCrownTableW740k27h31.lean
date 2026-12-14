module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k27h31 : Mid.Policy := ⟨740, 799, 8, 5, 11852, 100934, false⟩

private theorem gainW740k27h31 : WorstPoint.Gram.checkGain false 27 52931 740 60 = true := by
  decide +kernel

private theorem tollW740k27h31 : WorstPoint.hitToll policyW740k27h31 31 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k27h31_0 : entry false policyW740k27h31 27 31 254000 139434 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k27h31_1 : entry false policyW740k27h31 27 31 139434 100919 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k27h31_2 : entry false policyW740k27h31 27 31 100919 57735 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k27h31_3 : entry false policyW740k27h31 27 31 57735 12566 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k27h31_4 : entry false policyW740k27h31 27 31 12566 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW740k27h31 : Covers false policyW740k27h31 27 31 :=
  ChainAt.cons partW740k27h31_0 (ChainAt.cons partW740k27h31_1 (ChainAt.cons partW740k27h31_2 (ChainAt.cons partW740k27h31_3 (ChainAt.endAt partW740k27h31_4))))

theorem rangeW740k27h31 : Section false 740 799 27 31 :=
  section_of (p:=11852) (u:=100934) (P:=52931) coverW740k27h31 tollW740k27h31 gainW740k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
