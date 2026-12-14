module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k12h12 : Mid.Policy := ⟨740, 799, 8, 5, 6666, 92215, false⟩

private theorem gainW740k12h12 : WorstPoint.Gram.checkGain false 12 25066 740 60 = true := by
  decide +kernel

private theorem tollW740k12h12 : WorstPoint.hitToll policyW740k12h12 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k12h12_0 : entry false policyW740k12h12 12 12 254000 96975 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW740k12h12_1 : entry false policyW740k12h12 12 12 96975 60332 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k12h12_2 : entry false policyW740k12h12 12 12 60332 41693 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k12h12_3 : entry false policyW740k12h12 12 12 41693 29911 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k12h12_4 : entry false policyW740k12h12 12 12 29911 20436 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k12h12_5 : entry false policyW740k12h12 12 12 20436 10786 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k12h12_6 : entry false policyW740k12h12 12 12 10786 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverW740k12h12 : Covers false policyW740k12h12 12 12 :=
  ChainAt.cons partW740k12h12_0 (ChainAt.cons partW740k12h12_1 (ChainAt.cons partW740k12h12_2 (ChainAt.cons partW740k12h12_3 (ChainAt.cons partW740k12h12_4 (ChainAt.cons partW740k12h12_5 (ChainAt.endAt partW740k12h12_6))))))

theorem rangeW740k12h12 : Section false 740 799 12 12 :=
  section_of (p:=6666) (u:=92215) (P:=25066) coverW740k12h12 tollW740k12h12 gainW740k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
