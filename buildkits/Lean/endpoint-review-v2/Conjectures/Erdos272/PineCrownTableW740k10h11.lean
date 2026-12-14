module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k10h11 : Mid.Policy := ⟨740, 799, 8, 5, 6384, 90493, false⟩

private theorem gainW740k10h11 : WorstPoint.Gram.checkGain false 10 19560 740 60 = true := by
  decide +kernel

private theorem tollW740k10h11 : WorstPoint.hitToll policyW740k10h11 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k10h11_0 : entry false policyW740k10h11 10 11 254000 67616 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_1 : entry false policyW740k10h11 10 11 67616 46497 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_2 : entry false policyW740k10h11 10 11 46497 33249 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_3 : entry false policyW740k10h11 10 11 33249 25422 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_4 : entry false policyW740k10h11 10 11 25422 20627 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_5 : entry false policyW740k10h11 10 11 20627 16369 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_6 : entry false policyW740k10h11 10 11 16369 12213 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_7 : entry false policyW740k10h11 10 11 12213 3932 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k10h11_8 : entry false policyW740k10h11 10 11 3932 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW740k10h11 : Covers false policyW740k10h11 10 11 :=
  ChainAt.cons partW740k10h11_0 (ChainAt.cons partW740k10h11_1 (ChainAt.cons partW740k10h11_2 (ChainAt.cons partW740k10h11_3 (ChainAt.cons partW740k10h11_4 (ChainAt.cons partW740k10h11_5 (ChainAt.cons partW740k10h11_6 (ChainAt.cons partW740k10h11_7 (ChainAt.endAt partW740k10h11_8))))))))

theorem rangeW740k10h11 : Section false 740 799 10 11 :=
  section_of (p:=6384) (u:=90493) (P:=19560) coverW740k10h11 tollW740k10h11 gainW740k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
