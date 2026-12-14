module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 949, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW925k19h19 : Mid.Policy := ⟨925, 949, 8, 5, 7238, 96199, false⟩

private theorem gainW925k19h19 : WorstPoint.Gram.checkGain false 19 43918 925 25 = true := by
  decide +kernel

private theorem tollW925k19h19 : WorstPoint.hitToll policyW925k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW925k19h19_0 : entry false policyW925k19h19 19 19 254000 133249 4 999 = true := by
  decide +kernel

private theorem partW925k19h19_1 : entry false policyW925k19h19 19 19 133249 111774 4 999 = true := by
  decide +kernel

private theorem partW925k19h19_2 : entry false policyW925k19h19 19 19 111774 93087 4 999 = true := by
  decide +kernel

private theorem partW925k19h19_3 : entry false policyW925k19h19 19 19 93087 68280 4 999 = true := by
  decide +kernel

private theorem partW925k19h19_4 : entry false policyW925k19h19 19 19 68280 53658 5 999 = true := by
  decide +kernel

private theorem partW925k19h19_5 : entry false policyW925k19h19 19 19 53658 44638 5 999 = true := by
  decide +kernel

private theorem partW925k19h19_6 : entry false policyW925k19h19 19 19 44638 38853 5 999 = true := by
  decide +kernel

private theorem partW925k19h19_7 : entry false policyW925k19h19 19 19 38853 34800 5 999 = true := by
  decide +kernel

private theorem partW925k19h19_8 : entry false policyW925k19h19 19 19 34800 31935 5 999 = true := by
  decide +kernel

private theorem partW925k19h19_9 : entry false policyW925k19h19 19 19 31935 29591 5 0 = true := by
  decide +kernel

private theorem partW925k19h19_10 : entry false policyW925k19h19 19 19 29591 24740 4 0 = true := by
  decide +kernel

private theorem partW925k19h19_11 : entry false policyW925k19h19 19 19 24740 13726 4 0 = true := by
  decide +kernel

private theorem partW925k19h19_12 : entry false policyW925k19h19 19 19 13726 0 3 0 = true := by
  decide +kernel

private theorem coverW925k19h19 : Covers false policyW925k19h19 19 19 :=
  ChainAt.cons partW925k19h19_0 (ChainAt.cons partW925k19h19_1 (ChainAt.cons partW925k19h19_2 (ChainAt.cons partW925k19h19_3 (ChainAt.cons partW925k19h19_4 (ChainAt.cons partW925k19h19_5 (ChainAt.cons partW925k19h19_6 (ChainAt.cons partW925k19h19_7 (ChainAt.cons partW925k19h19_8 (ChainAt.cons partW925k19h19_9 (ChainAt.cons partW925k19h19_10 (ChainAt.cons partW925k19h19_11 (ChainAt.endAt partW925k19h19_12))))))))))))

theorem rangeW925k19h19 : Section false 925 949 19 19 :=
  section_of (p:=7238) (u:=96199) (P:=43918) coverW925k19h19 tollW925k19h19 gainW925k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
