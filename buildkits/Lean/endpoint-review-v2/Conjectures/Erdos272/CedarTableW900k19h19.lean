module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 912, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k19h19 : Mid.Policy := ⟨900, 912, 8, 5, 7397, 96451, false⟩

private theorem gainW900k19h19 : WorstPoint.Gram.checkGain false 19 43327 900 13 = true := by
  decide +kernel

private theorem tollW900k19h19 : WorstPoint.hitToll policyW900k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k19h19_0 : entry false policyW900k19h19 19 19 254000 135807 4 999 = true := by
  decide +kernel

private theorem partW900k19h19_1 : entry false policyW900k19h19 19 19 135807 113709 4 999 = true := by
  decide +kernel

private theorem partW900k19h19_2 : entry false policyW900k19h19 19 19 113709 95811 4 999 = true := by
  decide +kernel

private theorem partW900k19h19_3 : entry false policyW900k19h19 19 19 95811 71963 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_4 : entry false policyW900k19h19 19 19 71963 57972 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_5 : entry false policyW900k19h19 19 19 57972 49473 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_6 : entry false policyW900k19h19 19 19 49473 44019 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_7 : entry false policyW900k19h19 19 19 44019 40518 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_8 : entry false policyW900k19h19 19 19 40518 38030 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_9 : entry false policyW900k19h19 19 19 38030 36512 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_10 : entry false policyW900k19h19 19 19 36512 35226 5 999 = true := by
  decide +kernel

private theorem partW900k19h19_11 : entry false policyW900k19h19 19 19 35226 34259 5 0 = true := by
  decide +kernel

private theorem partW900k19h19_12 : entry false policyW900k19h19 19 19 34259 32444 5 0 = true := by
  decide +kernel

private theorem partW900k19h19_13 : entry false policyW900k19h19 19 19 32444 28927 5 0 = true := by
  decide +kernel

private theorem partW900k19h19_14 : entry false policyW900k19h19 19 19 28927 21438 4 0 = true := by
  decide +kernel

private theorem partW900k19h19_15 : entry false policyW900k19h19 19 19 21438 3234 4 0 = true := by
  decide +kernel

private theorem partW900k19h19_16 : entry false policyW900k19h19 19 19 3234 0 1 1 = true := by
  decide +kernel

private theorem coverW900k19h19 : Covers false policyW900k19h19 19 19 :=
  ChainAt.cons partW900k19h19_0 (ChainAt.cons partW900k19h19_1 (ChainAt.cons partW900k19h19_2 (ChainAt.cons partW900k19h19_3 (ChainAt.cons partW900k19h19_4 (ChainAt.cons partW900k19h19_5 (ChainAt.cons partW900k19h19_6 (ChainAt.cons partW900k19h19_7 (ChainAt.cons partW900k19h19_8 (ChainAt.cons partW900k19h19_9 (ChainAt.cons partW900k19h19_10 (ChainAt.cons partW900k19h19_11 (ChainAt.cons partW900k19h19_12 (ChainAt.cons partW900k19h19_13 (ChainAt.cons partW900k19h19_14 (ChainAt.cons partW900k19h19_15 (ChainAt.endAt partW900k19h19_16))))))))))))))))

theorem rangeW900k19h19 : Section false 900 912 19 19 :=
  section_of (p:=7397) (u:=96451) (P:=43327) coverW900k19h19 tollW900k19h19 gainW900k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
