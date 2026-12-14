module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 913 to 924, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW913k19h19 : Mid.Policy := ⟨913, 924, 8, 5, 7283, 96433, false⟩

private theorem gainW913k19h19 : WorstPoint.Gram.checkGain false 19 43763 913 12 = true := by
  decide +kernel

private theorem tollW913k19h19 : WorstPoint.hitToll policyW913k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW913k19h19_0 : entry false policyW913k19h19 19 19 254000 134344 4 999 = true := by
  decide +kernel

private theorem partW913k19h19_1 : entry false policyW913k19h19 19 19 134344 111676 4 999 = true := by
  decide +kernel

private theorem partW913k19h19_2 : entry false policyW913k19h19 19 19 111676 92942 4 999 = true := by
  decide +kernel

private theorem partW913k19h19_3 : entry false policyW913k19h19 19 19 92942 68649 5 999 = true := by
  decide +kernel

private theorem partW913k19h19_4 : entry false policyW913k19h19 19 19 68649 54417 5 999 = true := by
  decide +kernel

private theorem partW913k19h19_5 : entry false policyW913k19h19 19 19 54417 45594 5 999 = true := by
  decide +kernel

private theorem partW913k19h19_6 : entry false policyW913k19h19 19 19 45594 40013 5 999 = true := by
  decide +kernel

private theorem partW913k19h19_7 : entry false policyW913k19h19 19 19 40013 36134 5 999 = true := by
  decide +kernel

private theorem partW913k19h19_8 : entry false policyW913k19h19 19 19 36134 33428 5 999 = true := by
  decide +kernel

private theorem partW913k19h19_9 : entry false policyW913k19h19 19 19 33428 30914 5 0 = true := by
  decide +kernel

private theorem partW913k19h19_10 : entry false policyW913k19h19 19 19 30914 25844 5 0 = true := by
  decide +kernel

private theorem partW913k19h19_11 : entry false policyW913k19h19 19 19 25844 14684 4 0 = true := by
  decide +kernel

private theorem partW913k19h19_12 : entry false policyW913k19h19 19 19 14684 0 3 0 = true := by
  decide +kernel

private theorem coverW913k19h19 : Covers false policyW913k19h19 19 19 :=
  ChainAt.cons partW913k19h19_0 (ChainAt.cons partW913k19h19_1 (ChainAt.cons partW913k19h19_2 (ChainAt.cons partW913k19h19_3 (ChainAt.cons partW913k19h19_4 (ChainAt.cons partW913k19h19_5 (ChainAt.cons partW913k19h19_6 (ChainAt.cons partW913k19h19_7 (ChainAt.cons partW913k19h19_8 (ChainAt.cons partW913k19h19_9 (ChainAt.cons partW913k19h19_10 (ChainAt.cons partW913k19h19_11 (ChainAt.endAt partW913k19h19_12))))))))))))

theorem rangeW913k19h19 : Section false 913 924 19 19 :=
  section_of (p:=7283) (u:=96433) (P:=43763) coverW913k19h19 tollW913k19h19 gainW913k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
