module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 875 to 899, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW875k19h19 : Mid.Policy := ⟨875, 899, 7, 5, 7643, 96637, false⟩

private theorem gainW875k19h19 : WorstPoint.Gram.checkGain false 19 43452 875 25 = true := by
  decide +kernel

private theorem tollW875k19h19 : WorstPoint.hitToll policyW875k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW875k19h19_0 : entry false policyW875k19h19 19 19 254000 119116 4 999 = true := by
  decide +kernel

private theorem partW875k19h19_1 : entry false policyW875k19h19 19 19 119116 86621 4 999 = true := by
  decide +kernel

private theorem partW875k19h19_2 : entry false policyW875k19h19 19 19 86621 68026 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_3 : entry false policyW875k19h19 19 19 68026 56778 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_4 : entry false policyW875k19h19 19 19 56778 49707 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_5 : entry false policyW875k19h19 19 19 49707 45136 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_6 : entry false policyW875k19h19 19 19 45136 42181 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_7 : entry false policyW875k19h19 19 19 42181 40062 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_8 : entry false policyW875k19h19 19 19 40062 38741 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_9 : entry false policyW875k19h19 19 19 38741 37911 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_10 : entry false policyW875k19h19 19 19 37911 37219 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_11 : entry false policyW875k19h19 19 19 37219 36638 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_12 : entry false policyW875k19h19 19 19 36638 36307 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_13 : entry false policyW875k19h19 19 19 36307 36120 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_14 : entry false policyW875k19h19 19 19 36120 36020 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_15 : entry false policyW875k19h19 19 19 36020 35899 5 999 = true := by
  decide +kernel

private theorem partW875k19h19_16 : entry false policyW875k19h19 19 19 35899 35813 5 0 = true := by
  decide +kernel

private theorem partW875k19h19_17 : entry false policyW875k19h19 19 19 35813 35658 5 0 = true := by
  decide +kernel

private theorem partW875k19h19_18 : entry false policyW875k19h19 19 19 35658 35389 5 0 = true := by
  decide +kernel

private theorem partW875k19h19_19 : entry false policyW875k19h19 19 19 35389 34892 5 0 = true := by
  decide +kernel

private theorem partW875k19h19_20 : entry false policyW875k19h19 19 19 34892 33936 5 0 = true := by
  decide +kernel

private theorem partW875k19h19_21 : entry false policyW875k19h19 19 19 33936 32069 4 0 = true := by
  decide +kernel

private theorem partW875k19h19_22 : entry false policyW875k19h19 19 19 32069 28031 4 0 = true := by
  decide +kernel

private theorem partW875k19h19_23 : entry false policyW875k19h19 19 19 28031 19562 4 0 = true := by
  decide +kernel

private theorem partW875k19h19_24 : entry false policyW875k19h19 19 19 19562 0 4 0 = true := by
  decide +kernel

private theorem coverW875k19h19 : Covers false policyW875k19h19 19 19 :=
  ChainAt.cons partW875k19h19_0 (ChainAt.cons partW875k19h19_1 (ChainAt.cons partW875k19h19_2 (ChainAt.cons partW875k19h19_3 (ChainAt.cons partW875k19h19_4 (ChainAt.cons partW875k19h19_5 (ChainAt.cons partW875k19h19_6 (ChainAt.cons partW875k19h19_7 (ChainAt.cons partW875k19h19_8 (ChainAt.cons partW875k19h19_9 (ChainAt.cons partW875k19h19_10 (ChainAt.cons partW875k19h19_11 (ChainAt.cons partW875k19h19_12 (ChainAt.cons partW875k19h19_13 (ChainAt.cons partW875k19h19_14 (ChainAt.cons partW875k19h19_15 (ChainAt.cons partW875k19h19_16 (ChainAt.cons partW875k19h19_17 (ChainAt.cons partW875k19h19_18 (ChainAt.cons partW875k19h19_19 (ChainAt.cons partW875k19h19_20 (ChainAt.cons partW875k19h19_21 (ChainAt.cons partW875k19h19_22 (ChainAt.cons partW875k19h19_23 (ChainAt.endAt partW875k19h19_24))))))))))))))))))))))))

theorem rangeW875k19h19 : Section false 875 899 19 19 :=
  section_of (p:=7643) (u:=96637) (P:=43452) coverW875k19h19 tollW875k19h19 gainW875k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
