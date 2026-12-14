module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 852 to 853, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW852k19h19 : Mid.Policy := ⟨852, 853, 7, 5, 7774, 97192, false⟩

private theorem gainW852k19h19 : WorstPoint.Gram.checkGain false 19 43388 852 2 = true := by
  decide +kernel

private theorem tollW852k19h19 : WorstPoint.hitToll policyW852k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW852k19h19_0 : entry false policyW852k19h19 19 19 254000 118857 4 999 = true := by
  decide +kernel

private theorem partW852k19h19_1 : entry false policyW852k19h19 19 19 118857 87350 4 999 = true := by
  decide +kernel

private theorem partW852k19h19_2 : entry false policyW852k19h19 19 19 87350 68814 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_3 : entry false policyW852k19h19 19 19 68814 57884 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_4 : entry false policyW852k19h19 19 19 57884 51254 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_5 : entry false policyW852k19h19 19 19 51254 47105 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_6 : entry false policyW852k19h19 19 19 47105 44460 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_7 : entry false policyW852k19h19 19 19 44460 42578 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_8 : entry false policyW852k19h19 19 19 42578 41461 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_9 : entry false policyW852k19h19 19 19 41461 40752 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_10 : entry false policyW852k19h19 19 19 40752 40378 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_11 : entry false policyW852k19h19 19 19 40378 39959 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_12 : entry false policyW852k19h19 19 19 39959 39714 5 999 = true := by
  decide +kernel

private theorem partW852k19h19_13 : entry false policyW852k19h19 19 19 39714 39434 5 0 = true := by
  decide +kernel

private theorem partW852k19h19_14 : entry false policyW852k19h19 19 19 39434 38929 5 0 = true := by
  decide +kernel

private theorem partW852k19h19_15 : entry false policyW852k19h19 19 19 38929 37890 5 0 = true := by
  decide +kernel

private theorem partW852k19h19_16 : entry false policyW852k19h19 19 19 37890 36041 5 0 = true := by
  decide +kernel

private theorem partW852k19h19_17 : entry false policyW852k19h19 19 19 36041 32575 5 0 = true := by
  decide +kernel

private theorem partW852k19h19_18 : entry false policyW852k19h19 19 19 32575 25777 4 0 = true := by
  decide +kernel

private theorem partW852k19h19_19 : entry false policyW852k19h19 19 19 25777 10964 4 0 = true := by
  decide +kernel

private theorem partW852k19h19_20 : entry false policyW852k19h19 19 19 10964 0 2 0 = true := by
  decide +kernel

private theorem coverW852k19h19 : Covers false policyW852k19h19 19 19 :=
  ChainAt.cons partW852k19h19_0 (ChainAt.cons partW852k19h19_1 (ChainAt.cons partW852k19h19_2 (ChainAt.cons partW852k19h19_3 (ChainAt.cons partW852k19h19_4 (ChainAt.cons partW852k19h19_5 (ChainAt.cons partW852k19h19_6 (ChainAt.cons partW852k19h19_7 (ChainAt.cons partW852k19h19_8 (ChainAt.cons partW852k19h19_9 (ChainAt.cons partW852k19h19_10 (ChainAt.cons partW852k19h19_11 (ChainAt.cons partW852k19h19_12 (ChainAt.cons partW852k19h19_13 (ChainAt.cons partW852k19h19_14 (ChainAt.cons partW852k19h19_15 (ChainAt.cons partW852k19h19_16 (ChainAt.cons partW852k19h19_17 (ChainAt.cons partW852k19h19_18 (ChainAt.cons partW852k19h19_19 (ChainAt.endAt partW852k19h19_20))))))))))))))))))))

theorem rangeW852k19h19 : Section false 852 853 19 19 :=
  section_of (p:=7774) (u:=97192) (P:=43388) coverW852k19h19 tollW852k19h19 gainW852k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
