module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 854 to 856, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW854k19h19 : Mid.Policy := ⟨854, 856, 7, 5, 7756, 97381, false⟩

private theorem gainW854k19h19 : WorstPoint.Gram.checkGain false 19 44170 854 3 = true := by
  decide +kernel

private theorem tollW854k19h19 : WorstPoint.hitToll policyW854k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW854k19h19_0 : entry false policyW854k19h19 19 19 254000 118507 4 999 = true := by
  decide +kernel

private theorem partW854k19h19_1 : entry false policyW854k19h19 19 19 118507 86684 4 999 = true := by
  decide +kernel

private theorem partW854k19h19_2 : entry false policyW854k19h19 19 19 86684 68150 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_3 : entry false policyW854k19h19 19 19 68150 57046 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_4 : entry false policyW854k19h19 19 19 57046 50389 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_5 : entry false policyW854k19h19 19 19 50389 46197 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_6 : entry false policyW854k19h19 19 19 46197 43466 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_7 : entry false policyW854k19h19 19 19 43466 41653 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_8 : entry false policyW854k19h19 19 19 41653 40539 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_9 : entry false policyW854k19h19 19 19 40539 39887 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_10 : entry false policyW854k19h19 19 19 39887 39298 5 999 = true := by
  decide +kernel

private theorem partW854k19h19_11 : entry false policyW854k19h19 19 19 39298 38697 5 0 = true := by
  decide +kernel

private theorem partW854k19h19_12 : entry false policyW854k19h19 19 19 38697 37497 5 0 = true := by
  decide +kernel

private theorem partW854k19h19_13 : entry false policyW854k19h19 19 19 37497 35299 5 0 = true := by
  decide +kernel

private theorem partW854k19h19_14 : entry false policyW854k19h19 19 19 35299 31215 5 0 = true := by
  decide +kernel

private theorem partW854k19h19_15 : entry false policyW854k19h19 19 19 31215 22918 4 0 = true := by
  decide +kernel

private theorem partW854k19h19_16 : entry false policyW854k19h19 19 19 22918 4276 4 0 = true := by
  decide +kernel

private theorem partW854k19h19_17 : entry false policyW854k19h19 19 19 4276 0 1 1 = true := by
  decide +kernel

private theorem coverW854k19h19 : Covers false policyW854k19h19 19 19 :=
  ChainAt.cons partW854k19h19_0 (ChainAt.cons partW854k19h19_1 (ChainAt.cons partW854k19h19_2 (ChainAt.cons partW854k19h19_3 (ChainAt.cons partW854k19h19_4 (ChainAt.cons partW854k19h19_5 (ChainAt.cons partW854k19h19_6 (ChainAt.cons partW854k19h19_7 (ChainAt.cons partW854k19h19_8 (ChainAt.cons partW854k19h19_9 (ChainAt.cons partW854k19h19_10 (ChainAt.cons partW854k19h19_11 (ChainAt.cons partW854k19h19_12 (ChainAt.cons partW854k19h19_13 (ChainAt.cons partW854k19h19_14 (ChainAt.cons partW854k19h19_15 (ChainAt.cons partW854k19h19_16 (ChainAt.endAt partW854k19h19_17)))))))))))))))))

theorem rangeW854k19h19 : Section false 854 856 19 19 :=
  section_of (p:=7756) (u:=97381) (P:=44170) coverW854k19h19 tollW854k19h19 gainW854k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
