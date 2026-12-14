module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 857 to 862, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW857k19h19 : Mid.Policy := ⟨857, 862, 7, 5, 7745, 97136, false⟩

private theorem gainW857k19h19 : WorstPoint.Gram.checkGain false 19 43599 857 6 = true := by
  decide +kernel

private theorem tollW857k19h19 : WorstPoint.hitToll policyW857k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW857k19h19_0 : entry false policyW857k19h19 19 19 254000 118524 4 999 = true := by
  decide +kernel

private theorem partW857k19h19_1 : entry false policyW857k19h19 19 19 118524 86625 4 999 = true := by
  decide +kernel

private theorem partW857k19h19_2 : entry false policyW857k19h19 19 19 86625 68016 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_3 : entry false policyW857k19h19 19 19 68016 57080 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_4 : entry false policyW857k19h19 19 19 57080 50399 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_5 : entry false policyW857k19h19 19 19 50399 46201 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_6 : entry false policyW857k19h19 19 19 46201 43399 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_7 : entry false policyW857k19h19 19 19 43399 41526 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_8 : entry false policyW857k19h19 19 19 41526 40399 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_9 : entry false policyW857k19h19 19 19 40399 39744 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_10 : entry false policyW857k19h19 19 19 39744 39147 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_11 : entry false policyW857k19h19 19 19 39147 38791 5 999 = true := by
  decide +kernel

private theorem partW857k19h19_12 : entry false policyW857k19h19 19 19 38791 38171 5 0 = true := by
  decide +kernel

private theorem partW857k19h19_13 : entry false policyW857k19h19 19 19 38171 37084 5 0 = true := by
  decide +kernel

private theorem partW857k19h19_14 : entry false policyW857k19h19 19 19 37084 35084 5 0 = true := by
  decide +kernel

private theorem partW857k19h19_15 : entry false policyW857k19h19 19 19 35084 31360 5 0 = true := by
  decide +kernel

private theorem partW857k19h19_16 : entry false policyW857k19h19 19 19 31360 23770 4 0 = true := by
  decide +kernel

private theorem partW857k19h19_17 : entry false policyW857k19h19 19 19 23770 7195 4 0 = true := by
  decide +kernel

private theorem partW857k19h19_18 : entry false policyW857k19h19 19 19 7195 0 2 0 = true := by
  decide +kernel

private theorem coverW857k19h19 : Covers false policyW857k19h19 19 19 :=
  ChainAt.cons partW857k19h19_0 (ChainAt.cons partW857k19h19_1 (ChainAt.cons partW857k19h19_2 (ChainAt.cons partW857k19h19_3 (ChainAt.cons partW857k19h19_4 (ChainAt.cons partW857k19h19_5 (ChainAt.cons partW857k19h19_6 (ChainAt.cons partW857k19h19_7 (ChainAt.cons partW857k19h19_8 (ChainAt.cons partW857k19h19_9 (ChainAt.cons partW857k19h19_10 (ChainAt.cons partW857k19h19_11 (ChainAt.cons partW857k19h19_12 (ChainAt.cons partW857k19h19_13 (ChainAt.cons partW857k19h19_14 (ChainAt.cons partW857k19h19_15 (ChainAt.cons partW857k19h19_16 (ChainAt.cons partW857k19h19_17 (ChainAt.endAt partW857k19h19_18))))))))))))))))))

theorem rangeW857k19h19 : Section false 857 862 19 19 :=
  section_of (p:=7745) (u:=97136) (P:=43599) coverW857k19h19 tollW857k19h19 gainW857k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
