module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 862, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k18h18 : Mid.Policy := ⟨850, 862, 7, 5, 7460, 96464, false⟩

private theorem gainW850k18h18 : WorstPoint.Gram.checkGain false 18 41283 850 13 = true := by
  decide +kernel

private theorem tollW850k18h18 : WorstPoint.hitToll policyW850k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k18h18_0 : entry false policyW850k18h18 18 18 254000 117555 4 999 = true := by
  decide +kernel

private theorem partW850k18h18_1 : entry false policyW850k18h18 18 18 117555 83483 4 999 = true := by
  decide +kernel

private theorem partW850k18h18_2 : entry false policyW850k18h18 18 18 83483 64103 4 999 = true := by
  decide +kernel

private theorem partW850k18h18_3 : entry false policyW850k18h18 18 18 64103 53532 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_4 : entry false policyW850k18h18 18 18 53532 46289 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_5 : entry false policyW850k18h18 18 18 46289 41265 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_6 : entry false policyW850k18h18 18 18 41265 37643 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_7 : entry false policyW850k18h18 18 18 37643 34993 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_8 : entry false policyW850k18h18 18 18 34993 32777 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_9 : entry false policyW850k18h18 18 18 32777 31286 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_10 : entry false policyW850k18h18 18 18 31286 29950 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_11 : entry false policyW850k18h18 18 18 29950 28819 5 999 = true := by
  decide +kernel

private theorem partW850k18h18_12 : entry false policyW850k18h18 18 18 28819 27714 4 0 = true := by
  decide +kernel

private theorem partW850k18h18_13 : entry false policyW850k18h18 18 18 27714 25264 4 0 = true := by
  decide +kernel

private theorem partW850k18h18_14 : entry false policyW850k18h18 18 18 25264 19339 4 0 = true := by
  decide +kernel

private theorem partW850k18h18_15 : entry false policyW850k18h18 18 18 19339 3704 4 0 = true := by
  decide +kernel

private theorem partW850k18h18_16 : entry false policyW850k18h18 18 18 3704 0 1 1 = true := by
  decide +kernel

private theorem coverW850k18h18 : Covers false policyW850k18h18 18 18 :=
  ChainAt.cons partW850k18h18_0 (ChainAt.cons partW850k18h18_1 (ChainAt.cons partW850k18h18_2 (ChainAt.cons partW850k18h18_3 (ChainAt.cons partW850k18h18_4 (ChainAt.cons partW850k18h18_5 (ChainAt.cons partW850k18h18_6 (ChainAt.cons partW850k18h18_7 (ChainAt.cons partW850k18h18_8 (ChainAt.cons partW850k18h18_9 (ChainAt.cons partW850k18h18_10 (ChainAt.cons partW850k18h18_11 (ChainAt.cons partW850k18h18_12 (ChainAt.cons partW850k18h18_13 (ChainAt.cons partW850k18h18_14 (ChainAt.cons partW850k18h18_15 (ChainAt.endAt partW850k18h18_16))))))))))))))))

theorem rangeW850k18h18 : Section false 850 862 18 18 :=
  section_of (p:=7460) (u:=96464) (P:=41283) coverW850k18h18 tollW850k18h18 gainW850k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
