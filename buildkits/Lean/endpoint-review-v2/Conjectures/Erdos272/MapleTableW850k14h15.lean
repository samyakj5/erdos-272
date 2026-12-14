module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 14 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k14h15 : Mid.Policy := ⟨850, 899, 7, 5, 6900, 93352, false⟩

private theorem gainW850k14h15 : WorstPoint.Gram.checkGain false 14 31638 850 50 = true := by
  decide +kernel

private theorem tollW850k14h15 : WorstPoint.hitToll policyW850k14h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k14h15_0 : entry false policyW850k14h15 14 15 254000 116994 2 999 = true := by
  decide +kernel

private theorem partW850k14h15_1 : entry false policyW850k14h15 14 15 116994 83429 3 999 = true := by
  decide +kernel

private theorem partW850k14h15_2 : entry false policyW850k14h15 14 15 83429 62237 3 999 = true := by
  decide +kernel

private theorem partW850k14h15_3 : entry false policyW850k14h15 14 15 62237 49235 3 999 = true := by
  decide +kernel

private theorem partW850k14h15_4 : entry false policyW850k14h15 14 15 49235 41286 3 999 = true := by
  decide +kernel

private theorem partW850k14h15_5 : entry false policyW850k14h15 14 15 41286 36425 3 999 = true := by
  decide +kernel

private theorem partW850k14h15_6 : entry false policyW850k14h15 14 15 36425 32786 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_7 : entry false policyW850k14h15 14 15 32786 29552 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_8 : entry false policyW850k14h15 14 15 29552 26616 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_9 : entry false policyW850k14h15 14 15 26616 23979 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_10 : entry false policyW850k14h15 14 15 23979 20976 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_11 : entry false policyW850k14h15 14 15 20976 17247 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_12 : entry false policyW850k14h15 14 15 17247 12101 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_13 : entry false policyW850k14h15 14 15 12101 4551 4 999 = true := by
  decide +kernel

private theorem partW850k14h15_14 : entry false policyW850k14h15 14 15 4551 0 2 0 = true := by
  decide +kernel

private theorem coverW850k14h15 : Covers false policyW850k14h15 14 15 :=
  ChainAt.cons partW850k14h15_0 (ChainAt.cons partW850k14h15_1 (ChainAt.cons partW850k14h15_2 (ChainAt.cons partW850k14h15_3 (ChainAt.cons partW850k14h15_4 (ChainAt.cons partW850k14h15_5 (ChainAt.cons partW850k14h15_6 (ChainAt.cons partW850k14h15_7 (ChainAt.cons partW850k14h15_8 (ChainAt.cons partW850k14h15_9 (ChainAt.cons partW850k14h15_10 (ChainAt.cons partW850k14h15_11 (ChainAt.cons partW850k14h15_12 (ChainAt.cons partW850k14h15_13 (ChainAt.endAt partW850k14h15_14))))))))))))))

theorem rangeW850k14h15 : Section false 850 899 14 15 :=
  section_of (p:=6900) (u:=93352) (P:=31638) coverW850k14h15 tollW850k14h15 gainW850k14h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
