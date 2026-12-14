module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k23h23 : Mid.Policy := ⟨850, 899, 7, 5, 8879, 98641, false⟩

private theorem gainW850k23h23 : WorstPoint.Gram.checkGain false 23 50658 850 50 = true := by
  decide +kernel

private theorem tollW850k23h23 : WorstPoint.hitToll policyW850k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k23h23_0 : entry false policyW850k23h23 23 23 254000 140243 6 999 = true := by
  decide +kernel

private theorem partW850k23h23_1 : entry false policyW850k23h23 23 23 140243 123559 6 999 = true := by
  decide +kernel

private theorem partW850k23h23_2 : entry false policyW850k23h23 23 23 123559 111738 6 999 = true := by
  decide +kernel

private theorem partW850k23h23_3 : entry false policyW850k23h23 23 23 111738 103202 6 999 = true := by
  decide +kernel

private theorem partW850k23h23_4 : entry false policyW850k23h23 23 23 103202 97522 5 0 = true := by
  decide +kernel

private theorem partW850k23h23_5 : entry false policyW850k23h23 23 23 97522 90235 5 0 = true := by
  decide +kernel

private theorem partW850k23h23_6 : entry false policyW850k23h23 23 23 90235 80864 5 0 = true := by
  decide +kernel

private theorem partW850k23h23_7 : entry false policyW850k23h23 23 23 80864 68772 5 0 = true := by
  decide +kernel

private theorem partW850k23h23_8 : entry false policyW850k23h23 23 23 68772 52867 5 0 = true := by
  decide +kernel

private theorem partW850k23h23_9 : entry false policyW850k23h23 23 23 52867 31293 5 0 = true := by
  decide +kernel

private theorem partW850k23h23_10 : entry false policyW850k23h23 23 23 31293 0 4 0 = true := by
  decide +kernel

private theorem coverW850k23h23 : Covers false policyW850k23h23 23 23 :=
  ChainAt.cons partW850k23h23_0 (ChainAt.cons partW850k23h23_1 (ChainAt.cons partW850k23h23_2 (ChainAt.cons partW850k23h23_3 (ChainAt.cons partW850k23h23_4 (ChainAt.cons partW850k23h23_5 (ChainAt.cons partW850k23h23_6 (ChainAt.cons partW850k23h23_7 (ChainAt.cons partW850k23h23_8 (ChainAt.cons partW850k23h23_9 (ChainAt.endAt partW850k23h23_10))))))))))

theorem rangeW850k23h23 : Section false 850 899 23 23 :=
  section_of (p:=8879) (u:=98641) (P:=50658) coverW850k23h23 tollW850k23h23 gainW850k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
