module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 824, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k23h23 : Mid.Policy := ⟨800, 824, 3, 2, 9339, 99485, false⟩

private theorem gainW800k23h23 : WorstPoint.Gram.checkGain false 23 49647 800 25 = true := by
  decide +kernel

private theorem tollW800k23h23 : WorstPoint.hitToll policyW800k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k23h23_0 : entry false policyW800k23h23 23 23 254000 145832 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_1 : entry false policyW800k23h23 23 23 145832 131897 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_2 : entry false policyW800k23h23 23 23 131897 126731 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_3 : entry false policyW800k23h23 23 23 126731 124638 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_4 : entry false policyW800k23h23 23 23 124638 119057 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_5 : entry false policyW800k23h23 23 23 119057 111660 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_6 : entry false policyW800k23h23 23 23 111660 100603 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_7 : entry false policyW800k23h23 23 23 100603 86849 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_8 : entry false policyW800k23h23 23 23 86849 69599 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_9 : entry false policyW800k23h23 23 23 69599 47593 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_10 : entry false policyW800k23h23 23 23 47593 17907 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k23h23_11 : entry false policyW800k23h23 23 23 17907 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem coverW800k23h23 : Covers false policyW800k23h23 23 23 :=
  ChainAt.cons partW800k23h23_0 (ChainAt.cons partW800k23h23_1 (ChainAt.cons partW800k23h23_2 (ChainAt.cons partW800k23h23_3 (ChainAt.cons partW800k23h23_4 (ChainAt.cons partW800k23h23_5 (ChainAt.cons partW800k23h23_6 (ChainAt.cons partW800k23h23_7 (ChainAt.cons partW800k23h23_8 (ChainAt.cons partW800k23h23_9 (ChainAt.cons partW800k23h23_10 (ChainAt.endAt partW800k23h23_11)))))))))))

theorem rangeW800k23h23 : Section false 800 824 23 23 :=
  section_of (p:=9339) (u:=99485) (P:=49647) coverW800k23h23 tollW800k23h23 gainW800k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
