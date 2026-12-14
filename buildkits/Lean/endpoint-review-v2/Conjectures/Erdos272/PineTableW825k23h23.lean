module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 825 to 849, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW825k23h23 : Mid.Policy := ⟨825, 849, 3, 2, 9059, 99047, false⟩

private theorem gainW825k23h23 : WorstPoint.Gram.checkGain false 23 49510 825 25 = true := by
  decide +kernel

private theorem tollW825k23h23 : WorstPoint.hitToll policyW825k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW825k23h23_0 : entry false policyW825k23h23 23 23 254000 141711 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_1 : entry false policyW825k23h23 23 23 141711 126422 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_2 : entry false policyW825k23h23 23 23 126422 120543 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_3 : entry false policyW825k23h23 23 23 120543 112042 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_4 : entry false policyW825k23h23 23 23 112042 102371 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_5 : entry false policyW825k23h23 23 23 102371 90345 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_6 : entry false policyW825k23h23 23 23 90345 75163 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_7 : entry false policyW825k23h23 23 23 75163 55618 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_8 : entry false policyW825k23h23 23 23 55618 29892 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW825k23h23_9 : entry false policyW825k23h23 23 23 29892 0 4 1000 0 1000000 = true := by
  decide +kernel

private theorem coverW825k23h23 : Covers false policyW825k23h23 23 23 :=
  ChainAt.cons partW825k23h23_0 (ChainAt.cons partW825k23h23_1 (ChainAt.cons partW825k23h23_2 (ChainAt.cons partW825k23h23_3 (ChainAt.cons partW825k23h23_4 (ChainAt.cons partW825k23h23_5 (ChainAt.cons partW825k23h23_6 (ChainAt.cons partW825k23h23_7 (ChainAt.cons partW825k23h23_8 (ChainAt.endAt partW825k23h23_9)))))))))

theorem rangeW825k23h23 : Section false 825 849 23 23 :=
  section_of (p:=9059) (u:=99047) (P:=49510) coverW825k23h23 tollW825k23h23 gainW825k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
