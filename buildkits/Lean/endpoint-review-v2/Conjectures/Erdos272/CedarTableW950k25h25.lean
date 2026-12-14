module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k25h25 : Mid.Policy := ⟨950, 999, 8, 5, 8337, 98548, false⟩

private theorem gainW950k25h25 : WorstPoint.Gram.checkGain false 25 55345 950 50 = true := by
  decide +kernel

private theorem tollW950k25h25 : WorstPoint.hitToll policyW950k25h25 25 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k25h25_0 : entry false policyW950k25h25 25 25 254000 148425 6 999 = true := by
  decide +kernel

private theorem partW950k25h25_1 : entry false policyW950k25h25 25 25 148425 132116 6 999 = true := by
  decide +kernel

private theorem partW950k25h25_2 : entry false policyW950k25h25 25 25 132116 129519 6 999 = true := by
  decide +kernel

private theorem partW950k25h25_3 : entry false policyW950k25h25 25 25 129519 127549 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_4 : entry false policyW950k25h25 25 25 127549 125802 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_5 : entry false policyW950k25h25 25 25 125802 124425 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_6 : entry false policyW950k25h25 25 25 124425 115863 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_7 : entry false policyW950k25h25 25 25 115863 103889 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_8 : entry false policyW950k25h25 25 25 103889 80419 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_9 : entry false policyW950k25h25 25 25 80419 53856 6 0 = true := by
  decide +kernel

private theorem partW950k25h25_10 : entry false policyW950k25h25 25 25 53856 21849 5 0 = true := by
  decide +kernel

private theorem partW950k25h25_11 : entry false policyW950k25h25 25 25 21849 0 3 0 = true := by
  decide +kernel

private theorem coverW950k25h25 : Covers false policyW950k25h25 25 25 :=
  ChainAt.cons partW950k25h25_0 (ChainAt.cons partW950k25h25_1 (ChainAt.cons partW950k25h25_2 (ChainAt.cons partW950k25h25_3 (ChainAt.cons partW950k25h25_4 (ChainAt.cons partW950k25h25_5 (ChainAt.cons partW950k25h25_6 (ChainAt.cons partW950k25h25_7 (ChainAt.cons partW950k25h25_8 (ChainAt.cons partW950k25h25_9 (ChainAt.cons partW950k25h25_10 (ChainAt.endAt partW950k25h25_11)))))))))))

theorem rangeW950k25h25 : Section false 950 999 25 25 :=
  section_of (p:=8337) (u:=98548) (P:=55345) coverW950k25h25 tollW950k25h25 gainW950k25h25
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
