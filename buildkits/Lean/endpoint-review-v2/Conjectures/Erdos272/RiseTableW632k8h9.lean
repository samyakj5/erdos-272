module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k8h9 : Mid.Policy := ⟨632, 689, 8, 5, 6564, 88816, false⟩

private theorem gainW632k8h9 : WorstPoint.Gram.checkGain false 8 12963 632 58 = true := by
  decide +kernel

private theorem tollW632k8h9 : WorstPoint.hitToll policyW632k8h9 9 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k8h9_0 : entry false policyW632k8h9 8 9 254000 34602 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_1 : entry false policyW632k8h9 8 9 34602 32475 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_2 : entry false policyW632k8h9 8 9 32475 30557 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_3 : entry false policyW632k8h9 8 9 30557 28851 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_4 : entry false policyW632k8h9 8 9 28851 27331 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_5 : entry false policyW632k8h9 8 9 27331 25955 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_6 : entry false policyW632k8h9 8 9 25955 24754 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_7 : entry false policyW632k8h9 8 9 24754 23630 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_8 : entry false policyW632k8h9 8 9 23630 22637 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_9 : entry false policyW632k8h9 8 9 22637 21646 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_10 : entry false policyW632k8h9 8 9 21646 20761 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_11 : entry false policyW632k8h9 8 9 20761 19864 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_12 : entry false policyW632k8h9 8 9 19864 19073 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_13 : entry false policyW632k8h9 8 9 19073 16886 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_14 : entry false policyW632k8h9 8 9 16886 13292 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_15 : entry false policyW632k8h9 8 9 13292 7817 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k8h9_16 : entry false policyW632k8h9 8 9 7817 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem chainW632k8h9_13 : ChainAt false policyW632k8h9 8 9 19073 0 1000000 :=
  ChainAt.cons partW632k8h9_13 (ChainAt.cons partW632k8h9_14 (ChainAt.cons partW632k8h9_15 (ChainAt.endAt partW632k8h9_16)))

private theorem coverW632k8h9 : Covers false policyW632k8h9 8 9 :=
  ChainAt.cons partW632k8h9_0 (ChainAt.cons partW632k8h9_1 (ChainAt.cons partW632k8h9_2 (ChainAt.cons partW632k8h9_3 (ChainAt.cons partW632k8h9_4 (ChainAt.cons partW632k8h9_5 (ChainAt.cons partW632k8h9_6 (ChainAt.cons partW632k8h9_7 (ChainAt.cons partW632k8h9_8 (ChainAt.cons partW632k8h9_9 (ChainAt.cons partW632k8h9_10 (ChainAt.cons partW632k8h9_11 (ChainAt.cons partW632k8h9_12 (chainW632k8h9_13)))))))))))))

theorem rangeW632k8h9 : Section false 632 689 8 9 :=
  section_of (p:=6564) (u:=88816) (P:=12963) coverW632k8h9 tollW632k8h9 gainW632k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
