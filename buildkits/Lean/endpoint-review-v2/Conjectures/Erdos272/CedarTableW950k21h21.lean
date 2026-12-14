module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k21h21 : Mid.Policy := ⟨950, 999, 8, 5, 7581, 96780, false⟩

private theorem gainW950k21h21 : WorstPoint.Gram.checkGain false 21 48278 950 50 = true := by
  decide +kernel

private theorem tollW950k21h21 : WorstPoint.hitToll policyW950k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k21h21_0 : entry false policyW950k21h21 21 21 254000 135923 4 999 = true := by
  decide +kernel

private theorem partW950k21h21_1 : entry false policyW950k21h21 21 21 135923 118962 4 999 = true := by
  decide +kernel

private theorem partW950k21h21_2 : entry false policyW950k21h21 21 21 118962 104073 5 999 = true := by
  decide +kernel

private theorem partW950k21h21_3 : entry false policyW950k21h21 21 21 104073 78908 5 999 = true := by
  decide +kernel

private theorem partW950k21h21_4 : entry false policyW950k21h21 21 21 78908 66002 5 999 = true := by
  decide +kernel

private theorem partW950k21h21_5 : entry false policyW950k21h21 21 21 66002 59117 5 999 = true := by
  decide +kernel

private theorem partW950k21h21_6 : entry false policyW950k21h21 21 21 59117 55444 5 999 = true := by
  decide +kernel

private theorem partW950k21h21_7 : entry false policyW950k21h21 21 21 55444 53388 5 999 = true := by
  decide +kernel

private theorem partW950k21h21_8 : entry false policyW950k21h21 21 21 53388 52284 5 0 = true := by
  decide +kernel

private theorem partW950k21h21_9 : entry false policyW950k21h21 21 21 52284 50466 5 0 = true := by
  decide +kernel

private theorem partW950k21h21_10 : entry false policyW950k21h21 21 21 50466 47391 5 0 = true := by
  decide +kernel

private theorem partW950k21h21_11 : entry false policyW950k21h21 21 21 47391 42389 5 0 = true := by
  decide +kernel

private theorem partW950k21h21_12 : entry false policyW950k21h21 21 21 42389 33892 5 0 = true := by
  decide +kernel

private theorem partW950k21h21_13 : entry false policyW950k21h21 21 21 33892 19243 5 0 = true := by
  decide +kernel

private theorem partW950k21h21_14 : entry false policyW950k21h21 21 21 19243 0 3 0 = true := by
  decide +kernel

private theorem coverW950k21h21 : Covers false policyW950k21h21 21 21 :=
  ChainAt.cons partW950k21h21_0 (ChainAt.cons partW950k21h21_1 (ChainAt.cons partW950k21h21_2 (ChainAt.cons partW950k21h21_3 (ChainAt.cons partW950k21h21_4 (ChainAt.cons partW950k21h21_5 (ChainAt.cons partW950k21h21_6 (ChainAt.cons partW950k21h21_7 (ChainAt.cons partW950k21h21_8 (ChainAt.cons partW950k21h21_9 (ChainAt.cons partW950k21h21_10 (ChainAt.cons partW950k21h21_11 (ChainAt.cons partW950k21h21_12 (ChainAt.cons partW950k21h21_13 (ChainAt.endAt partW950k21h21_14))))))))))))))

theorem rangeW950k21h21 : Section false 950 999 21 21 :=
  section_of (p:=7581) (u:=96780) (P:=48278) coverW950k21h21 tollW950k21h21 gainW950k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
