module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 875 to 899, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW875k21h21 : Mid.Policy := ⟨875, 899, 7, 5, 8144, 97741, false⟩

private theorem gainW875k21h21 : WorstPoint.Gram.checkGain false 21 47421 875 25 = true := by
  decide +kernel

private theorem tollW875k21h21 : WorstPoint.hitToll policyW875k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW875k21h21_0 : entry false policyW875k21h21 21 21 254000 125840 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_1 : entry false policyW875k21h21 21 21 125840 103141 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_2 : entry false policyW875k21h21 21 21 103141 83982 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_3 : entry false policyW875k21h21 21 21 83982 73902 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_4 : entry false policyW875k21h21 21 21 73902 68613 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_5 : entry false policyW875k21h21 21 21 68613 65935 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_6 : entry false policyW875k21h21 21 21 65935 64453 5 999 = true := by
  decide +kernel

private theorem partW875k21h21_7 : entry false policyW875k21h21 21 21 64453 63452 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_8 : entry false policyW875k21h21 21 21 63452 61972 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_9 : entry false policyW875k21h21 21 21 61972 59651 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_10 : entry false policyW875k21h21 21 21 59651 56221 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_11 : entry false policyW875k21h21 21 21 56221 50853 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_12 : entry false policyW875k21h21 21 21 50853 42611 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_13 : entry false policyW875k21h21 21 21 42611 29485 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_14 : entry false policyW875k21h21 21 21 29485 6601 5 0 = true := by
  decide +kernel

private theorem partW875k21h21_15 : entry false policyW875k21h21 21 21 6601 0 2 0 = true := by
  decide +kernel

private theorem coverW875k21h21 : Covers false policyW875k21h21 21 21 :=
  ChainAt.cons partW875k21h21_0 (ChainAt.cons partW875k21h21_1 (ChainAt.cons partW875k21h21_2 (ChainAt.cons partW875k21h21_3 (ChainAt.cons partW875k21h21_4 (ChainAt.cons partW875k21h21_5 (ChainAt.cons partW875k21h21_6 (ChainAt.cons partW875k21h21_7 (ChainAt.cons partW875k21h21_8 (ChainAt.cons partW875k21h21_9 (ChainAt.cons partW875k21h21_10 (ChainAt.cons partW875k21h21_11 (ChainAt.cons partW875k21h21_12 (ChainAt.cons partW875k21h21_13 (ChainAt.cons partW875k21h21_14 (ChainAt.endAt partW875k21h21_15)))))))))))))))

theorem rangeW875k21h21 : Section false 875 899 21 21 :=
  section_of (p:=8144) (u:=97741) (P:=47421) coverW875k21h21 tollW875k21h21 gainW875k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
