module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 862, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k21h21 : Mid.Policy := ⟨850, 862, 7, 5, 8348, 98207, false⟩

private theorem gainW850k21h21 : WorstPoint.Gram.checkGain false 21 47292 850 13 = true := by
  decide +kernel

private theorem tollW850k21h21 : WorstPoint.hitToll policyW850k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k21h21_0 : entry false policyW850k21h21 21 21 254000 126831 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_1 : entry false policyW850k21h21 21 21 126831 105354 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_2 : entry false policyW850k21h21 21 21 105354 87312 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_3 : entry false policyW850k21h21 21 21 87312 77892 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_4 : entry false policyW850k21h21 21 21 77892 73052 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_5 : entry false policyW850k21h21 21 21 73052 70644 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_6 : entry false policyW850k21h21 21 21 70644 69277 5 999 = true := by
  decide +kernel

private theorem partW850k21h21_7 : entry false policyW850k21h21 21 21 69277 67680 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_8 : entry false policyW850k21h21 21 21 67680 65226 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_9 : entry false policyW850k21h21 21 21 65226 61729 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_10 : entry false policyW850k21h21 21 21 61729 56560 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_11 : entry false policyW850k21h21 21 21 56560 48834 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_12 : entry false policyW850k21h21 21 21 48834 36967 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_13 : entry false policyW850k21h21 21 21 36967 17947 5 0 = true := by
  decide +kernel

private theorem partW850k21h21_14 : entry false policyW850k21h21 21 21 17947 0 3 0 = true := by
  decide +kernel

private theorem coverW850k21h21 : Covers false policyW850k21h21 21 21 :=
  ChainAt.cons partW850k21h21_0 (ChainAt.cons partW850k21h21_1 (ChainAt.cons partW850k21h21_2 (ChainAt.cons partW850k21h21_3 (ChainAt.cons partW850k21h21_4 (ChainAt.cons partW850k21h21_5 (ChainAt.cons partW850k21h21_6 (ChainAt.cons partW850k21h21_7 (ChainAt.cons partW850k21h21_8 (ChainAt.cons partW850k21h21_9 (ChainAt.cons partW850k21h21_10 (ChainAt.cons partW850k21h21_11 (ChainAt.cons partW850k21h21_12 (ChainAt.cons partW850k21h21_13 (ChainAt.endAt partW850k21h21_14))))))))))))))

theorem rangeW850k21h21 : Section false 850 862 21 21 :=
  section_of (p:=8348) (u:=98207) (P:=47292) coverW850k21h21 tollW850k21h21 gainW850k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
