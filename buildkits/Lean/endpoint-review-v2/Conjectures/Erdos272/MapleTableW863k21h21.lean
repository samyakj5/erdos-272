module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 863 to 874, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW863k21h21 : Mid.Policy := ⟨863, 874, 7, 5, 8214, 97996, false⟩

private theorem gainW863k21h21 : WorstPoint.Gram.checkGain false 21 47141 863 12 = true := by
  decide +kernel

private theorem tollW863k21h21 : WorstPoint.hitToll policyW863k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW863k21h21_0 : entry false policyW863k21h21 21 21 254000 125387 5 999 = true := by
  decide +kernel

private theorem partW863k21h21_1 : entry false policyW863k21h21 21 21 125387 103075 5 999 = true := by
  decide +kernel

private theorem partW863k21h21_2 : entry false policyW863k21h21 21 21 103075 84303 5 999 = true := by
  decide +kernel

private theorem partW863k21h21_3 : entry false policyW863k21h21 21 21 84303 74673 5 999 = true := by
  decide +kernel

private theorem partW863k21h21_4 : entry false policyW863k21h21 21 21 74673 69694 5 999 = true := by
  decide +kernel

private theorem partW863k21h21_5 : entry false policyW863k21h21 21 21 69694 67042 5 999 = true := by
  decide +kernel

private theorem partW863k21h21_6 : entry false policyW863k21h21 21 21 67042 64900 5 0 = true := by
  decide +kernel

private theorem partW863k21h21_7 : entry false policyW863k21h21 21 21 64900 61739 5 0 = true := by
  decide +kernel

private theorem partW863k21h21_8 : entry false policyW863k21h21 21 21 61739 57063 5 0 = true := by
  decide +kernel

private theorem partW863k21h21_9 : entry false policyW863k21h21 21 21 57063 50008 5 0 = true := by
  decide +kernel

private theorem partW863k21h21_10 : entry false policyW863k21h21 21 21 50008 39236 5 0 = true := by
  decide +kernel

private theorem partW863k21h21_11 : entry false policyW863k21h21 21 21 39236 22124 5 0 = true := by
  decide +kernel

private theorem partW863k21h21_12 : entry false policyW863k21h21 21 21 22124 0 3 0 = true := by
  decide +kernel

private theorem coverW863k21h21 : Covers false policyW863k21h21 21 21 :=
  ChainAt.cons partW863k21h21_0 (ChainAt.cons partW863k21h21_1 (ChainAt.cons partW863k21h21_2 (ChainAt.cons partW863k21h21_3 (ChainAt.cons partW863k21h21_4 (ChainAt.cons partW863k21h21_5 (ChainAt.cons partW863k21h21_6 (ChainAt.cons partW863k21h21_7 (ChainAt.cons partW863k21h21_8 (ChainAt.cons partW863k21h21_9 (ChainAt.cons partW863k21h21_10 (ChainAt.cons partW863k21h21_11 (ChainAt.endAt partW863k21h21_12))))))))))))

theorem rangeW863k21h21 : Section false 863 874 21 21 :=
  section_of (p:=8214) (u:=97996) (P:=47141) coverW863k21h21 tollW863k21h21 gainW863k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
