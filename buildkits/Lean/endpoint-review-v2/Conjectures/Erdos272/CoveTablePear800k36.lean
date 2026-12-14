module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 36 to 47. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear800k36 : Mid.Policy := ⟨800, 849, 2, 1, 13011, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partPear800k36_36_0 : entry policyPear800k36 36 40 254000 157546 3 1 = true := by decide +kernel

private theorem partPear800k36_36_1 : entry policyPear800k36 36 40 157546 124409 5 1 = true := by decide +kernel

private theorem partPear800k36_36_2 : entry policyPear800k36 36 40 124409 105840 5 0 = true := by decide +kernel

private theorem partPear800k36_36_3 : entry policyPear800k36 36 40 105840 86069 5 0 = true := by decide +kernel

private theorem partPear800k36_36_4 : entry policyPear800k36 36 40 86069 71193 5 0 = true := by decide +kernel

private theorem partPear800k36_36_5 : entry policyPear800k36 36 40 71193 59900 5 0 = true := by decide +kernel

private theorem partPear800k36_36_6 : entry policyPear800k36 36 40 59900 50922 5 0 = true := by decide +kernel

private theorem partPear800k36_36_7 : entry policyPear800k36 36 40 50922 43033 5 0 = true := by decide +kernel

private theorem partPear800k36_36_8 : entry policyPear800k36 36 40 43033 35723 5 0 = true := by decide +kernel

private theorem partPear800k36_36_9 : entry policyPear800k36 36 40 35723 29044 5 0 = true := by decide +kernel

private theorem partPear800k36_36_10 : entry policyPear800k36 36 40 29044 22965 4 0 = true := by decide +kernel

private theorem partPear800k36_36_11 : entry policyPear800k36 36 40 22965 16536 4 0 = true := by decide +kernel

private theorem partPear800k36_36_12 : entry policyPear800k36 36 40 16536 8094 4 0 = true := by decide +kernel

private theorem partPear800k36_36_13 : entry policyPear800k36 36 40 8094 0 3 0 = true := by decide +kernel

theorem cPear800k36_36 : Covers policyPear800k36 36 40 :=
  ChainAt.cons partPear800k36_36_0 (ChainAt.cons partPear800k36_36_1 (ChainAt.cons partPear800k36_36_2 (ChainAt.cons partPear800k36_36_3 (ChainAt.cons partPear800k36_36_4 (ChainAt.cons partPear800k36_36_5 (ChainAt.cons partPear800k36_36_6 (ChainAt.cons partPear800k36_36_7 (ChainAt.cons partPear800k36_36_8 (ChainAt.cons partPear800k36_36_9 (ChainAt.cons partPear800k36_36_10 (ChainAt.cons partPear800k36_36_11 (ChainAt.cons partPear800k36_36_12 (ChainAt.endAt partPear800k36_36_13)))))))))))))

theorem cPear800k36_41 : Covers policyPear800k36 41 47 := by
  refine ⟨[(161138,3,0),
    (126960,4,0),
    (108617,4,0),
    (86194,4,0),
    (70531,4,0),
    (59313,4,0),
    (47584,5,0),
    (38232,5,0),
    (30601,5,0),
    (23659,5,0),
    (19320,4,0),
    (13949,4,0),
    (7538,4,0),
    (1520,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tablePear800k36 : Table policyPear800k36 36 47 := by
  intro h hh hm
  by_cases h36 : h ≤ 40
  · exact ⟨_,_,by omega,h36,cPear800k36_36⟩
  exact ⟨_,_,by omega,by omega,cPear800k36_41⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
