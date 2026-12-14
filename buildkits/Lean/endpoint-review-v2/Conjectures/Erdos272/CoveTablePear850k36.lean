module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 36 to 49. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear850k36 : Mid.Policy := ⟨850, 899, 2, 1, 12483, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partPear850k36_36_0 : entry policyPear850k36 36 42 254000 163593 3 1 = true := by decide +kernel

private theorem partPear850k36_36_1 : entry policyPear850k36 36 42 163593 127939 5 1 = true := by decide +kernel

private theorem partPear850k36_36_2 : entry policyPear850k36 36 42 127939 115461 5 0 = true := by decide +kernel

private theorem partPear850k36_36_3 : entry policyPear850k36 36 42 115461 98010 5 0 = true := by decide +kernel

private theorem partPear850k36_36_4 : entry policyPear850k36 36 42 98010 80688 5 0 = true := by decide +kernel

private theorem partPear850k36_36_5 : entry policyPear850k36 36 42 80688 67546 5 0 = true := by decide +kernel

private theorem partPear850k36_36_6 : entry policyPear850k36 36 42 67546 57234 5 0 = true := by decide +kernel

private theorem partPear850k36_36_7 : entry policyPear850k36 36 42 57234 48789 5 0 = true := by decide +kernel

private theorem partPear850k36_36_8 : entry policyPear850k36 36 42 48789 41179 5 0 = true := by decide +kernel

private theorem partPear850k36_36_9 : entry policyPear850k36 36 42 41179 33948 5 0 = true := by decide +kernel

private theorem partPear850k36_36_10 : entry policyPear850k36 36 42 33948 27193 5 0 = true := by decide +kernel

private theorem partPear850k36_36_11 : entry policyPear850k36 36 42 27193 21010 4 0 = true := by decide +kernel

private theorem partPear850k36_36_12 : entry policyPear850k36 36 42 21010 14236 4 0 = true := by decide +kernel

private theorem partPear850k36_36_13 : entry policyPear850k36 36 42 14236 4386 4 0 = true := by decide +kernel

private theorem partPear850k36_36_14 : entry policyPear850k36 36 42 4386 0 2 0 = true := by decide +kernel

theorem cPear850k36_36 : Covers policyPear850k36 36 42 :=
  ChainAt.cons partPear850k36_36_0 (ChainAt.cons partPear850k36_36_1 (ChainAt.cons partPear850k36_36_2 (ChainAt.cons partPear850k36_36_3 (ChainAt.cons partPear850k36_36_4 (ChainAt.cons partPear850k36_36_5 (ChainAt.cons partPear850k36_36_6 (ChainAt.cons partPear850k36_36_7 (ChainAt.cons partPear850k36_36_8 (ChainAt.cons partPear850k36_36_9 (ChainAt.cons partPear850k36_36_10 (ChainAt.cons partPear850k36_36_11 (ChainAt.cons partPear850k36_36_12 (ChainAt.cons partPear850k36_36_13 (ChainAt.endAt partPear850k36_36_14))))))))))))))

theorem cPear850k36_43 : Covers policyPear850k36 43 49 := by
  refine ⟨[(199453,2,0),
    (153627,3,0),
    (116324,4,0),
    (88744,4,0),
    (67335,4,0),
    (52315,4,0),
    (40733,4,0),
    (32152,4,0),
    (23661,4,0),
    (16325,4,0),
    (7532,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tablePear850k36 : Table policyPear850k36 36 49 := by
  intro h hh hm
  by_cases h36 : h ≤ 42
  · exact ⟨_,_,by omega,h36,cPear850k36_36⟩
  exact ⟨_,_,by omega,by omega,cPear850k36_43⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
