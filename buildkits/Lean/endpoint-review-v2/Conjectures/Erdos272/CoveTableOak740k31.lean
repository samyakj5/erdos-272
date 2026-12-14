module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 31 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k31 : Mid.Policy := ⟨740, 799, 8, 5, 12576, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak740k31_31_0 : entry policyOak740k31 31 35 254000 200054 3 0 = true := by decide +kernel

private theorem partOak740k31_31_1 : entry policyOak740k31 31 35 200054 161365 5 1 = true := by decide +kernel

private theorem partOak740k31_31_2 : entry policyOak740k31 31 35 161365 147767 5 0 = true := by decide +kernel

private theorem partOak740k31_31_3 : entry policyOak740k31 31 35 147767 139439 5 0 = true := by decide +kernel

private theorem partOak740k31_31_4 : entry policyOak740k31 31 35 139439 132605 6 0 = true := by decide +kernel

private theorem partOak740k31_31_5 : entry policyOak740k31 31 35 132605 128497 6 0 = true := by decide +kernel

private theorem partOak740k31_31_6 : entry policyOak740k31 31 35 128497 126173 6 0 = true := by decide +kernel

private theorem partOak740k31_31_7 : entry policyOak740k31 31 35 126173 124751 6 0 = true := by decide +kernel

private theorem partOak740k31_31_8 : entry policyOak740k31 31 35 124751 117837 5 0 = true := by decide +kernel

private theorem partOak740k31_31_9 : entry policyOak740k31 31 35 117837 109831 5 0 = true := by decide +kernel

private theorem partOak740k31_31_10 : entry policyOak740k31 31 35 109831 96762 5 0 = true := by decide +kernel

private theorem partOak740k31_31_11 : entry policyOak740k31 31 35 96762 85314 5 0 = true := by decide +kernel

private theorem partOak740k31_31_12 : entry policyOak740k31 31 35 85314 75399 5 0 = true := by decide +kernel

private theorem partOak740k31_31_13 : entry policyOak740k31 31 35 75399 66468 5 0 = true := by decide +kernel

private theorem partOak740k31_31_14 : entry policyOak740k31 31 35 66468 58298 5 0 = true := by decide +kernel

private theorem partOak740k31_31_15 : entry policyOak740k31 31 35 58298 50378 5 0 = true := by decide +kernel

private theorem partOak740k31_31_16 : entry policyOak740k31 31 35 50378 42526 5 0 = true := by decide +kernel

private theorem partOak740k31_31_17 : entry policyOak740k31 31 35 42526 36052 4 0 = true := by decide +kernel

private theorem partOak740k31_31_18 : entry policyOak740k31 31 35 36052 28501 4 0 = true := by decide +kernel

private theorem partOak740k31_31_19 : entry policyOak740k31 31 35 28501 18632 4 0 = true := by decide +kernel

private theorem partOak740k31_31_20 : entry policyOak740k31 31 35 18632 9379 3 0 = true := by decide +kernel

private theorem partOak740k31_31_21 : entry policyOak740k31 31 35 9379 0 2 0 = true := by decide +kernel

theorem cOak740k31_31 : Covers policyOak740k31 31 35 :=
  ChainAt.cons partOak740k31_31_0 (ChainAt.cons partOak740k31_31_1 (ChainAt.cons partOak740k31_31_2 (ChainAt.cons partOak740k31_31_3 (ChainAt.cons partOak740k31_31_4 (ChainAt.cons partOak740k31_31_5 (ChainAt.cons partOak740k31_31_6 (ChainAt.cons partOak740k31_31_7 (ChainAt.cons partOak740k31_31_8 (ChainAt.cons partOak740k31_31_9 (ChainAt.cons partOak740k31_31_10 (ChainAt.cons partOak740k31_31_11 (ChainAt.cons partOak740k31_31_12 (ChainAt.cons partOak740k31_31_13 (ChainAt.cons partOak740k31_31_14 (ChainAt.cons partOak740k31_31_15 (ChainAt.cons partOak740k31_31_16 (ChainAt.cons partOak740k31_31_17 (ChainAt.cons partOak740k31_31_18 (ChainAt.cons partOak740k31_31_19 (ChainAt.cons partOak740k31_31_20 (ChainAt.endAt partOak740k31_31_21)))))))))))))))))))))

theorem cOak740k31_36 : Covers policyOak740k31 36 36 := by
  refine ⟨[(164104,3,0),
    (128382,4,0),
    (106893,4,0),
    (79125,4,0),
    (56834,4,0),
    (37942,4,0),
    (20200,4,0),
    (4261,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableOak740k31 : Table policyOak740k31 31 36 := by
  intro h hh hm
  by_cases h31 : h ≤ 35
  · exact ⟨_,_,by omega,h31,cOak740k31_31⟩
  exact ⟨_,_,by omega,by omega,cOak740k31_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
