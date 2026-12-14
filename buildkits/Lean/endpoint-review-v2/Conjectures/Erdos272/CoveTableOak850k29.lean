module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 29 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k29 : Mid.Policy := ⟨850, 899, 7, 5, 10379, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak850k29_29_0 : entry policyOak850k29 29 30 254000 165541 3 1 = true := by decide +kernel

private theorem partOak850k29_29_1 : entry policyOak850k29 29 30 165541 139064 4 1 = true := by decide +kernel

private theorem partOak850k29_29_2 : entry policyOak850k29 29 30 139064 127379 5 1 = true := by decide +kernel

private theorem partOak850k29_29_3 : entry policyOak850k29 29 30 127379 124427 6 1 = true := by decide +kernel

private theorem partOak850k29_29_4 : entry policyOak850k29 29 30 124427 118055 5 1 = true := by decide +kernel

private theorem partOak850k29_29_5 : entry policyOak850k29 29 30 118055 111744 5 0 = true := by decide +kernel

private theorem partOak850k29_29_6 : entry policyOak850k29 29 30 111744 104596 5 0 = true := by decide +kernel

private theorem partOak850k29_29_7 : entry policyOak850k29 29 30 104596 91279 5 0 = true := by decide +kernel

private theorem partOak850k29_29_8 : entry policyOak850k29 29 30 91279 78684 5 0 = true := by decide +kernel

private theorem partOak850k29_29_9 : entry policyOak850k29 29 30 78684 66571 5 0 = true := by decide +kernel

private theorem partOak850k29_29_10 : entry policyOak850k29 29 30 66571 54587 5 0 = true := by decide +kernel

private theorem partOak850k29_29_11 : entry policyOak850k29 29 30 54587 42085 5 0 = true := by decide +kernel

private theorem partOak850k29_29_12 : entry policyOak850k29 29 30 42085 30515 4 0 = true := by decide +kernel

private theorem partOak850k29_29_13 : entry policyOak850k29 29 30 30515 15309 4 0 = true := by decide +kernel

private theorem partOak850k29_29_14 : entry policyOak850k29 29 30 15309 0 3 0 = true := by decide +kernel

theorem cOak850k29_29 : Covers policyOak850k29 29 30 :=
  ChainAt.cons partOak850k29_29_0 (ChainAt.cons partOak850k29_29_1 (ChainAt.cons partOak850k29_29_2 (ChainAt.cons partOak850k29_29_3 (ChainAt.cons partOak850k29_29_4 (ChainAt.cons partOak850k29_29_5 (ChainAt.cons partOak850k29_29_6 (ChainAt.cons partOak850k29_29_7 (ChainAt.cons partOak850k29_29_8 (ChainAt.cons partOak850k29_29_9 (ChainAt.cons partOak850k29_29_10 (ChainAt.cons partOak850k29_29_11 (ChainAt.cons partOak850k29_29_12 (ChainAt.cons partOak850k29_29_13 (ChainAt.endAt partOak850k29_29_14))))))))))))))

theorem cOak850k29_31 : Covers policyOak850k29 31 32 := by
  refine ⟨[(180049,3,1),
    (137755,5,1),
    (123979,5,0),
    (107687,5,0),
    (85137,5,0),
    (65231,5,0),
    (51359,4,0),
    (36943,4,0),
    (20180,4,0),
    (2461,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableOak850k29 : Table policyOak850k29 29 32 := by
  intro h hh hm
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cOak850k29_29⟩
  exact ⟨_,_,by omega,by omega,cOak850k29_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
