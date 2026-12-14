module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 27 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear850k27 : Mid.Policy := ⟨850, 899, 2, 1, 10845, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear850k27_27 : Covers policyPear850k27 27 28 := by
  refine ⟨[(118854,1,1),
    (70129,2,1),
    (38927,3,998),
    (22657,4,998),
    (10820,5,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem cPear850k27_29 : Covers policyPear850k27 29 30 := by
  refine ⟨[(150619,1,1),
    (91577,2,1),
    (54649,3,998),
    (36593,4,998),
    (25754,5,998),
    (19863,4,0),
    (10444,4,0),
    (0,3,0)],?_⟩
  decide +kernel

private theorem partPear850k27_31_0 : entry policyPear850k27 31 34 254000 221206 1 1 = true := by decide +kernel

private theorem partPear850k27_31_1 : entry policyPear850k27 31 34 221206 130400 2 1 = true := by decide +kernel

private theorem partPear850k27_31_2 : entry policyPear850k27 31 34 130400 101479 3 1 = true := by decide +kernel

private theorem partPear850k27_31_3 : entry policyPear850k27 31 34 101479 70561 4 998 = true := by decide +kernel

private theorem partPear850k27_31_4 : entry policyPear850k27 31 34 70561 56642 5 998 = true := by decide +kernel

private theorem partPear850k27_31_5 : entry policyPear850k27 31 34 56642 51707 5 998 = true := by decide +kernel

private theorem partPear850k27_31_6 : entry policyPear850k27 31 34 51707 47390 5 0 = true := by decide +kernel

private theorem partPear850k27_31_7 : entry policyPear850k27 31 34 47390 43082 5 0 = true := by decide +kernel

private theorem partPear850k27_31_8 : entry policyPear850k27 31 34 43082 38478 5 0 = true := by decide +kernel

private theorem partPear850k27_31_9 : entry policyPear850k27 31 34 38478 33331 5 0 = true := by decide +kernel

private theorem partPear850k27_31_10 : entry policyPear850k27 31 34 33331 27127 5 0 = true := by decide +kernel

private theorem partPear850k27_31_11 : entry policyPear850k27 31 34 27127 21292 4 0 = true := by decide +kernel

private theorem partPear850k27_31_12 : entry policyPear850k27 31 34 21292 12687 4 0 = true := by decide +kernel

private theorem partPear850k27_31_13 : entry policyPear850k27 31 34 12687 2231 3 0 = true := by decide +kernel

private theorem partPear850k27_31_14 : entry policyPear850k27 31 34 2231 0 1 1 = true := by decide +kernel

theorem cPear850k27_31 : Covers policyPear850k27 31 34 :=
  ChainAt.cons partPear850k27_31_0 (ChainAt.cons partPear850k27_31_1 (ChainAt.cons partPear850k27_31_2 (ChainAt.cons partPear850k27_31_3 (ChainAt.cons partPear850k27_31_4 (ChainAt.cons partPear850k27_31_5 (ChainAt.cons partPear850k27_31_6 (ChainAt.cons partPear850k27_31_7 (ChainAt.cons partPear850k27_31_8 (ChainAt.cons partPear850k27_31_9 (ChainAt.cons partPear850k27_31_10 (ChainAt.cons partPear850k27_31_11 (ChainAt.cons partPear850k27_31_12 (ChainAt.cons partPear850k27_31_13 (ChainAt.endAt partPear850k27_31_14))))))))))))))

theorem cPear850k27_35 : Covers policyPear850k27 35 35 := by
  refine ⟨[(144787,2,1),
    (109428,3,1),
    (78421,4,998),
    (59001,5,0),
    (43039,5,0),
    (31256,4,0),
    (18642,4,0),
    (7714,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tablePear850k27 : Table policyPear850k27 27 35 := by
  intro h hh hm
  by_cases h27 : h ≤ 28
  · exact ⟨_,_,by omega,h27,cPear850k27_27⟩
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cPear850k27_29⟩
  by_cases h31 : h ≤ 34
  · exact ⟨_,_,by omega,h31,cPear850k27_31⟩
  exact ⟨_,_,by omega,by omega,cPear850k27_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
