module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 27 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear800k27 : Mid.Policy := ⟨800, 849, 2, 1, 11524, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear800k27_27 : Covers policyPear800k27 27 28 := by
  refine ⟨[(131500,1,1),
    (84543,2,1),
    (65335,2,998),
    (44141,3,998),
    (30260,4,998),
    (23431,4,998),
    (16619,5,998),
    (9793,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem cPear800k27_29 : Covers policyPear800k27 29 30 := by
  refine ⟨[(165250,1,1),
    (101846,2,1),
    (64519,3,998),
    (46240,4,998),
    (36494,5,998),
    (31371,5,998),
    (28036,5,0),
    (23700,5,0),
    (18339,4,0),
    (10140,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem cPear800k27_31 : Covers policyPear800k27 31 32 := by
  refine ⟨[(201500,1,1),
    (120821,2,1),
    (88342,3,1),
    (62539,4,998),
    (50614,5,998),
    (45963,5,998),
    (41283,5,0),
    (36188,5,0),
    (30130,5,0),
    (23267,5,0),
    (14994,4,0),
    (6622,3,0),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partPear800k27_33_0 : entry policyPear800k27 33 35 254000 159578 2 1 = true := by decide +kernel

private theorem partPear800k27_33_1 : entry policyPear800k27 33 35 159578 123443 3 1 = true := by decide +kernel

private theorem partPear800k27_33_2 : entry policyPear800k27 33 35 123443 100792 4 1 = true := by decide +kernel

private theorem partPear800k27_33_3 : entry policyPear800k27 33 35 100792 80622 5 998 = true := by decide +kernel

private theorem partPear800k27_33_4 : entry policyPear800k27 33 35 80622 69903 5 0 = true := by decide +kernel

private theorem partPear800k27_33_5 : entry policyPear800k27 33 35 69903 60762 5 0 = true := by decide +kernel

private theorem partPear800k27_33_6 : entry policyPear800k27 33 35 60762 52877 5 0 = true := by decide +kernel

private theorem partPear800k27_33_7 : entry policyPear800k27 33 35 52877 45339 5 0 = true := by decide +kernel

private theorem partPear800k27_33_8 : entry policyPear800k27 33 35 45339 38173 5 0 = true := by decide +kernel

private theorem partPear800k27_33_9 : entry policyPear800k27 33 35 38173 30706 5 0 = true := by decide +kernel

private theorem partPear800k27_33_10 : entry policyPear800k27 33 35 30706 24356 4 0 = true := by decide +kernel

private theorem partPear800k27_33_11 : entry policyPear800k27 33 35 24356 15950 4 0 = true := by decide +kernel

private theorem partPear800k27_33_12 : entry policyPear800k27 33 35 15950 8401 3 0 = true := by decide +kernel

private theorem partPear800k27_33_13 : entry policyPear800k27 33 35 8401 1792 2 0 = true := by decide +kernel

private theorem partPear800k27_33_14 : entry policyPear800k27 33 35 1792 0 1 1 = true := by decide +kernel

theorem cPear800k27_33 : Covers policyPear800k27 33 35 :=
  ChainAt.cons partPear800k27_33_0 (ChainAt.cons partPear800k27_33_1 (ChainAt.cons partPear800k27_33_2 (ChainAt.cons partPear800k27_33_3 (ChainAt.cons partPear800k27_33_4 (ChainAt.cons partPear800k27_33_5 (ChainAt.cons partPear800k27_33_6 (ChainAt.cons partPear800k27_33_7 (ChainAt.cons partPear800k27_33_8 (ChainAt.cons partPear800k27_33_9 (ChainAt.cons partPear800k27_33_10 (ChainAt.cons partPear800k27_33_11 (ChainAt.cons partPear800k27_33_12 (ChainAt.cons partPear800k27_33_13 (ChainAt.endAt partPear800k27_33_14))))))))))))))

theorem tablePear800k27 : Table policyPear800k27 27 35 := by
  intro h hh hm
  by_cases h27 : h ≤ 28
  · exact ⟨_,_,by omega,h27,cPear800k27_27⟩
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cPear800k27_29⟩
  by_cases h31 : h ≤ 32
  · exact ⟨_,_,by omega,h31,cPear800k27_31⟩
  exact ⟨_,_,by omega,by omega,cPear800k27_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
