module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b21n632k34 : Mid.Policy := ⟨632, 689, 34, 22, 14361, 90064, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b21n632k34_34_0 : entry policyMangrove6b21n632k34 34 34 254000 177936 3 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_1 : entry policyMangrove6b21n632k34 34 34 177936 151614 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_2 : entry policyMangrove6b21n632k34 34 34 151614 130592 5 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_3 : entry policyMangrove6b21n632k34 34 34 130592 119270 5 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_4 : entry policyMangrove6b21n632k34 34 34 119270 103253 5 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_5 : entry policyMangrove6b21n632k34 34 34 103253 90396 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_6 : entry policyMangrove6b21n632k34 34 34 90396 79967 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_7 : entry policyMangrove6b21n632k34 34 34 79967 71351 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_8 : entry policyMangrove6b21n632k34 34 34 71351 61459 5 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_9 : entry policyMangrove6b21n632k34 34 34 61459 52955 5 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_10 : entry policyMangrove6b21n632k34 34 34 52955 47431 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_11 : entry policyMangrove6b21n632k34 34 34 47431 41911 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_12 : entry policyMangrove6b21n632k34 34 34 41911 36930 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_13 : entry policyMangrove6b21n632k34 34 34 36930 30874 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_14 : entry policyMangrove6b21n632k34 34 34 30874 24100 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_15 : entry policyMangrove6b21n632k34 34 34 24100 17009 4 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_16 : entry policyMangrove6b21n632k34 34 34 17009 9526 3 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_17 : entry policyMangrove6b21n632k34 34 34 9526 4390 2 0 = true := by decide +kernel

private theorem partMangrove6b21n632k34_34_18 : entry policyMangrove6b21n632k34 34 34 4390 0 2 0 = true := by decide +kernel

theorem cMangrove6b21n632k34_34 : Covers policyMangrove6b21n632k34 34 34 :=
  ChainAt.cons partMangrove6b21n632k34_34_0 (ChainAt.cons partMangrove6b21n632k34_34_1 (ChainAt.cons partMangrove6b21n632k34_34_2 (ChainAt.cons partMangrove6b21n632k34_34_3 (ChainAt.cons partMangrove6b21n632k34_34_4 (ChainAt.cons partMangrove6b21n632k34_34_5 (ChainAt.cons partMangrove6b21n632k34_34_6 (ChainAt.cons partMangrove6b21n632k34_34_7 (ChainAt.cons partMangrove6b21n632k34_34_8 (ChainAt.cons partMangrove6b21n632k34_34_9 (ChainAt.cons partMangrove6b21n632k34_34_10 (ChainAt.cons partMangrove6b21n632k34_34_11 (ChainAt.cons partMangrove6b21n632k34_34_12 (ChainAt.cons partMangrove6b21n632k34_34_13 (ChainAt.cons partMangrove6b21n632k34_34_14 (ChainAt.cons partMangrove6b21n632k34_34_15 (ChainAt.cons partMangrove6b21n632k34_34_16 (ChainAt.cons partMangrove6b21n632k34_34_17 (ChainAt.endAt partMangrove6b21n632k34_34_18))))))))))))))))))

theorem tableMangrove6b21n632k34 : Table policyMangrove6b21n632k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b21n632k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
