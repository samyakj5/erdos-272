module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove7b12n632k23 : Mid.Policy := ⟨632, 660, 23, 13, 11808, 90496, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove7b12n632k23_23_0 : entry policyMangrove7b12n632k23 23 23 254000 137353 1 1 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_1 : entry policyMangrove7b12n632k23 23 23 137353 94093 2 1 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_2 : entry policyMangrove7b12n632k23 23 23 94093 73120 2 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_3 : entry policyMangrove7b12n632k23 23 23 73120 53136 3 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_4 : entry policyMangrove7b12n632k23 23 23 53136 41092 4 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_5 : entry policyMangrove7b12n632k23 23 23 41092 35371 4 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_6 : entry policyMangrove7b12n632k23 23 23 35371 31997 4 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_7 : entry policyMangrove7b12n632k23 23 23 31997 29781 4 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_8 : entry policyMangrove7b12n632k23 23 23 29781 27171 5 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_9 : entry policyMangrove7b12n632k23 23 23 27171 25694 5 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_10 : entry policyMangrove7b12n632k23 23 23 25694 23631 5 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_11 : entry policyMangrove7b12n632k23 23 23 23631 21741 5 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_12 : entry policyMangrove7b12n632k23 23 23 21741 20535 5 998 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_13 : entry policyMangrove7b12n632k23 23 23 20535 19335 4 0 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_14 : entry policyMangrove7b12n632k23 23 23 19335 17213 4 0 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_15 : entry policyMangrove7b12n632k23 23 23 17213 13410 4 0 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_16 : entry policyMangrove7b12n632k23 23 23 13410 7546 3 0 = true := by decide +kernel

private theorem partMangrove7b12n632k23_23_17 : entry policyMangrove7b12n632k23 23 23 7546 0 2 0 = true := by decide +kernel

theorem cMangrove7b12n632k23_23 : Covers policyMangrove7b12n632k23 23 23 :=
  ChainAt.cons partMangrove7b12n632k23_23_0 (ChainAt.cons partMangrove7b12n632k23_23_1 (ChainAt.cons partMangrove7b12n632k23_23_2 (ChainAt.cons partMangrove7b12n632k23_23_3 (ChainAt.cons partMangrove7b12n632k23_23_4 (ChainAt.cons partMangrove7b12n632k23_23_5 (ChainAt.cons partMangrove7b12n632k23_23_6 (ChainAt.cons partMangrove7b12n632k23_23_7 (ChainAt.cons partMangrove7b12n632k23_23_8 (ChainAt.cons partMangrove7b12n632k23_23_9 (ChainAt.cons partMangrove7b12n632k23_23_10 (ChainAt.cons partMangrove7b12n632k23_23_11 (ChainAt.cons partMangrove7b12n632k23_23_12 (ChainAt.cons partMangrove7b12n632k23_23_13 (ChainAt.cons partMangrove7b12n632k23_23_14 (ChainAt.cons partMangrove7b12n632k23_23_15 (ChainAt.cons partMangrove7b12n632k23_23_16 (ChainAt.endAt partMangrove7b12n632k23_23_17)))))))))))))))))

theorem tableMangrove7b12n632k23 : Table policyMangrove7b12n632k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove7b12n632k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
