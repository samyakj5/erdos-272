module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1101 through 1103 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1101k21 : Mid.Policy := ⟨1101, 1103, 7, 5, 9296, 96405, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1101k21 : WorstPoint.checkGains 21 51110 1101 3 = true := by decide +kernel

private theorem partBoth1101k21_21_0 : entry policyBoth1101k21 21 21 254000 159418 2 1 = true := by decide +kernel

private theorem partBoth1101k21_21_1 : entry policyBoth1101k21 21 21 159418 113706 3 1 = true := by decide +kernel

private theorem partBoth1101k21_21_2 : entry policyBoth1101k21 21 21 113706 83428 4 1 = true := by decide +kernel

private theorem partBoth1101k21_21_3 : entry policyBoth1101k21 21 21 83428 68081 4 1 = true := by decide +kernel

private theorem partBoth1101k21_21_4 : entry policyBoth1101k21 21 21 68081 57573 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_5 : entry policyBoth1101k21 21 21 57573 51345 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_6 : entry policyBoth1101k21 21 21 51345 47358 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_7 : entry policyBoth1101k21 21 21 47358 44852 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_8 : entry policyBoth1101k21 21 21 44852 43328 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_9 : entry policyBoth1101k21 21 21 43328 42425 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_10 : entry policyBoth1101k21 21 21 42425 41663 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_11 : entry policyBoth1101k21 21 21 41663 41176 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_12 : entry policyBoth1101k21 21 21 41176 40778 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_13 : entry policyBoth1101k21 21 21 40778 40534 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_14 : entry policyBoth1101k21 21 21 40534 40383 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_15 : entry policyBoth1101k21 21 21 40383 40290 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_16 : entry policyBoth1101k21 21 21 40290 40226 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_17 : entry policyBoth1101k21 21 21 40226 40186 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_18 : entry policyBoth1101k21 21 21 40186 40166 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_19 : entry policyBoth1101k21 21 21 40166 40156 5 1 = true := by decide +kernel

private theorem partBoth1101k21_21_20 : entry policyBoth1101k21 21 21 40156 40150 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_21 : entry policyBoth1101k21 21 21 40150 40140 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_22 : entry policyBoth1101k21 21 21 40140 40122 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_23 : entry policyBoth1101k21 21 21 40122 40092 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_24 : entry policyBoth1101k21 21 21 40092 40039 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_25 : entry policyBoth1101k21 21 21 40039 39948 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_26 : entry policyBoth1101k21 21 21 39948 39771 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_27 : entry policyBoth1101k21 21 21 39771 39446 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_28 : entry policyBoth1101k21 21 21 39446 38850 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_29 : entry policyBoth1101k21 21 21 38850 37630 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_30 : entry policyBoth1101k21 21 21 37630 35399 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_31 : entry policyBoth1101k21 21 21 35399 31140 5 0 = true := by decide +kernel

private theorem partBoth1101k21_21_32 : entry policyBoth1101k21 21 21 31140 23997 4 0 = true := by decide +kernel

private theorem partBoth1101k21_21_33 : entry policyBoth1101k21 21 21 23997 7676 4 0 = true := by decide +kernel

private theorem partBoth1101k21_21_34 : entry policyBoth1101k21 21 21 7676 0 2 0 = true := by decide +kernel

theorem cBoth1101k21_21 : Covers policyBoth1101k21 21 21 :=
  ChainAt.cons partBoth1101k21_21_0 (ChainAt.cons partBoth1101k21_21_1 (ChainAt.cons partBoth1101k21_21_2 (ChainAt.cons partBoth1101k21_21_3 (ChainAt.cons partBoth1101k21_21_4 (ChainAt.cons partBoth1101k21_21_5 (ChainAt.cons partBoth1101k21_21_6 (ChainAt.cons partBoth1101k21_21_7 (ChainAt.cons partBoth1101k21_21_8 (ChainAt.cons partBoth1101k21_21_9 (ChainAt.cons partBoth1101k21_21_10 (ChainAt.cons partBoth1101k21_21_11 (ChainAt.cons partBoth1101k21_21_12 (ChainAt.cons partBoth1101k21_21_13 (ChainAt.cons partBoth1101k21_21_14 (ChainAt.cons partBoth1101k21_21_15 (ChainAt.cons partBoth1101k21_21_16 (ChainAt.cons partBoth1101k21_21_17 (ChainAt.cons partBoth1101k21_21_18 (ChainAt.cons partBoth1101k21_21_19 (ChainAt.cons partBoth1101k21_21_20 (ChainAt.cons partBoth1101k21_21_21 (ChainAt.cons partBoth1101k21_21_22 (ChainAt.cons partBoth1101k21_21_23 (ChainAt.cons partBoth1101k21_21_24 (ChainAt.cons partBoth1101k21_21_25 (ChainAt.cons partBoth1101k21_21_26 (ChainAt.cons partBoth1101k21_21_27 (ChainAt.cons partBoth1101k21_21_28 (ChainAt.cons partBoth1101k21_21_29 (ChainAt.cons partBoth1101k21_21_30 (ChainAt.cons partBoth1101k21_21_31 (ChainAt.cons partBoth1101k21_21_32 (ChainAt.cons partBoth1101k21_21_33 (ChainAt.endAt partBoth1101k21_21_34))))))))))))))))))))))))))))))))))

theorem tableBoth1101k21 : Table policyBoth1101k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1101k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent
