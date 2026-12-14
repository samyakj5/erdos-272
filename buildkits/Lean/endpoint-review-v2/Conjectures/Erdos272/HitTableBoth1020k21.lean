module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1020 through 1036 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1020k21 : Mid.Policy := ⟨1020, 1036, 8, 5, 6976, 96704, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1020k21 : WorstPoint.checkGains 21 49560 1020 17 = true := by decide +kernel

private theorem partBoth1020k21_21_0 : entry policyBoth1020k21 21 21 254000 177050 2 1 = true := by decide +kernel

private theorem partBoth1020k21_21_1 : entry policyBoth1020k21 21 21 177050 128754 3 1 = true := by decide +kernel

private theorem partBoth1020k21_21_2 : entry policyBoth1020k21 21 21 128754 109774 4 1 = true := by decide +kernel

private theorem partBoth1020k21_21_3 : entry policyBoth1020k21 21 21 109774 85965 4 999 = true := by decide +kernel

private theorem partBoth1020k21_21_4 : entry policyBoth1020k21 21 21 85965 69742 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_5 : entry policyBoth1020k21 21 21 69742 61134 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_6 : entry policyBoth1020k21 21 21 61134 56077 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_7 : entry policyBoth1020k21 21 21 56077 53010 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_8 : entry policyBoth1020k21 21 21 53010 51076 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_9 : entry policyBoth1020k21 21 21 51076 49856 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_10 : entry policyBoth1020k21 21 21 49856 49007 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_11 : entry policyBoth1020k21 21 21 49007 48433 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_12 : entry policyBoth1020k21 21 21 48433 48096 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_13 : entry policyBoth1020k21 21 21 48096 47895 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_14 : entry policyBoth1020k21 21 21 47895 47790 5 999 = true := by decide +kernel

private theorem partBoth1020k21_21_15 : entry policyBoth1020k21 21 21 47790 47640 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_16 : entry policyBoth1020k21 21 21 47640 47383 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_17 : entry policyBoth1020k21 21 21 47383 46944 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_18 : entry policyBoth1020k21 21 21 46944 46160 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_19 : entry policyBoth1020k21 21 21 46160 44809 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_20 : entry policyBoth1020k21 21 21 44809 42324 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_21 : entry policyBoth1020k21 21 21 42324 37880 5 0 = true := by decide +kernel

private theorem partBoth1020k21_21_22 : entry policyBoth1020k21 21 21 37880 31234 4 0 = true := by decide +kernel

private theorem partBoth1020k21_21_23 : entry policyBoth1020k21 21 21 31234 17998 4 0 = true := by decide +kernel

private theorem partBoth1020k21_21_24 : entry policyBoth1020k21 21 21 17998 0 3 0 = true := by decide +kernel

theorem cBoth1020k21_21 : Covers policyBoth1020k21 21 21 :=
  ChainAt.cons partBoth1020k21_21_0 (ChainAt.cons partBoth1020k21_21_1 (ChainAt.cons partBoth1020k21_21_2 (ChainAt.cons partBoth1020k21_21_3 (ChainAt.cons partBoth1020k21_21_4 (ChainAt.cons partBoth1020k21_21_5 (ChainAt.cons partBoth1020k21_21_6 (ChainAt.cons partBoth1020k21_21_7 (ChainAt.cons partBoth1020k21_21_8 (ChainAt.cons partBoth1020k21_21_9 (ChainAt.cons partBoth1020k21_21_10 (ChainAt.cons partBoth1020k21_21_11 (ChainAt.cons partBoth1020k21_21_12 (ChainAt.cons partBoth1020k21_21_13 (ChainAt.cons partBoth1020k21_21_14 (ChainAt.cons partBoth1020k21_21_15 (ChainAt.cons partBoth1020k21_21_16 (ChainAt.cons partBoth1020k21_21_17 (ChainAt.cons partBoth1020k21_21_18 (ChainAt.cons partBoth1020k21_21_19 (ChainAt.cons partBoth1020k21_21_20 (ChainAt.cons partBoth1020k21_21_21 (ChainAt.cons partBoth1020k21_21_22 (ChainAt.cons partBoth1020k21_21_23 (ChainAt.endAt partBoth1020k21_21_24))))))))))))))))))))))))

theorem tableBoth1020k21 : Table policyBoth1020k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1020k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
