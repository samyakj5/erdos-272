module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1011 through 1019 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1011k21 : Mid.Policy := ⟨1011, 1019, 8, 5, 7013, 96978, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1011k21 : WorstPoint.checkGains 21 49950 1011 9 = true := by decide +kernel

private theorem partBoth1011k21_21_0 : entry policyBoth1011k21 21 21 254000 178666 2 1 = true := by decide +kernel

private theorem partBoth1011k21_21_1 : entry policyBoth1011k21 21 21 178666 128996 3 1 = true := by decide +kernel

private theorem partBoth1011k21_21_2 : entry policyBoth1011k21 21 21 128996 109528 4 1 = true := by decide +kernel

private theorem partBoth1011k21_21_3 : entry policyBoth1011k21 21 21 109528 86005 4 999 = true := by decide +kernel

private theorem partBoth1011k21_21_4 : entry policyBoth1011k21 21 21 86005 69837 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_5 : entry policyBoth1011k21 21 21 69837 61256 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_6 : entry policyBoth1011k21 21 21 61256 56347 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_7 : entry policyBoth1011k21 21 21 56347 53432 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_8 : entry policyBoth1011k21 21 21 53432 51562 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_9 : entry policyBoth1011k21 21 21 51562 50425 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_10 : entry policyBoth1011k21 21 21 50425 49637 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_11 : entry policyBoth1011k21 21 21 49637 49075 5 999 = true := by decide +kernel

private theorem partBoth1011k21_21_12 : entry policyBoth1011k21 21 21 49075 48492 5 0 = true := by decide +kernel

private theorem partBoth1011k21_21_13 : entry policyBoth1011k21 21 21 48492 47496 5 0 = true := by decide +kernel

private theorem partBoth1011k21_21_14 : entry policyBoth1011k21 21 21 47496 45814 5 0 = true := by decide +kernel

private theorem partBoth1011k21_21_15 : entry policyBoth1011k21 21 21 45814 42824 5 0 = true := by decide +kernel

private theorem partBoth1011k21_21_16 : entry policyBoth1011k21 21 21 42824 37493 5 0 = true := by decide +kernel

private theorem partBoth1011k21_21_17 : entry policyBoth1011k21 21 21 37493 29244 4 0 = true := by decide +kernel

private theorem partBoth1011k21_21_18 : entry policyBoth1011k21 21 21 29244 12920 4 0 = true := by decide +kernel

private theorem partBoth1011k21_21_19 : entry policyBoth1011k21 21 21 12920 0 2 0 = true := by decide +kernel

theorem cBoth1011k21_21 : Covers policyBoth1011k21 21 21 :=
  ChainAt.cons partBoth1011k21_21_0 (ChainAt.cons partBoth1011k21_21_1 (ChainAt.cons partBoth1011k21_21_2 (ChainAt.cons partBoth1011k21_21_3 (ChainAt.cons partBoth1011k21_21_4 (ChainAt.cons partBoth1011k21_21_5 (ChainAt.cons partBoth1011k21_21_6 (ChainAt.cons partBoth1011k21_21_7 (ChainAt.cons partBoth1011k21_21_8 (ChainAt.cons partBoth1011k21_21_9 (ChainAt.cons partBoth1011k21_21_10 (ChainAt.cons partBoth1011k21_21_11 (ChainAt.cons partBoth1011k21_21_12 (ChainAt.cons partBoth1011k21_21_13 (ChainAt.cons partBoth1011k21_21_14 (ChainAt.cons partBoth1011k21_21_15 (ChainAt.cons partBoth1011k21_21_16 (ChainAt.cons partBoth1011k21_21_17 (ChainAt.cons partBoth1011k21_21_18 (ChainAt.endAt partBoth1011k21_21_19)))))))))))))))))))

theorem tableBoth1011k21 : Table policyBoth1011k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1011k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
