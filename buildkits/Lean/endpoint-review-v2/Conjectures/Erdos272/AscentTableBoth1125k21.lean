module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1125 through 1140 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1125k21 : Mid.Policy := ⟨1125, 1140, 7, 5, 9156, 96058, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1125k21 : WorstPoint.checkGains 21 51068 1125 16 = true := by decide +kernel

private theorem partBoth1125k21_21_0 : entry policyBoth1125k21 21 21 254000 155609 2 1 = true := by decide +kernel

private theorem partBoth1125k21_21_1 : entry policyBoth1125k21 21 21 155609 111201 3 1 = true := by decide +kernel

private theorem partBoth1125k21_21_2 : entry policyBoth1125k21 21 21 111201 80970 4 1 = true := by decide +kernel

private theorem partBoth1125k21_21_3 : entry policyBoth1125k21 21 21 80970 65486 4 1 = true := by decide +kernel

private theorem partBoth1125k21_21_4 : entry policyBoth1125k21 21 21 65486 55187 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_5 : entry policyBoth1125k21 21 21 55187 48893 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_6 : entry policyBoth1125k21 21 21 48893 44787 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_7 : entry policyBoth1125k21 21 21 44787 42059 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_8 : entry policyBoth1125k21 21 21 42059 40429 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_9 : entry policyBoth1125k21 21 21 40429 39227 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_10 : entry policyBoth1125k21 21 21 39227 38394 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_11 : entry policyBoth1125k21 21 21 38394 37839 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_12 : entry policyBoth1125k21 21 21 37839 37344 5 1 = true := by decide +kernel

private theorem partBoth1125k21_21_13 : entry policyBoth1125k21 21 21 37344 36675 5 0 = true := by decide +kernel

private theorem partBoth1125k21_21_14 : entry policyBoth1125k21 21 21 36675 35439 5 0 = true := by decide +kernel

private theorem partBoth1125k21_21_15 : entry policyBoth1125k21 21 21 35439 32966 5 0 = true := by decide +kernel

private theorem partBoth1125k21_21_16 : entry policyBoth1125k21 21 21 32966 28138 5 0 = true := by decide +kernel

private theorem partBoth1125k21_21_17 : entry policyBoth1125k21 21 21 28138 19269 4 0 = true := by decide +kernel

private theorem partBoth1125k21_21_18 : entry policyBoth1125k21 21 21 19269 4206 3 0 = true := by decide +kernel

private theorem partBoth1125k21_21_19 : entry policyBoth1125k21 21 21 4206 0 1 1 = true := by decide +kernel

theorem cBoth1125k21_21 : Covers policyBoth1125k21 21 21 :=
  ChainAt.cons partBoth1125k21_21_0 (ChainAt.cons partBoth1125k21_21_1 (ChainAt.cons partBoth1125k21_21_2 (ChainAt.cons partBoth1125k21_21_3 (ChainAt.cons partBoth1125k21_21_4 (ChainAt.cons partBoth1125k21_21_5 (ChainAt.cons partBoth1125k21_21_6 (ChainAt.cons partBoth1125k21_21_7 (ChainAt.cons partBoth1125k21_21_8 (ChainAt.cons partBoth1125k21_21_9 (ChainAt.cons partBoth1125k21_21_10 (ChainAt.cons partBoth1125k21_21_11 (ChainAt.cons partBoth1125k21_21_12 (ChainAt.cons partBoth1125k21_21_13 (ChainAt.cons partBoth1125k21_21_14 (ChainAt.cons partBoth1125k21_21_15 (ChainAt.cons partBoth1125k21_21_16 (ChainAt.cons partBoth1125k21_21_17 (ChainAt.cons partBoth1125k21_21_18 (ChainAt.endAt partBoth1125k21_21_19)))))))))))))))))))

theorem tableBoth1125k21 : Table policyBoth1125k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1125k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent
