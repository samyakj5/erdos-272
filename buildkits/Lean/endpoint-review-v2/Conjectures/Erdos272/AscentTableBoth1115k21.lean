module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1115 through 1124 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1115k21 : Mid.Policy := ⟨1115, 1124, 7, 5, 9219, 96176, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1115k21 : WorstPoint.checkGains 21 50954 1115 10 = true := by decide +kernel

private theorem partBoth1115k21_21_0 : entry policyBoth1115k21 21 21 254000 157201 2 1 = true := by decide +kernel

private theorem partBoth1115k21_21_1 : entry policyBoth1115k21 21 21 157201 112341 3 1 = true := by decide +kernel

private theorem partBoth1115k21_21_2 : entry policyBoth1115k21 21 21 112341 82123 4 1 = true := by decide +kernel

private theorem partBoth1115k21_21_3 : entry policyBoth1115k21 21 21 82123 66643 4 1 = true := by decide +kernel

private theorem partBoth1115k21_21_4 : entry policyBoth1115k21 21 21 66643 56287 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_5 : entry policyBoth1115k21 21 21 56287 50043 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_6 : entry policyBoth1115k21 21 21 50043 46010 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_7 : entry policyBoth1115k21 21 21 46010 43444 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_8 : entry policyBoth1115k21 21 21 43444 41839 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_9 : entry policyBoth1115k21 21 21 41839 40704 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_10 : entry policyBoth1115k21 21 21 40704 39845 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_11 : entry policyBoth1115k21 21 21 39845 39316 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_12 : entry policyBoth1115k21 21 21 39316 38991 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_13 : entry policyBoth1115k21 21 21 38991 38783 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_14 : entry policyBoth1115k21 21 21 38783 38645 5 1 = true := by decide +kernel

private theorem partBoth1115k21_21_15 : entry policyBoth1115k21 21 21 38645 38504 5 0 = true := by decide +kernel

private theorem partBoth1115k21_21_16 : entry policyBoth1115k21 21 21 38504 38252 5 0 = true := by decide +kernel

private theorem partBoth1115k21_21_17 : entry policyBoth1115k21 21 21 38252 37660 5 0 = true := by decide +kernel

private theorem partBoth1115k21_21_18 : entry policyBoth1115k21 21 21 37660 36552 5 0 = true := by decide +kernel

private theorem partBoth1115k21_21_19 : entry policyBoth1115k21 21 21 36552 34513 5 0 = true := by decide +kernel

private theorem partBoth1115k21_21_20 : entry policyBoth1115k21 21 21 34513 30555 5 0 = true := by decide +kernel

private theorem partBoth1115k21_21_21 : entry policyBoth1115k21 21 21 30555 23770 4 0 = true := by decide +kernel

private theorem partBoth1115k21_21_22 : entry policyBoth1115k21 21 21 23770 8046 4 0 = true := by decide +kernel

private theorem partBoth1115k21_21_23 : entry policyBoth1115k21 21 21 8046 0 2 0 = true := by decide +kernel

theorem cBoth1115k21_21 : Covers policyBoth1115k21 21 21 :=
  ChainAt.cons partBoth1115k21_21_0 (ChainAt.cons partBoth1115k21_21_1 (ChainAt.cons partBoth1115k21_21_2 (ChainAt.cons partBoth1115k21_21_3 (ChainAt.cons partBoth1115k21_21_4 (ChainAt.cons partBoth1115k21_21_5 (ChainAt.cons partBoth1115k21_21_6 (ChainAt.cons partBoth1115k21_21_7 (ChainAt.cons partBoth1115k21_21_8 (ChainAt.cons partBoth1115k21_21_9 (ChainAt.cons partBoth1115k21_21_10 (ChainAt.cons partBoth1115k21_21_11 (ChainAt.cons partBoth1115k21_21_12 (ChainAt.cons partBoth1115k21_21_13 (ChainAt.cons partBoth1115k21_21_14 (ChainAt.cons partBoth1115k21_21_15 (ChainAt.cons partBoth1115k21_21_16 (ChainAt.cons partBoth1115k21_21_17 (ChainAt.cons partBoth1115k21_21_18 (ChainAt.cons partBoth1115k21_21_19 (ChainAt.cons partBoth1115k21_21_20 (ChainAt.cons partBoth1115k21_21_21 (ChainAt.cons partBoth1115k21_21_22 (ChainAt.endAt partBoth1115k21_21_23)))))))))))))))))))))))

theorem tableBoth1115k21 : Table policyBoth1115k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1115k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent
