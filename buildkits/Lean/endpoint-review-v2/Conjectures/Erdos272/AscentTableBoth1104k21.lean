module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1104 through 1106 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1104k21 : Mid.Policy := ⟨1104, 1106, 7, 5, 9275, 96355, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1104k21 : WorstPoint.checkGains 21 51011 1104 3 = true := by decide +kernel

private theorem partBoth1104k21_21_0 : entry policyBoth1104k21 21 21 254000 158938 2 1 = true := by decide +kernel

private theorem partBoth1104k21_21_1 : entry policyBoth1104k21 21 21 158938 113157 3 1 = true := by decide +kernel

private theorem partBoth1104k21_21_2 : entry policyBoth1104k21 21 21 113157 82715 4 1 = true := by decide +kernel

private theorem partBoth1104k21_21_3 : entry policyBoth1104k21 21 21 82715 67540 4 1 = true := by decide +kernel

private theorem partBoth1104k21_21_4 : entry policyBoth1104k21 21 21 67540 57162 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_5 : entry policyBoth1104k21 21 21 57162 50960 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_6 : entry policyBoth1104k21 21 21 50960 47004 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_7 : entry policyBoth1104k21 21 21 47004 44505 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_8 : entry policyBoth1104k21 21 21 44505 42994 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_9 : entry policyBoth1104k21 21 21 42994 41913 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_10 : entry policyBoth1104k21 21 21 41913 41214 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_11 : entry policyBoth1104k21 21 21 41214 40665 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_12 : entry policyBoth1104k21 21 21 40665 40321 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_13 : entry policyBoth1104k21 21 21 40321 40114 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_14 : entry policyBoth1104k21 21 21 40114 39977 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_15 : entry policyBoth1104k21 21 21 39977 39898 5 1 = true := by decide +kernel

private theorem partBoth1104k21_21_16 : entry policyBoth1104k21 21 21 39898 39853 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_17 : entry policyBoth1104k21 21 21 39853 39761 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_18 : entry policyBoth1104k21 21 21 39761 39596 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_19 : entry policyBoth1104k21 21 21 39596 39295 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_20 : entry policyBoth1104k21 21 21 39295 38744 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_21 : entry policyBoth1104k21 21 21 38744 37604 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_22 : entry policyBoth1104k21 21 21 37604 35511 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_23 : entry policyBoth1104k21 21 21 35511 31509 5 0 = true := by decide +kernel

private theorem partBoth1104k21_21_24 : entry policyBoth1104k21 21 21 31509 25027 4 0 = true := by decide +kernel

private theorem partBoth1104k21_21_25 : entry policyBoth1104k21 21 21 25027 10430 4 0 = true := by decide +kernel

private theorem partBoth1104k21_21_26 : entry policyBoth1104k21 21 21 10430 0 2 0 = true := by decide +kernel

theorem cBoth1104k21_21 : Covers policyBoth1104k21 21 21 :=
  ChainAt.cons partBoth1104k21_21_0 (ChainAt.cons partBoth1104k21_21_1 (ChainAt.cons partBoth1104k21_21_2 (ChainAt.cons partBoth1104k21_21_3 (ChainAt.cons partBoth1104k21_21_4 (ChainAt.cons partBoth1104k21_21_5 (ChainAt.cons partBoth1104k21_21_6 (ChainAt.cons partBoth1104k21_21_7 (ChainAt.cons partBoth1104k21_21_8 (ChainAt.cons partBoth1104k21_21_9 (ChainAt.cons partBoth1104k21_21_10 (ChainAt.cons partBoth1104k21_21_11 (ChainAt.cons partBoth1104k21_21_12 (ChainAt.cons partBoth1104k21_21_13 (ChainAt.cons partBoth1104k21_21_14 (ChainAt.cons partBoth1104k21_21_15 (ChainAt.cons partBoth1104k21_21_16 (ChainAt.cons partBoth1104k21_21_17 (ChainAt.cons partBoth1104k21_21_18 (ChainAt.cons partBoth1104k21_21_19 (ChainAt.cons partBoth1104k21_21_20 (ChainAt.cons partBoth1104k21_21_21 (ChainAt.cons partBoth1104k21_21_22 (ChainAt.cons partBoth1104k21_21_23 (ChainAt.cons partBoth1104k21_21_24 (ChainAt.cons partBoth1104k21_21_25 (ChainAt.endAt partBoth1104k21_21_26))))))))))))))))))))))))))

theorem tableBoth1104k21 : Table policyBoth1104k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1104k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent
