module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1006 through 1010 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1006k21 : Mid.Policy := ⟨1006, 1010, 8, 5, 7042, 96863, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1006k21 : WorstPoint.checkGains 21 49087 1006 5 = true := by decide +kernel

private theorem partBoth1006k21_21_0 : entry policyBoth1006k21 21 21 254000 179845 2 1 = true := by decide +kernel

private theorem partBoth1006k21_21_1 : entry policyBoth1006k21 21 21 179845 130132 3 1 = true := by decide +kernel

private theorem partBoth1006k21_21_2 : entry policyBoth1006k21 21 21 130132 110662 4 1 = true := by decide +kernel

private theorem partBoth1006k21_21_3 : entry policyBoth1006k21 21 21 110662 93624 4 1 = true := by decide +kernel

private theorem partBoth1006k21_21_4 : entry policyBoth1006k21 21 21 93624 74279 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_5 : entry policyBoth1006k21 21 21 74279 64428 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_6 : entry policyBoth1006k21 21 21 64428 58710 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_7 : entry policyBoth1006k21 21 21 58710 55425 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_8 : entry policyBoth1006k21 21 21 55425 53326 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_9 : entry policyBoth1006k21 21 21 53326 52139 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_10 : entry policyBoth1006k21 21 21 52139 51419 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_11 : entry policyBoth1006k21 21 21 51419 50876 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_12 : entry policyBoth1006k21 21 21 50876 50556 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_13 : entry policyBoth1006k21 21 21 50556 50260 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_14 : entry policyBoth1006k21 21 21 50260 50102 5 999 = true := by decide +kernel

private theorem partBoth1006k21_21_15 : entry policyBoth1006k21 21 21 50102 49996 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_16 : entry policyBoth1006k21 21 21 49996 49808 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_17 : entry policyBoth1006k21 21 21 49808 49490 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_18 : entry policyBoth1006k21 21 21 49490 48957 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_19 : entry policyBoth1006k21 21 21 48957 48055 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_20 : entry policyBoth1006k21 21 21 48055 46535 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_21 : entry policyBoth1006k21 21 21 46535 43834 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_22 : entry policyBoth1006k21 21 21 43834 39065 5 0 = true := by decide +kernel

private theorem partBoth1006k21_21_23 : entry policyBoth1006k21 21 21 39065 31967 4 0 = true := by decide +kernel

private theorem partBoth1006k21_21_24 : entry policyBoth1006k21 21 21 31967 18148 4 0 = true := by decide +kernel

private theorem partBoth1006k21_21_25 : entry policyBoth1006k21 21 21 18148 0 3 0 = true := by decide +kernel

theorem cBoth1006k21_21 : Covers policyBoth1006k21 21 21 :=
  ChainAt.cons partBoth1006k21_21_0 (ChainAt.cons partBoth1006k21_21_1 (ChainAt.cons partBoth1006k21_21_2 (ChainAt.cons partBoth1006k21_21_3 (ChainAt.cons partBoth1006k21_21_4 (ChainAt.cons partBoth1006k21_21_5 (ChainAt.cons partBoth1006k21_21_6 (ChainAt.cons partBoth1006k21_21_7 (ChainAt.cons partBoth1006k21_21_8 (ChainAt.cons partBoth1006k21_21_9 (ChainAt.cons partBoth1006k21_21_10 (ChainAt.cons partBoth1006k21_21_11 (ChainAt.cons partBoth1006k21_21_12 (ChainAt.cons partBoth1006k21_21_13 (ChainAt.cons partBoth1006k21_21_14 (ChainAt.cons partBoth1006k21_21_15 (ChainAt.cons partBoth1006k21_21_16 (ChainAt.cons partBoth1006k21_21_17 (ChainAt.cons partBoth1006k21_21_18 (ChainAt.cons partBoth1006k21_21_19 (ChainAt.cons partBoth1006k21_21_20 (ChainAt.cons partBoth1006k21_21_21 (ChainAt.cons partBoth1006k21_21_22 (ChainAt.cons partBoth1006k21_21_23 (ChainAt.cons partBoth1006k21_21_24 (ChainAt.endAt partBoth1006k21_21_25)))))))))))))))))))))))))

theorem tableBoth1006k21 : Table policyBoth1006k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1006k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
