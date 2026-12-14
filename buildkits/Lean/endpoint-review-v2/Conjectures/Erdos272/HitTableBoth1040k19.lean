module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1040 through 1099 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1040k19 : Mid.Policy := ⟨1040, 1099, 8, 5, 6520, 95135, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1040k19 : WorstPoint.checkGains 19 45359 1040 60 = true := by decide +kernel

private theorem partBoth1040k19_19_0 : entry policyBoth1040k19 19 19 254000 245250 1 1 = true := by decide +kernel

private theorem partBoth1040k19_19_1 : entry policyBoth1040k19 19 19 245250 140920 2 1 = true := by decide +kernel

private theorem partBoth1040k19_19_2 : entry policyBoth1040k19 19 19 140920 110693 3 1 = true := by decide +kernel

private theorem partBoth1040k19_19_3 : entry policyBoth1040k19 19 19 110693 92937 3 1 = true := by decide +kernel

private theorem partBoth1040k19_19_4 : entry policyBoth1040k19 19 19 92937 68756 4 999 = true := by decide +kernel

private theorem partBoth1040k19_19_5 : entry policyBoth1040k19 19 19 68756 56649 4 999 = true := by decide +kernel

private theorem partBoth1040k19_19_6 : entry policyBoth1040k19 19 19 56649 49680 4 999 = true := by decide +kernel

private theorem partBoth1040k19_19_7 : entry policyBoth1040k19 19 19 49680 42504 5 999 = true := by decide +kernel

private theorem partBoth1040k19_19_8 : entry policyBoth1040k19 19 19 42504 36888 5 999 = true := by decide +kernel

private theorem partBoth1040k19_19_9 : entry policyBoth1040k19 19 19 36888 32416 5 999 = true := by decide +kernel

private theorem partBoth1040k19_19_10 : entry policyBoth1040k19 19 19 32416 28689 5 999 = true := by decide +kernel

private theorem partBoth1040k19_19_11 : entry policyBoth1040k19 19 19 28689 25356 5 999 = true := by decide +kernel

private theorem partBoth1040k19_19_12 : entry policyBoth1040k19 19 19 25356 21699 5 999 = true := by decide +kernel

private theorem partBoth1040k19_19_13 : entry policyBoth1040k19 19 19 21699 15130 4 0 = true := by decide +kernel

private theorem partBoth1040k19_19_14 : entry policyBoth1040k19 19 19 15130 360 3 0 = true := by decide +kernel

private theorem partBoth1040k19_19_15 : entry policyBoth1040k19 19 19 360 0 1 1 = true := by decide +kernel

theorem cBoth1040k19_19 : Covers policyBoth1040k19 19 19 :=
  ChainAt.cons partBoth1040k19_19_0 (ChainAt.cons partBoth1040k19_19_1 (ChainAt.cons partBoth1040k19_19_2 (ChainAt.cons partBoth1040k19_19_3 (ChainAt.cons partBoth1040k19_19_4 (ChainAt.cons partBoth1040k19_19_5 (ChainAt.cons partBoth1040k19_19_6 (ChainAt.cons partBoth1040k19_19_7 (ChainAt.cons partBoth1040k19_19_8 (ChainAt.cons partBoth1040k19_19_9 (ChainAt.cons partBoth1040k19_19_10 (ChainAt.cons partBoth1040k19_19_11 (ChainAt.cons partBoth1040k19_19_12 (ChainAt.cons partBoth1040k19_19_13 (ChainAt.cons partBoth1040k19_19_14 (ChainAt.endAt partBoth1040k19_19_15)))))))))))))))

theorem tableBoth1040k19 : Table policyBoth1040k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1040k19_19⟩

end Conjectures.Erdos272.ShortBound.HitCheck
