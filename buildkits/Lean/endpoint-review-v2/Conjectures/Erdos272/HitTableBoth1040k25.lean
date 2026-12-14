module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1040 through 1099 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1040k25 : Mid.Policy := ⟨1040, 1099, 8, 5, 7642, 97845, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1040k25 : WorstPoint.checkGains 25 57271 1040 60 = true := by decide +kernel

private theorem partBoth1040k25_25_0 : entry policyBoth1040k25 25 25 254000 192062 4 2 = true := by decide +kernel

private theorem partBoth1040k25_25_1 : entry policyBoth1040k25 25 25 192062 184271 5 2 = true := by decide +kernel

private theorem partBoth1040k25_25_2 : entry policyBoth1040k25 25 25 184271 181454 5 2 = true := by decide +kernel

private theorem partBoth1040k25_25_3 : entry policyBoth1040k25 25 25 181454 150245 5 4 = true := by decide +kernel

private theorem partBoth1040k25_25_4 : entry policyBoth1040k25 25 25 150245 146452 5 4 = true := by decide +kernel

private theorem partBoth1040k25_25_5 : entry policyBoth1040k25 25 25 146452 133734 5 9 = true := by decide +kernel

private theorem partBoth1040k25_25_6 : entry policyBoth1040k25 25 25 133734 126191 6 14 = true := by decide +kernel

private theorem partBoth1040k25_25_7 : entry policyBoth1040k25 25 25 126191 120404 6 32 = true := by decide +kernel

private theorem partBoth1040k25_25_8 : entry policyBoth1040k25 25 25 120404 115169 6 14 = true := by decide +kernel

private theorem partBoth1040k25_25_9 : entry policyBoth1040k25 25 25 115169 108405 6 21 = true := by decide +kernel

private theorem partBoth1040k25_25_10 : entry policyBoth1040k25 25 25 108405 103087 6 32 = true := by decide +kernel

private theorem partBoth1040k25_25_11 : entry policyBoth1040k25 25 25 103087 100677 6 32 = true := by decide +kernel

private theorem partBoth1040k25_25_12 : entry policyBoth1040k25 25 25 100677 99044 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_13 : entry policyBoth1040k25 25 25 99044 97116 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_14 : entry policyBoth1040k25 25 25 97116 94773 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_15 : entry policyBoth1040k25 25 25 94773 91810 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_16 : entry policyBoth1040k25 25 25 91810 88221 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_17 : entry policyBoth1040k25 25 25 88221 83776 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_18 : entry policyBoth1040k25 25 25 83776 78236 5 32 = true := by decide +kernel

private theorem partBoth1040k25_25_19 : entry policyBoth1040k25 25 25 78236 73460 5 21 = true := by decide +kernel

private theorem partBoth1040k25_25_20 : entry policyBoth1040k25 25 25 73460 66908 5 21 = true := by decide +kernel

private theorem partBoth1040k25_25_21 : entry policyBoth1040k25 25 25 66908 60533 5 14 = true := by decide +kernel

private theorem partBoth1040k25_25_22 : entry policyBoth1040k25 25 25 60533 52351 5 14 = true := by decide +kernel

private theorem partBoth1040k25_25_23 : entry policyBoth1040k25 25 25 52351 46849 5 6 = true := by decide +kernel

private theorem partBoth1040k25_25_24 : entry policyBoth1040k25 25 25 46849 40355 4 6 = true := by decide +kernel

private theorem partBoth1040k25_25_25 : entry policyBoth1040k25 25 25 40355 30454 4 6 = true := by decide +kernel

private theorem partBoth1040k25_25_26 : entry policyBoth1040k25 25 25 30454 27366 4 4 = true := by decide +kernel

private theorem partBoth1040k25_25_27 : entry policyBoth1040k25 25 25 27366 22709 4 4 = true := by decide +kernel

private theorem partBoth1040k25_25_28 : entry policyBoth1040k25 25 25 22709 15349 4 4 = true := by decide +kernel

private theorem partBoth1040k25_25_29 : entry policyBoth1040k25 25 25 15349 2573 3 4 = true := by decide +kernel

private theorem partBoth1040k25_25_30 : entry policyBoth1040k25 25 25 2573 0 1 2 = true := by decide +kernel

theorem cBoth1040k25_25 : Covers policyBoth1040k25 25 25 :=
  ChainAt.cons partBoth1040k25_25_0 (ChainAt.cons partBoth1040k25_25_1 (ChainAt.cons partBoth1040k25_25_2 (ChainAt.cons partBoth1040k25_25_3 (ChainAt.cons partBoth1040k25_25_4 (ChainAt.cons partBoth1040k25_25_5 (ChainAt.cons partBoth1040k25_25_6 (ChainAt.cons partBoth1040k25_25_7 (ChainAt.cons partBoth1040k25_25_8 (ChainAt.cons partBoth1040k25_25_9 (ChainAt.cons partBoth1040k25_25_10 (ChainAt.cons partBoth1040k25_25_11 (ChainAt.cons partBoth1040k25_25_12 (ChainAt.cons partBoth1040k25_25_13 (ChainAt.cons partBoth1040k25_25_14 (ChainAt.cons partBoth1040k25_25_15 (ChainAt.cons partBoth1040k25_25_16 (ChainAt.cons partBoth1040k25_25_17 (ChainAt.cons partBoth1040k25_25_18 (ChainAt.cons partBoth1040k25_25_19 (ChainAt.cons partBoth1040k25_25_20 (ChainAt.cons partBoth1040k25_25_21 (ChainAt.cons partBoth1040k25_25_22 (ChainAt.cons partBoth1040k25_25_23 (ChainAt.cons partBoth1040k25_25_24 (ChainAt.cons partBoth1040k25_25_25 (ChainAt.cons partBoth1040k25_25_26 (ChainAt.cons partBoth1040k25_25_27 (ChainAt.cons partBoth1040k25_25_28 (ChainAt.cons partBoth1040k25_25_29 (ChainAt.endAt partBoth1040k25_25_30))))))))))))))))))))))))))))))

theorem tableBoth1040k25 : Table policyBoth1040k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1040k25_25⟩

end Conjectures.Erdos272.ShortBound.HitCheck
