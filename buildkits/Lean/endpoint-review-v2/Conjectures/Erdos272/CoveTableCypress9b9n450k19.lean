module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 453 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n450k19 : Mid.Policy := ⟨450, 453, 19, 10, 14570, 94677, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress9b9n450k19_19_0 : entry policyCypress9b9n450k19 19 19 254000 89769 1 1 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_1 : entry policyCypress9b9n450k19 19 19 89769 57260 2 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_2 : entry policyCypress9b9n450k19 19 19 57260 47815 2 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_3 : entry policyCypress9b9n450k19 19 19 47815 38797 3 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_4 : entry policyCypress9b9n450k19 19 19 38797 34723 3 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_5 : entry policyCypress9b9n450k19 19 19 34723 31512 3 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_6 : entry policyCypress9b9n450k19 19 19 31512 30142 3 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_7 : entry policyCypress9b9n450k19 19 19 30142 28598 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_8 : entry policyCypress9b9n450k19 19 19 28598 26716 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_9 : entry policyCypress9b9n450k19 19 19 26716 25458 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_10 : entry policyCypress9b9n450k19 19 19 25458 23593 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_11 : entry policyCypress9b9n450k19 19 19 23593 22301 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_12 : entry policyCypress9b9n450k19 19 19 22301 21435 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_13 : entry policyCypress9b9n450k19 19 19 21435 19712 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_14 : entry policyCypress9b9n450k19 19 19 19712 18469 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_15 : entry policyCypress9b9n450k19 19 19 18469 17508 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_16 : entry policyCypress9b9n450k19 19 19 17508 16847 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_17 : entry policyCypress9b9n450k19 19 19 16847 16446 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_18 : entry policyCypress9b9n450k19 19 19 16446 16051 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_19 : entry policyCypress9b9n450k19 19 19 16051 15812 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_20 : entry policyCypress9b9n450k19 19 19 15812 15679 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_21 : entry policyCypress9b9n450k19 19 19 15679 15576 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_22 : entry policyCypress9b9n450k19 19 19 15576 15415 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_23 : entry policyCypress9b9n450k19 19 19 15415 15301 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_24 : entry policyCypress9b9n450k19 19 19 15301 15215 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_25 : entry policyCypress9b9n450k19 19 19 15215 15156 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_26 : entry policyCypress9b9n450k19 19 19 15156 14074 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_27 : entry policyCypress9b9n450k19 19 19 14074 13225 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_28 : entry policyCypress9b9n450k19 19 19 13225 12622 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_29 : entry policyCypress9b9n450k19 19 19 12622 10927 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_30 : entry policyCypress9b9n450k19 19 19 10927 9467 4 998 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_31 : entry policyCypress9b9n450k19 19 19 9467 7014 3 0 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_32 : entry policyCypress9b9n450k19 19 19 7014 64 3 0 = true := by decide +kernel

private theorem partCypress9b9n450k19_19_33 : entry policyCypress9b9n450k19 19 19 64 0 1 1 = true := by decide +kernel

theorem cCypress9b9n450k19_19 : Covers policyCypress9b9n450k19 19 19 :=
  ChainAt.cons partCypress9b9n450k19_19_0 (ChainAt.cons partCypress9b9n450k19_19_1 (ChainAt.cons partCypress9b9n450k19_19_2 (ChainAt.cons partCypress9b9n450k19_19_3 (ChainAt.cons partCypress9b9n450k19_19_4 (ChainAt.cons partCypress9b9n450k19_19_5 (ChainAt.cons partCypress9b9n450k19_19_6 (ChainAt.cons partCypress9b9n450k19_19_7 (ChainAt.cons partCypress9b9n450k19_19_8 (ChainAt.cons partCypress9b9n450k19_19_9 (ChainAt.cons partCypress9b9n450k19_19_10 (ChainAt.cons partCypress9b9n450k19_19_11 (ChainAt.cons partCypress9b9n450k19_19_12 (ChainAt.cons partCypress9b9n450k19_19_13 (ChainAt.cons partCypress9b9n450k19_19_14 (ChainAt.cons partCypress9b9n450k19_19_15 (ChainAt.cons partCypress9b9n450k19_19_16 (ChainAt.cons partCypress9b9n450k19_19_17 (ChainAt.cons partCypress9b9n450k19_19_18 (ChainAt.cons partCypress9b9n450k19_19_19 (ChainAt.cons partCypress9b9n450k19_19_20 (ChainAt.cons partCypress9b9n450k19_19_21 (ChainAt.cons partCypress9b9n450k19_19_22 (ChainAt.cons partCypress9b9n450k19_19_23 (ChainAt.cons partCypress9b9n450k19_19_24 (ChainAt.cons partCypress9b9n450k19_19_25 (ChainAt.cons partCypress9b9n450k19_19_26 (ChainAt.cons partCypress9b9n450k19_19_27 (ChainAt.cons partCypress9b9n450k19_19_28 (ChainAt.cons partCypress9b9n450k19_19_29 (ChainAt.cons partCypress9b9n450k19_19_30 (ChainAt.cons partCypress9b9n450k19_19_31 (ChainAt.cons partCypress9b9n450k19_19_32 (ChainAt.endAt partCypress9b9n450k19_19_33)))))))))))))))))))))))))))))))))

theorem tableCypress9b9n450k19 : Table policyCypress9b9n450k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n450k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
