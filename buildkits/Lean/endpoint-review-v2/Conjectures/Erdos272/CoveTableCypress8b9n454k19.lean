module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 454 through 456 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress8b9n454k19 : Mid.Policy := ⟨454, 456, 19, 10, 14403, 93729, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress8b9n454k19_19_0 : entry policyCypress8b9n454k19 19 19 254000 89092 1 1 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_1 : entry policyCypress8b9n454k19 19 19 89092 56873 2 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_2 : entry policyCypress8b9n454k19 19 19 56873 47480 2 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_3 : entry policyCypress8b9n454k19 19 19 47480 38496 3 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_4 : entry policyCypress8b9n454k19 19 19 38496 34529 3 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_5 : entry policyCypress8b9n454k19 19 19 34529 31394 3 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_6 : entry policyCypress8b9n454k19 19 19 31394 30032 3 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_7 : entry policyCypress8b9n454k19 19 19 30032 28413 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_8 : entry policyCypress8b9n454k19 19 19 28413 26524 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_9 : entry policyCypress8b9n454k19 19 19 26524 25269 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_10 : entry policyCypress8b9n454k19 19 19 25269 23412 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_11 : entry policyCypress8b9n454k19 19 19 23412 22119 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_12 : entry policyCypress8b9n454k19 19 19 22119 21271 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_13 : entry policyCypress8b9n454k19 19 19 21271 19590 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_14 : entry policyCypress8b9n454k19 19 19 19590 18343 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_15 : entry policyCypress8b9n454k19 19 19 18343 17399 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_16 : entry policyCypress8b9n454k19 19 19 17399 16763 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_17 : entry policyCypress8b9n454k19 19 19 16763 16328 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_18 : entry policyCypress8b9n454k19 19 19 16328 15920 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_19 : entry policyCypress8b9n454k19 19 19 15920 15698 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_20 : entry policyCypress8b9n454k19 19 19 15698 15566 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_21 : entry policyCypress8b9n454k19 19 19 15566 15379 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_22 : entry policyCypress8b9n454k19 19 19 15379 15249 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_23 : entry policyCypress8b9n454k19 19 19 15249 15177 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_24 : entry policyCypress8b9n454k19 19 19 15177 15107 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_25 : entry policyCypress8b9n454k19 19 19 15107 14015 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_26 : entry policyCypress8b9n454k19 19 19 14015 13155 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_27 : entry policyCypress8b9n454k19 19 19 13155 12541 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_28 : entry policyCypress8b9n454k19 19 19 12541 10873 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_29 : entry policyCypress8b9n454k19 19 19 10873 9442 4 998 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_30 : entry policyCypress8b9n454k19 19 19 9442 7494 3 0 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_31 : entry policyCypress8b9n454k19 19 19 7494 1964 3 0 = true := by decide +kernel

private theorem partCypress8b9n454k19_19_32 : entry policyCypress8b9n454k19 19 19 1964 0 1 1 = true := by decide +kernel

theorem cCypress8b9n454k19_19 : Covers policyCypress8b9n454k19 19 19 :=
  ChainAt.cons partCypress8b9n454k19_19_0 (ChainAt.cons partCypress8b9n454k19_19_1 (ChainAt.cons partCypress8b9n454k19_19_2 (ChainAt.cons partCypress8b9n454k19_19_3 (ChainAt.cons partCypress8b9n454k19_19_4 (ChainAt.cons partCypress8b9n454k19_19_5 (ChainAt.cons partCypress8b9n454k19_19_6 (ChainAt.cons partCypress8b9n454k19_19_7 (ChainAt.cons partCypress8b9n454k19_19_8 (ChainAt.cons partCypress8b9n454k19_19_9 (ChainAt.cons partCypress8b9n454k19_19_10 (ChainAt.cons partCypress8b9n454k19_19_11 (ChainAt.cons partCypress8b9n454k19_19_12 (ChainAt.cons partCypress8b9n454k19_19_13 (ChainAt.cons partCypress8b9n454k19_19_14 (ChainAt.cons partCypress8b9n454k19_19_15 (ChainAt.cons partCypress8b9n454k19_19_16 (ChainAt.cons partCypress8b9n454k19_19_17 (ChainAt.cons partCypress8b9n454k19_19_18 (ChainAt.cons partCypress8b9n454k19_19_19 (ChainAt.cons partCypress8b9n454k19_19_20 (ChainAt.cons partCypress8b9n454k19_19_21 (ChainAt.cons partCypress8b9n454k19_19_22 (ChainAt.cons partCypress8b9n454k19_19_23 (ChainAt.cons partCypress8b9n454k19_19_24 (ChainAt.cons partCypress8b9n454k19_19_25 (ChainAt.cons partCypress8b9n454k19_19_26 (ChainAt.cons partCypress8b9n454k19_19_27 (ChainAt.cons partCypress8b9n454k19_19_28 (ChainAt.cons partCypress8b9n454k19_19_29 (ChainAt.cons partCypress8b9n454k19_19_30 (ChainAt.cons partCypress8b9n454k19_19_31 (ChainAt.endAt partCypress8b9n454k19_19_32))))))))))))))))))))))))))))))))

theorem tableCypress8b9n454k19 : Table policyCypress8b9n454k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress8b9n454k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
