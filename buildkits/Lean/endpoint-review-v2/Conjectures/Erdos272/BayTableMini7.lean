module

public import Conjectures.Erdos272.BayMiniTree

/-! A short witness of size 7 and an avoider of size at least 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Bay
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini7_0 : entry 7 7 23 254000 135810 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini7_1 : entry 7 7 23 135810 79989 1 2 739549 0 1000000 = true := by
  decide +kernel

private theorem partMini7_2 : entry 7 7 23 79989 58752 1 3 568147 0 1000000 = true := by
  decide +kernel

private theorem partMini7_3 : entry 7 7 23 58752 50911 1 4 487277 0 1000000 = true := by
  decide +kernel

private theorem partMini7_4 : entry 7 7 23 50911 47114 1 4 453770 0 1000000 = true := by
  decide +kernel

private theorem partMini7_6 : entry 7 7 23 47114 43552 1 4 436616 0 49572 = true := by
  decide +kernel

private theorem partMini7_7 : entry 7 7 23 43552 41614 2 4 419883 0 49572 = true := by
  decide +kernel

private theorem partMini7_8 : entry 7 7 23 41614 39270 2 4 410491 0 49572 = true := by
  decide +kernel

private theorem partMini7_9 : entry 7 7 23 39270 36499 2 4 398834 0 49572 = true := by
  decide +kernel

private theorem partMini7_10 : entry 7 7 23 36499 33260 2 4 384595 0 49572 = true := by
  decide +kernel

private theorem partMini7_11 : entry 7 7 23 33260 29906 2 4 367247 0 49572 = true := by
  decide +kernel

private theorem partMini7_12 : entry 7 7 23 29906 26601 2 4 348368 0 49572 = true := by
  decide +kernel

private theorem partMini7_13 : entry 7 7 23 26601 23566 2 4 328697 0 49572 = true := by
  decide +kernel

private theorem partMini7_14 : entry 7 7 23 23566 20512 2 4 309525 0 49572 = true := by
  decide +kernel

private theorem partMini7_15 : entry 7 7 23 20512 16190 2 4 288941 0 49572 = true := by
  decide +kernel

private theorem partMini7_16 : entry 7 7 23 16190 9904 2 5 256980 0 49572 = true := by
  decide +kernel

private theorem partMini7_17 : entry 7 7 23 9904 994 2 5 201538 0 49572 = true := by
  decide +kernel

private theorem partMini7_18 : entry 7 7 23 994 0 2 5 65556 0 49572 = true := by
  decide +kernel

private theorem chainMini7_13 : ChainAt 7 7 23 26601 0 49572 :=
  ChainAt.cons partMini7_13 (ChainAt.cons partMini7_14 (ChainAt.cons partMini7_15 (ChainAt.cons partMini7_16 (ChainAt.cons partMini7_17 (ChainAt.endAt partMini7_18)))))

private theorem partMini7_19 : entry 7 7 23 47114 41659 1 4 355007 49572 1000000 = true := by
  decide +kernel

private theorem partMini7_20 : entry 7 7 23 41659 39206 1 4 316552 49572 1000000 = true := by
  decide +kernel

private theorem partMini7_21 : entry 7 7 23 39206 35876 2 4 297302 49572 1000000 = true := by
  decide +kernel

private theorem partMini7_22 : entry 7 7 23 35876 30511 2 5 268446 49572 1000000 = true := by
  decide +kernel

private theorem partMini7_23 : entry 7 7 23 30511 21707 2 5 211313 49572 1000000 = true := by
  decide +kernel

private theorem chainMini7_24 : ChainAt 7 7 23 21707 49572 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 21707) < 49572)

private theorem chainMini7_5 : ChainAt 7 7 23 47114 0 1000000 :=
  ChainAt.split (mid:=49572) (ChainAt.cons partMini7_6 (ChainAt.cons partMini7_7 (ChainAt.cons partMini7_8 (ChainAt.cons partMini7_9 (ChainAt.cons partMini7_10 (ChainAt.cons partMini7_11 (ChainAt.cons partMini7_12 (chainMini7_13)))))))) (ChainAt.cons partMini7_19 (ChainAt.cons partMini7_20 (ChainAt.cons partMini7_21 (ChainAt.cons partMini7_22 (ChainAt.cons partMini7_23 (chainMini7_24))))))

theorem coverMini7 : Covers 7 7 23 :=
  ChainAt.cons partMini7_0 (ChainAt.cons partMini7_1 (ChainAt.cons partMini7_2 (ChainAt.cons partMini7_3 (ChainAt.cons partMini7_4 (chainMini7_5)))))

end Conjectures.Erdos272.ShortBound.Bay
