module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 40 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 64000
set_option maxHeartbeats 150000000


private theorem part_0 : entry 320 339 43 8 8 40 969980 1151203 115287 254000 157599 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 43 8 8 40 969980 1151203 115287 157599 112509 0 4 797309 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 43 8 8 40 969980 1151203 115287 112509 96460 0 5 674182 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 43 8 8 40 969980 1151203 115287 96460 91523 0 6 624495 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 43 8 8 40 969980 1151203 115287 91523 90275 0 6 608390 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 43 8 8 40 969980 1151203 115287 90275 87229 0 6 604250 0 100344 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 43 8 8 40 969980 1151203 115287 87229 79559 2 8 594026 0 50172 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 43 8 8 40 969980 1151203 115287 79559 72306 2 8 567459 0 50172 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 43 8 8 40 969980 1151203 115287 72306 0 2 8 541130 0 50172 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 79559 0 50172 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem part_11 : entry 320 339 43 8 8 40 969980 1151203 115287 87229 84700 0 7 554595 50172 100344 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 43 8 8 40 969980 1151203 115287 84700 77110 2 7 544397 50172 75258 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 43 8 8 40 969980 1151203 115287 77110 70203 2 7 512433 50172 75258 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 43 8 8 40 969980 1151203 115287 70203 0 2 7 481274 50172 75258 = true := by
  decide +kernel

private theorem part_16 : entry 320 339 43 8 8 40 969980 1151203 115287 84700 81008 2 7 518988 75258 100344 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 43 8 8 40 969980 1151203 115287 81008 77792 2 7 501889 75258 100344 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 43 8 8 40 969980 1151203 115287 77792 74510 2 7 486411 75258 100344 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 43 8 8 40 969980 1151203 115287 74510 71768 2 7 469985 75258 100344 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 43 8 8 40 969980 1151203 115287 71768 69570 2 7 455713 75258 100344 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 43 8 8 40 969980 1151203 115287 69570 67738 2 7 443870 75258 100344 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 43 8 8 40 969980 1151203 115287 67738 66252 2 7 433698 75258 100344 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 43 8 8 40 969980 1151203 115287 66252 0 2 7 425227 75258 100344 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 84700 50172 100344 :=
  ChainAt.split (mid:=75258) (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.endAt part_15))) (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.endAt part_23))))))))

private theorem chain_7 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 87229 0 100344 :=
  ChainAt.split (mid:=50172) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_11 (chain_12))

private theorem part_24 : entry 320 339 43 8 8 40 969980 1151203 115287 90275 85747 0 7 516572 100344 1000000 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 43 8 8 40 969980 1151203 115287 85747 84168 0 7 494023 100344 1000000 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 43 8 8 40 969980 1151203 115287 84168 82462 0 7 485847 100344 142947 = true := by
  decide +kernel

private theorem part_29 : entry 320 339 43 8 8 40 969980 1151203 115287 82462 78846 2 7 476812 100344 121645 = true := by
  decide +kernel

private theorem part_30 : entry 320 339 43 8 8 40 969980 1151203 115287 78846 75495 2 7 456899 100344 121645 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 43 8 8 40 969980 1151203 115287 75495 72516 2 7 437386 100344 121645 = true := by
  decide +kernel

private theorem part_32 : entry 320 339 43 8 8 40 969980 1151203 115287 72516 70264 2 7 419027 100344 121645 = true := by
  decide +kernel

private theorem part_33 : entry 320 339 43 8 8 40 969980 1151203 115287 70264 0 2 7 404406 100344 121645 = true := by
  decide +kernel

private theorem part_34 : entry 320 339 43 8 8 40 969980 1151203 115287 82462 77660 2 7 443343 121645 142947 = true := by
  decide +kernel

private theorem part_35 : entry 320 339 43 8 8 40 969980 1151203 115287 77660 0 2 7 411593 121645 142947 = true := by
  decide +kernel

private theorem chain_28 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 82462 100344 142947 :=
  ChainAt.split (mid:=121645) (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.endAt part_33))))) (ChainAt.cons part_34 (ChainAt.endAt part_35))

private theorem chain_27 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 84168 100344 142947 :=
  ChainAt.cons part_27 (chain_28)

private theorem part_36 : entry 320 339 43 8 8 40 969980 1151203 115287 84168 78996 0 7 413137 142947 1000000 = true := by
  decide +kernel

private theorem part_37 : entry 320 339 43 8 8 40 969980 1151203 115287 78996 76769 2 7 371057 142947 1000000 = true := by
  decide +kernel

private theorem part_38 : entry 320 339 43 8 8 40 969980 1151203 115287 76769 0 2 7 350281 142947 1000000 = true := by
  decide +kernel

private theorem chain_36 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 84168 142947 1000000 :=
  ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.endAt part_38))

private theorem chain_26 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 84168 100344 1000000 :=
  ChainAt.split (mid:=142947) (chain_27) (chain_36)

private theorem chain_5 : ChainAt 320 339 43 8 8 40 969980 1151203 115287 90275 0 1000000 :=
  ChainAt.split (mid:=100344) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_24 (ChainAt.cons part_25 (chain_26)))

private theorem covered : Covers 320 339 43 8 8 40 969980 1151203 115287 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 320 8 43 40 969980 1151203 115287 20 = true := by
  decide +kernel

theorem closeK8H40B43N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 40 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
