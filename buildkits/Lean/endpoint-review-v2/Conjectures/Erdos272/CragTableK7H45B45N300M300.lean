module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 300, with avoiders of sizes 7 to 7 and 45 to 45. -/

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


private theorem part_0 : entry 300 300 45 7 7 45 955836 1090536 134666 254000 147268 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 300 45 7 7 45 955836 1090536 134666 147268 108429 0 4 770845 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 300 45 7 7 45 955836 1090536 134666 108429 97627 0 5 661906 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 300 45 7 7 45 955836 1090536 134666 97627 95327 0 6 628241 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 300 45 7 7 45 955836 1090536 134666 95327 88746 0 6 620836 0 106715 = true := by
  decide +kernel

private theorem part_7 : entry 300 300 45 7 7 45 955836 1090536 134666 88746 0 0 7 599140 0 53357 = true := by
  decide +kernel

private theorem part_8 : entry 300 300 45 7 7 45 955836 1090536 134666 88746 0 0 6 557807 53357 106715 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 300 300 45 7 7 45 955836 1090536 134666 88746 0 106715 :=
  ChainAt.split (mid:=53357) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 300 300 45 7 7 45 955836 1090536 134666 95327 91451 0 6 533448 106715 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 300 45 7 7 45 955836 1090536 134666 91451 89464 0 7 514725 106715 155176 = true := by
  decide +kernel

private theorem part_14 : entry 300 300 45 7 7 45 955836 1090536 134666 89464 88079 0 7 504782 106715 118830 = true := by
  decide +kernel

private theorem part_16 : entry 300 300 45 7 7 45 955836 1090536 134666 88079 0 0 7 497702 106715 112772 = true := by
  decide +kernel

private theorem part_17 : entry 300 300 45 7 7 45 955836 1090536 134666 88079 0 0 7 489589 112772 118830 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 300 300 45 7 7 45 955836 1090536 134666 88079 106715 118830 :=
  ChainAt.split (mid:=112772) (ChainAt.endAt part_16) (ChainAt.endAt part_17)

private theorem part_18 : entry 300 300 45 7 7 45 955836 1090536 134666 89464 87805 0 7 488657 118830 130945 = true := by
  decide +kernel

private theorem part_19 : entry 300 300 45 7 7 45 955836 1090536 134666 87805 0 0 7 479489 118830 130945 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 300 300 45 7 7 45 955836 1090536 134666 89464 106715 130945 :=
  ChainAt.split (mid:=118830) (ChainAt.cons part_14 (chain_15)) (ChainAt.cons part_18 (ChainAt.endAt part_19))

private theorem part_20 : entry 300 300 45 7 7 45 955836 1090536 134666 89464 0 0 7 470602 130945 155176 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 300 300 45 7 7 45 955836 1090536 134666 89464 106715 155176 :=
  ChainAt.split (mid:=130945) (chain_13) (ChainAt.endAt part_20)

private theorem part_21 : entry 300 300 45 7 7 45 955836 1090536 134666 91451 0 0 7 440524 155176 1000000 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 300 300 45 7 7 45 955836 1090536 134666 91451 106715 1000000 :=
  ChainAt.split (mid:=155176) (ChainAt.cons part_11 (chain_12)) (ChainAt.endAt part_21)

private theorem chain_4 : ChainAt 300 300 45 7 7 45 955836 1090536 134666 95327 0 1000000 :=
  ChainAt.split (mid:=106715) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (chain_10))

private theorem covered : Covers 300 300 45 7 7 45 955836 1090536 134666 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 45 45 955836 1090536 134666 1 = true := by
  decide +kernel

theorem closeK7H45B45N300M300 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 300) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 45 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 45) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
