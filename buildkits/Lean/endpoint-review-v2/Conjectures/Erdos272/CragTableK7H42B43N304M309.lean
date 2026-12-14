module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 7 to 7 and 42 to 43. -/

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


private theorem part_0 : entry 304 309 43 7 7 42 962176 1116692 125564 254000 143813 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 43 7 7 42 962176 1116692 125564 143813 105129 0 4 761788 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 43 7 7 42 962176 1116692 125564 105129 92568 0 5 651807 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 43 7 7 42 962176 1116692 125564 92568 89744 0 5 611834 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 304 309 43 7 7 42 962176 1116692 125564 89744 84517 0 5 602481 0 99680 = true := by
  decide +kernel

private theorem part_7 : entry 304 309 43 7 7 42 962176 1116692 125564 84517 0 0 7 584771 0 49840 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 43 7 7 42 962176 1116692 125564 84517 83180 0 5 543962 49840 99680 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 43 7 7 42 962176 1116692 125564 83180 0 0 7 538483 49840 74760 = true := by
  decide +kernel

private theorem part_11 : entry 304 309 43 7 7 42 962176 1116692 125564 83180 0 0 5 512593 74760 99680 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 304 309 43 7 7 42 962176 1116692 125564 83180 49840 99680 :=
  ChainAt.split (mid:=74760) (ChainAt.endAt part_10) (ChainAt.endAt part_11)

private theorem chain_6 : ChainAt 304 309 43 7 7 42 962176 1116692 125564 84517 0 99680 :=
  ChainAt.split (mid:=49840) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_12 : entry 304 309 43 7 7 42 962176 1116692 125564 89744 85912 0 7 514782 99680 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 304 309 43 7 7 42 962176 1116692 125564 85912 84628 0 7 495728 99680 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 304 309 43 7 7 42 962176 1116692 125564 84628 83201 0 7 489134 99680 143181 = true := by
  decide +kernel

private theorem part_17 : entry 304 309 43 7 7 42 962176 1116692 125564 83201 0 0 7 481670 99680 121430 = true := by
  decide +kernel

private theorem part_18 : entry 304 309 43 7 7 42 962176 1116692 125564 83201 0 0 7 448322 121430 143181 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 304 309 43 7 7 42 962176 1116692 125564 83201 99680 143181 :=
  ChainAt.split (mid:=121430) (ChainAt.endAt part_17) (ChainAt.endAt part_18)

private theorem part_19 : entry 304 309 43 7 7 42 962176 1116692 125564 84628 0 0 7 416054 143181 1000000 = true := by
  decide +kernel

private theorem chain_14 : ChainAt 304 309 43 7 7 42 962176 1116692 125564 84628 99680 1000000 :=
  ChainAt.split (mid:=143181) (ChainAt.cons part_15 (chain_16)) (ChainAt.endAt part_19)

private theorem chain_4 : ChainAt 304 309 43 7 7 42 962176 1116692 125564 89744 0 1000000 :=
  ChainAt.split (mid:=99680) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_12 (ChainAt.cons part_13 (chain_14)))

private theorem covered : Covers 304 309 43 7 7 42 962176 1116692 125564 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 304 7 43 42 962176 1116692 125564 6 = true := by
  decide +kernel

theorem closeK7H42B43N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 42 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 42) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
