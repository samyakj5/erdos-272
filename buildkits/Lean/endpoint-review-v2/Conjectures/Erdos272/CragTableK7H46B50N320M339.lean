module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 46 to 50. -/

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


private theorem part_0 : entry 320 339 50 7 7 46 949175 1111818 133013 254000 151523 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 50 7 7 46 949175 1111818 133013 151523 115863 0 4 781854 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 50 7 7 46 949175 1111818 133013 115863 105402 0 5 684108 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 50 7 7 46 949175 1111818 133013 105402 102688 0 5 652648 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 50 7 7 46 949175 1111818 133013 102688 99219 0 6 644234 0 116188 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 50 7 7 46 949175 1111818 133013 99219 0 0 7 633315 0 58094 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 50 7 7 46 949175 1111818 133013 99219 97033 0 6 594404 58094 116188 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 50 7 7 46 949175 1111818 133013 97033 0 0 7 586137 58094 87141 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 50 7 7 46 949175 1111818 133013 97033 95631 0 6 561053 87141 116188 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 50 7 7 46 949175 1111818 133013 95631 0 0 5 555057 87141 101664 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 50 7 7 46 949175 1111818 133013 95631 0 0 6 540351 101664 116188 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 95631 87141 116188 :=
  ChainAt.split (mid:=101664) (ChainAt.endAt part_13) (ChainAt.endAt part_14)

private theorem chain_11 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 97033 87141 116188 :=
  ChainAt.cons part_11 (chain_12)

private theorem chain_9 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 97033 58094 116188 :=
  ChainAt.split (mid:=87141) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 99219 0 116188 :=
  ChainAt.split (mid:=58094) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_15 : entry 320 339 50 7 7 46 949175 1111818 133013 102688 98673 0 6 557559 116188 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 50 7 7 46 949175 1111818 133013 98673 96463 0 6 538826 116188 169087 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 50 7 7 46 949175 1111818 133013 96463 0 0 6 528149 116188 129412 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 50 7 7 46 949175 1111818 133013 96463 0 0 7 511924 129412 142637 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 96463 116188 142637 :=
  ChainAt.split (mid:=129412) (ChainAt.endAt part_20) (ChainAt.endAt part_21)

private theorem part_22 : entry 320 339 50 7 7 46 949175 1111818 133013 96463 0 0 7 493712 142637 169087 = true := by
  decide +kernel

private theorem chain_18 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 96463 116188 169087 :=
  ChainAt.split (mid:=142637) (chain_19) (ChainAt.endAt part_22)

private theorem part_23 : entry 320 339 50 7 7 46 949175 1111818 133013 98673 0 0 6 464155 169087 1000000 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 98673 116188 1000000 :=
  ChainAt.split (mid:=169087) (ChainAt.cons part_17 (chain_18)) (ChainAt.endAt part_23)

private theorem chain_4 : ChainAt 320 339 50 7 7 46 949175 1111818 133013 102688 0 1000000 :=
  ChainAt.split (mid:=116188) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_15 (chain_16))

private theorem covered : Covers 320 339 50 7 7 46 949175 1111818 133013 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 7 50 46 949175 1111818 133013 20 = true := by
  decide +kernel

theorem closeK7H46B50N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 46 ≤ B.card) (hu : B.card ≤ 50) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
