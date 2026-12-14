module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 300, with avoiders of sizes 7 to 7 and 46 to 46. -/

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


private theorem part_0 : entry 300 300 46 7 7 46 953025 1101269 137477 254000 147981 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 300 46 7 7 46 953025 1101269 137477 147981 110770 0 4 772700 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 300 46 7 7 46 953025 1101269 137477 110770 100615 0 5 668977 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 300 46 7 7 46 953025 1101269 137477 100615 98516 0 5 637732 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 300 46 7 7 46 953025 1101269 137477 98516 91924 0 6 631080 0 110791 = true := by
  decide +kernel

private theorem part_7 : entry 300 300 46 7 7 46 953025 1101269 137477 91924 0 0 8 609714 0 55395 = true := by
  decide +kernel

private theorem part_8 : entry 300 300 46 7 7 46 953025 1101269 137477 91924 0 0 6 568607 55395 110791 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 300 300 46 7 7 46 953025 1101269 137477 91924 0 110791 :=
  ChainAt.split (mid:=55395) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 300 300 46 7 7 46 953025 1101269 137477 98516 94616 0 6 543959 110791 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 300 46 7 7 46 953025 1101269 137477 94616 92684 0 6 525412 110791 161208 = true := by
  decide +kernel

private theorem part_14 : entry 300 300 46 7 7 46 953025 1101269 137477 92684 91340 0 7 515907 110791 123395 = true := by
  decide +kernel

private theorem part_16 : entry 300 300 46 7 7 46 953025 1101269 137477 91340 0 0 5 509160 110791 117093 = true := by
  decide +kernel

private theorem part_17 : entry 300 300 46 7 7 46 953025 1101269 137477 91340 0 0 7 501065 117093 123395 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 300 300 46 7 7 46 953025 1101269 137477 91340 110791 123395 :=
  ChainAt.split (mid:=117093) (ChainAt.endAt part_16) (ChainAt.endAt part_17)

private theorem part_18 : entry 300 300 46 7 7 46 953025 1101269 137477 92684 91002 0 8 499788 123395 135999 = true := by
  decide +kernel

private theorem part_19 : entry 300 300 46 7 7 46 953025 1101269 137477 91002 0 0 8 490659 123395 135999 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 300 300 46 7 7 46 953025 1101269 137477 92684 110791 135999 :=
  ChainAt.split (mid:=123395) (ChainAt.cons part_14 (chain_15)) (ChainAt.cons part_18 (ChainAt.endAt part_19))

private theorem part_20 : entry 300 300 46 7 7 46 953025 1101269 137477 92684 0 0 7 481728 135999 161208 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 300 300 46 7 7 46 953025 1101269 137477 92684 110791 161208 :=
  ChainAt.split (mid:=135999) (chain_13) (ChainAt.endAt part_20)

private theorem part_21 : entry 300 300 46 7 7 46 953025 1101269 137477 94616 0 0 7 450962 161208 1000000 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 300 300 46 7 7 46 953025 1101269 137477 94616 110791 1000000 :=
  ChainAt.split (mid:=161208) (ChainAt.cons part_11 (chain_12)) (ChainAt.endAt part_21)

private theorem chain_4 : ChainAt 300 300 46 7 7 46 953025 1101269 137477 98516 0 1000000 :=
  ChainAt.split (mid:=110791) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (chain_10))

private theorem covered : Covers 300 300 46 7 7 46 953025 1101269 137477 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 46 46 953025 1101269 137477 1 = true := by
  decide +kernel

theorem closeK7H46B46N300M300 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 300) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 46 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
