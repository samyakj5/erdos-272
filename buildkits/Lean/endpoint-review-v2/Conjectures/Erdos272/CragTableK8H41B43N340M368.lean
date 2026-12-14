module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 41 to 43. -/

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


private theorem part_0 : entry 340 368 43 8 8 41 976279 1190763 106827 254000 146584 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 43 8 8 41 976279 1190763 106827 146584 99336 0 4 769060 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 43 8 8 41 976279 1190763 106827 99336 83185 0 6 633687 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 43 8 8 41 976279 1190763 106827 83185 79024 0 6 580171 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 43 8 8 41 976279 1190763 106827 79024 75166 0 7 565559 0 86508 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 43 8 8 41 976279 1190763 106827 75166 0 2 7 551663 0 43254 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 43 8 8 41 976279 1190763 106827 75166 71099 2 7 511375 43254 86508 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 43 8 8 41 976279 1190763 106827 71099 0 2 7 493532 43254 86508 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 340 368 43 8 8 41 976279 1190763 106827 75166 0 86508 :=
  ChainAt.split (mid:=43254) (ChainAt.endAt part_7) (ChainAt.cons part_8 (ChainAt.endAt part_9))

private theorem part_10 : entry 340 368 43 8 8 41 976279 1190763 106827 79024 74131 0 7 477868 86508 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 43 8 8 41 976279 1190763 106827 74131 72531 0 7 451770 86508 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 340 368 43 8 8 41 976279 1190763 106827 72531 0 0 7 442818 86508 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 340 368 43 8 8 41 976279 1190763 106827 79024 0 1000000 :=
  ChainAt.split (mid:=86508) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem covered : Covers 340 368 43 8 8 41 976279 1190763 106827 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 340 8 43 41 976279 1190763 106827 29 = true := by
  decide +kernel

theorem closeK8H41B43N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 41) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
