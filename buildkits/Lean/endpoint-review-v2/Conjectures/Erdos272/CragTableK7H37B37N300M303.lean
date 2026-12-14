module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 37 to 37. -/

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


private theorem part_0 : entry 300 303 37 7 7 37 977003 1113202 110751 254000 137741 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 37 7 7 37 977003 1113202 110751 137741 94605 0 4 745604 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 37 7 7 37 977003 1113202 110751 94605 79669 0 5 618493 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 37 7 7 37 977003 1113202 110751 79669 75678 0 5 567848 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 37 7 7 37 977003 1113202 110751 75678 69784 0 6 553527 0 82481 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 37 7 7 37 977003 1113202 110751 69784 0 0 7 531668 0 41240 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 37 7 7 37 977003 1113202 110751 69784 0 0 6 489947 41240 82481 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 300 303 37 7 7 37 977003 1113202 110751 69784 0 82481 :=
  ChainAt.split (mid:=41240) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 300 303 37 7 7 37 977003 1113202 110751 75678 71109 0 6 466017 82481 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 37 7 7 37 977003 1113202 110751 71109 69612 0 6 441170 82481 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 303 37 7 7 37 977003 1113202 110751 69612 0 0 6 432643 82481 116520 = true := by
  decide +kernel

private theorem part_13 : entry 300 303 37 7 7 37 977003 1113202 110751 69612 0 0 7 362723 116520 1000000 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 300 303 37 7 7 37 977003 1113202 110751 69612 82481 1000000 :=
  ChainAt.split (mid:=116520) (ChainAt.endAt part_12) (ChainAt.endAt part_13)

private theorem chain_4 : ChainAt 300 303 37 7 7 37 977003 1113202 110751 75678 0 1000000 :=
  ChainAt.split (mid:=82481) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11)))

private theorem covered : Covers 300 303 37 7 7 37 977003 1113202 110751 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 37 37 977003 1113202 110751 4 = true := by
  decide +kernel

theorem closeK7H37B37N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 37 ≤ B.card) (hu : B.card ≤ 37) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 37) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
