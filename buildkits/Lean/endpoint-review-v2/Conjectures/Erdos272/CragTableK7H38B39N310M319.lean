module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 7 to 7 and 38 to 39. -/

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


private theorem part_0 : entry 310 319 39 7 7 38 975418 1124029 111073 254000 135727 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 39 7 7 38 975418 1124029 111073 135727 93952 0 4 740157 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 39 7 7 38 975418 1124029 111073 93952 79345 0 5 616366 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 39 7 7 38 975418 1124029 111073 79345 75746 0 5 566699 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 39 7 7 38 975418 1124029 111073 75746 70834 0 5 553774 0 82563 = true := by
  decide +kernel

private theorem part_6 : entry 310 319 39 7 7 38 975418 1124029 111073 70834 0 0 5 535628 0 82563 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 39 7 7 38 975418 1124029 111073 75746 71265 0 6 466259 82563 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 39 7 7 38 975418 1124029 111073 71265 0 0 6 441918 82563 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 310 319 39 7 7 38 975418 1124029 111073 75746 0 1000000 :=
  ChainAt.split (mid:=82563) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.cons part_7 (ChainAt.endAt part_8))

private theorem covered : Covers 310 319 39 7 7 38 975418 1124029 111073 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 7 39 38 975418 1124029 111073 10 = true := by
  decide +kernel

theorem closeK7H38B39N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 38 ≤ B.card) (hu : B.card ≤ 39) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 38) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
