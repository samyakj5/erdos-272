module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 7 to 7 and 38 to 44. -/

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


private theorem part_0 : entry 340 368 44 7 7 38 971605 1157242 109212 254000 139723 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 44 7 7 38 971605 1157242 109212 139723 97511 0 4 750925 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 44 7 7 38 971605 1157242 109212 97511 81581 0 5 627870 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 44 7 7 38 971605 1157242 109212 81581 77540 0 5 574582 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 44 7 7 38 971605 1157242 109212 77540 0 0 5 560255 0 84717 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 44 7 7 38 971605 1157242 109212 77540 0 0 5 472633 84717 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 340 368 44 7 7 38 971605 1157242 109212 77540 0 1000000 :=
  ChainAt.split (mid:=84717) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 340 368 44 7 7 38 971605 1157242 109212 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 340 7 44 38 971605 1157242 109212 29 = true := by
  decide +kernel

theorem closeK7H38B44N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 38 ≤ B.card) (hu : B.card ≤ 44) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 38) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
