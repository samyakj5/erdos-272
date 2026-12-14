module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 2 to 4 and 14 to 20. -/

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


private theorem part_0 : entry 300 368 20 2 4 14 1010322 1060702 49932 254000 189781 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 20 2 4 14 1010322 1060702 49932 189781 140746 0 2 874612 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 20 2 4 14 1010322 1060702 49932 140746 100130 0 2 753657 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 20 2 4 14 1010322 1060702 49932 100130 59194 0 2 636201 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 368 20 2 4 14 1010322 1060702 49932 59194 37398 0 2 489931 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 20 2 4 14 1010322 1060702 49932 37398 0 0 2 390106 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 368 20 2 4 14 1010322 1060702 49932 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.endAt part_5)))))

private theorem checked : verify 300 2 20 14 1010322 1060702 49932 69 = true := by
  decide +kernel

theorem closeK2H14B20N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card)
    (hy : Y.card ≤ 4) (hb : 14 ≤ B.card) (hu : B.card ≤ 20) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 2) hk hy
    (by decide : 4 < 14) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
