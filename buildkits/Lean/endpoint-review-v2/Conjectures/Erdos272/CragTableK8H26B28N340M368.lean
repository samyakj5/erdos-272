module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 26 to 28. -/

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


private theorem part_0 : entry 340 368 28 8 8 26 1015494 1249223 70164 254000 140853 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 28 8 8 26 1015494 1249223 70164 140853 87960 0 3 753942 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 28 8 8 26 1015494 1249223 70164 87960 58919 0 4 596496 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 28 8 8 26 1015494 1249223 70164 58919 46407 0 5 488799 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 28 8 8 26 1015494 1249223 70164 46407 41348 0 5 434180 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 28 8 8 26 1015494 1249223 70164 41348 38209 2 5 410019 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 28 8 8 26 1015494 1249223 70164 38209 34740 2 6 394277 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 28 8 8 26 1015494 1249223 70164 34740 0 2 6 376108 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 28 8 8 26 1015494 1249223 70164 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.endAt part_7)))))))

private theorem checked : verify 340 8 28 26 1015494 1249223 70164 29 = true := by
  decide +kernel

theorem closeK8H26B28N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 26 ≤ B.card) (hu : B.card ≤ 28) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 26) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
