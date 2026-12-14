module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 7 to 7 and 15 to 19. -/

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


private theorem part_0 : entry 340 368 19 7 7 15 1037824 1141966 47369 254000 167652 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 19 7 7 15 1037824 1141966 47369 167652 105492 0 2 822241 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 19 7 7 15 1037824 1141966 47369 105492 61155 0 2 652925 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 19 7 7 15 1037824 1141966 47369 61155 39714 0 3 497925 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 19 7 7 15 1037824 1141966 47369 39714 26816 0 3 401902 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 19 7 7 15 1037824 1141966 47369 26816 17338 0 4 330846 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 19 7 7 15 1037824 1141966 47369 17338 0 2 4 266682 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 19 7 7 15 1037824 1141966 47369 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.endAt part_6))))))

private theorem checked : verify 340 7 19 15 1037824 1141966 47369 29 = true := by
  decide +kernel

theorem closeK7H15B19N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 15 ≤ B.card) (hu : B.card ≤ 19) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 15) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
