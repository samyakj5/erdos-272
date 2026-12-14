module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 368, with avoiders of sizes 6 to 6 and 13 to 19. -/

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


private theorem part_0 : entry 320 368 19 6 6 13 1032504 1071268 47369 254000 194264 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 368 19 6 6 13 1032504 1071268 47369 194264 146489 0 2 884842 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 368 19 6 6 13 1032504 1071268 47369 146489 107101 0 2 768812 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 368 19 6 6 13 1032504 1071268 47369 107101 66766 0 2 657860 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 368 19 6 6 13 1032504 1071268 47369 66766 43666 0 2 520117 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 368 19 6 6 13 1032504 1071268 47369 43666 32622 0 2 421263 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 368 19 6 6 13 1032504 1071268 47369 32622 25155 0 3 364566 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 368 19 6 6 13 1032504 1071268 47369 25155 19443 0 3 320541 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 320 368 19 6 6 13 1032504 1071268 47369 19443 15483 0 3 282211 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 368 19 6 6 13 1032504 1071268 47369 15483 0 0 3 252196 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 320 368 19 6 6 13 1032504 1071268 47369 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (ChainAt.endAt part_9)))))))))

private theorem checked : verify 320 6 19 13 1032504 1071268 47369 49 = true := by
  decide +kernel

theorem closeK6H13B19N320M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 368) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 13 ≤ B.card) (hu : B.card ≤ 19) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 13) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
