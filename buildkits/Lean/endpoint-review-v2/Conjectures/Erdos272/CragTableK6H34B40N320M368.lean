module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 368, with avoiders of sizes 6 to 6 and 34 to 40. -/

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


private theorem part_0 : entry 320 368 40 6 6 34 973401 1140285 99627 254000 132030 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 368 40 6 6 34 973401 1140285 99627 132030 92516 0 2 730053 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 368 40 6 6 34 973401 1140285 99627 92516 77031 0 4 611663 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 368 40 6 6 34 973401 1140285 99627 77031 0 0 4 558424 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 320 368 40 6 6 34 973401 1140285 99627 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.endAt part_3)))

private theorem checked : verify 320 6 40 34 973401 1140285 99627 49 = true := by
  decide +kernel

theorem closeK6H34B40N320M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 368) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 34 ≤ B.card) (hu : B.card ≤ 40) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 34) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
