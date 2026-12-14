module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 5 to 5 and 35 to 40. -/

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


private theorem part_0 : entry 300 368 40 5 5 35 963041 1087202 99627 254000 133981 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 40 5 5 35 963041 1087202 99627 133981 92493 0 2 735403 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 40 5 5 35 963041 1087202 99627 92493 0 0 3 611588 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 368 40 5 5 35 963041 1087202 99627 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.endAt part_2))

private theorem checked : verify 300 5 40 35 963041 1087202 99627 69 = true := by
  decide +kernel

theorem closeK5H35B40N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 5 ≤ Y.card)
    (hy : Y.card ≤ 5) (hb : 35 ≤ B.card) (hu : B.card ≤ 40) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 5) hk hy
    (by decide : 5 < 35) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
