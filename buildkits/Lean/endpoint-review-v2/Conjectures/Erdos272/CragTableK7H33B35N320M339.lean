module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 33 to 35. -/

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


private theorem part_0 : entry 320 339 35 7 7 33 989499 1180549 94508 254000 129520 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 35 7 7 33 989499 1180549 94508 129520 84756 0 3 723112 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 35 7 7 33 989499 1180549 94508 84756 66384 0 5 585592 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 35 7 7 33 989499 1180549 94508 66384 61243 0 5 518636 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 35 7 7 33 989499 1180549 94508 61243 59815 0 5 498281 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 35 7 7 33 989499 1180549 94508 59815 0 0 5 492477 0 63898 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 35 7 7 33 989499 1180549 94508 59815 0 0 6 407154 63898 1000000 = true := by
  decide +kernel

private theorem chain_5 : ChainAt 320 339 35 7 7 33 989499 1180549 94508 59815 0 1000000 :=
  ChainAt.split (mid:=63898) (ChainAt.endAt part_6) (ChainAt.endAt part_7)

private theorem covered : Covers 320 339 35 7 7 33 989499 1180549 94508 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 320 7 35 33 989499 1180549 94508 20 = true := by
  decide +kernel

theorem closeK7H33B35N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 33 ≤ B.card) (hu : B.card ≤ 35) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 33) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
