module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 368, with avoiders of sizes 6 to 6 and 20 to 26. -/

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


private theorem part_0 : entry 320 368 26 6 6 20 1012327 1171795 65150 254000 145359 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 368 26 6 6 20 1012327 1171795 65150 145359 81579 0 2 765854 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 368 26 6 6 20 1012327 1171795 65150 81579 53842 0 3 574575 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 368 26 6 6 20 1012327 1171795 65150 53842 42040 0 3 467412 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 368 26 6 6 20 1012327 1171795 65150 42040 0 0 4 413408 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 320 368 26 6 6 20 1012327 1171795 65150 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.endAt part_4))))

private theorem checked : verify 320 6 26 20 1012327 1171795 65150 49 = true := by
  decide +kernel

theorem closeK6H20B26N320M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 368) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 20 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 20) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
