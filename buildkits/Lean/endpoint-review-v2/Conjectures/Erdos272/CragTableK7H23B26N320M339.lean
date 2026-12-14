module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 23 to 26. -/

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


private theorem part_0 : entry 320 339 26 7 7 23 1014741 1209768 70465 254000 137999 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 26 7 7 23 1014741 1209768 70465 137999 82318 0 2 746299 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 26 7 7 23 1014741 1209768 70465 82318 55177 0 3 577157 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 26 7 7 23 1014741 1209768 70465 55177 42420 0 4 473130 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 26 7 7 23 1014741 1209768 70465 42420 37013 0 5 415257 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 26 7 7 23 1014741 1209768 70465 37013 0 0 5 388110 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 320 339 26 7 7 23 1014741 1209768 70465 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.endAt part_5)))))

private theorem checked : verify 320 7 26 23 1014741 1209768 70465 20 = true := by
  decide +kernel

theorem closeK7H23B26N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 23 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 23) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
