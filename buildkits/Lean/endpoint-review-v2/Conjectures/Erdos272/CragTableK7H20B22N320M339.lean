module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 20 to 22. -/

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


private theorem part_0 : entry 320 339 22 7 7 20 1026212 1206209 59553 254000 138213 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 22 7 7 20 1026212 1206209 59553 138213 75847 0 2 746875 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 22 7 7 20 1026212 1206209 59553 75847 46928 0 3 554141 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 22 7 7 20 1026212 1206209 59553 46928 31789 0 4 436592 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 22 7 7 20 1026212 1206209 59553 31789 0 0 4 359924 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 320 339 22 7 7 20 1026212 1206209 59553 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.endAt part_4))))

private theorem checked : verify 320 7 22 20 1026212 1206209 59553 20 = true := by
  decide +kernel

theorem closeK7H20B22N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 20 ≤ B.card) (hu : B.card ≤ 22) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 20) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
