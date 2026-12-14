module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 18 to 20. -/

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


private theorem part_0 : entry 300 319 20 6 6 18 1025294 1160597 57300 254000 138675 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 20 6 6 18 1025294 1160597 57300 138675 69915 0 2 748116 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 20 6 6 18 1025294 1160597 57300 69915 40299 0 3 532163 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 20 6 6 18 1025294 1160597 57300 40299 25857 0 4 404827 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 20 6 6 18 1025294 1160597 57300 25857 0 0 4 324937 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 319 20 6 6 18 1025294 1160597 57300 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.endAt part_4))))

private theorem checked : verify 300 6 20 18 1025294 1160597 57300 20 = true := by
  decide +kernel

theorem closeK6H18B20N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 18 ≤ B.card) (hu : B.card ≤ 20) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 18) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
