module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 7 to 7 and 33 to 37. -/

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


private theorem part_0 : entry 340 368 37 7 7 33 989604 1206801 92361 254000 128694 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 37 7 7 33 989604 1206801 92361 128694 84852 0 3 720813 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 37 7 7 33 989604 1206801 92361 84852 64550 0 5 585922 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 37 7 7 33 989604 1206801 92361 64550 0 0 5 511468 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 37 7 7 33 989604 1206801 92361 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.endAt part_3)))

private theorem checked : verify 340 7 37 33 989604 1206801 92361 29 = true := by
  decide +kernel

theorem closeK7H33B37N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 33 ≤ B.card) (hu : B.card ≤ 37) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 33) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
