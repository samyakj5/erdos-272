module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 7 to 7 and 44 to 45. -/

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


private theorem part_0 : entry 310 319 45 7 7 44 958787 1116475 127317 254000 144705 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 45 7 7 44 958787 1116475 127317 144705 105977 0 4 764137 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 45 7 7 44 958787 1116475 127317 105977 94533 0 5 654417 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 45 7 7 44 958787 1116475 127317 94533 91864 0 6 618259 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 45 7 7 44 958787 1116475 127317 91864 86815 0 5 609516 0 102337 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 45 7 7 44 958787 1116475 127317 86815 0 0 7 592622 0 51168 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 45 7 7 44 958787 1116475 127317 86815 0 0 5 552039 51168 102337 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 310 319 45 7 7 44 958787 1116475 127317 86815 0 102337 :=
  ChainAt.split (mid:=51168) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 310 319 45 7 7 44 958787 1116475 127317 91864 87726 0 6 521910 102337 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 310 319 45 7 7 44 958787 1116475 127317 87726 0 0 6 501529 102337 148336 = true := by
  decide +kernel

private theorem part_12 : entry 310 319 45 7 7 44 958787 1116475 127317 87726 0 0 7 427778 148336 1000000 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 310 319 45 7 7 44 958787 1116475 127317 87726 102337 1000000 :=
  ChainAt.split (mid:=148336) (ChainAt.endAt part_11) (ChainAt.endAt part_12)

private theorem chain_4 : ChainAt 310 319 45 7 7 44 958787 1116475 127317 91864 0 1000000 :=
  ChainAt.split (mid:=102337) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (chain_10))

private theorem covered : Covers 310 319 45 7 7 44 958787 1116475 127317 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 7 45 44 958787 1116475 127317 10 = true := by
  decide +kernel

theorem closeK7H44B45N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 44 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
