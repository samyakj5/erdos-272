module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 7 to 7 and 40 to 41. -/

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


private theorem part_0 : entry 310 319 41 7 7 40 969838 1145319 116527 254000 140915 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 41 7 7 40 969838 1145319 116527 140915 98743 0 4 754107 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 41 7 7 40 969838 1145319 116527 98743 84707 0 5 631802 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 41 7 7 40 969838 1145319 116527 84707 81205 0 5 585424 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 41 7 7 40 969838 1145319 116527 81205 0 0 5 573264 0 89154 = true := by
  decide +kernel

private theorem part_6 : entry 310 319 41 7 7 40 969838 1145319 116527 81205 77224 0 6 485503 89154 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 41 7 7 40 969838 1145319 116527 77224 0 0 6 464693 89154 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 310 319 41 7 7 40 969838 1145319 116527 81205 0 1000000 :=
  ChainAt.split (mid:=89154) (ChainAt.endAt part_5) (ChainAt.cons part_6 (ChainAt.endAt part_7))

private theorem covered : Covers 310 319 41 7 7 40 969838 1145319 116527 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 7 41 40 969838 1145319 116527 10 = true := by
  decide +kernel

theorem closeK7H40B41N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 40 ≤ B.card) (hu : B.card ≤ 41) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
