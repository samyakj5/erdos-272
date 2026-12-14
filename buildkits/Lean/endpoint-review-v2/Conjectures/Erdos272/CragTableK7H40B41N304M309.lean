module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 7 to 7 and 40 to 41. -/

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


private theorem part_0 : entry 304 309 41 7 7 40 967798 1131365 120002 254000 144975 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 41 7 7 40 967798 1131365 120002 144975 101435 0 4 764846 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 41 7 7 40 967798 1131365 120002 101435 87891 0 5 640312 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 41 7 7 40 967798 1131365 120002 87891 84495 0 6 596263 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 304 309 41 7 7 40 967798 1131365 120002 84495 79045 0 5 584695 0 93177 = true := by
  decide +kernel

private theorem part_7 : entry 304 309 41 7 7 40 967798 1131365 120002 79045 0 0 7 565633 0 46588 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 41 7 7 40 967798 1131365 120002 79045 0 0 5 524448 46588 93177 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 304 309 41 7 7 40 967798 1131365 120002 79045 0 93177 :=
  ChainAt.split (mid:=46588) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 304 309 41 7 7 40 967798 1131365 120002 84495 79966 0 6 496896 93177 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 41 7 7 40 967798 1131365 120002 79966 78566 0 6 473595 93177 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 304 309 41 7 7 40 967798 1131365 120002 78566 0 0 6 466095 93177 132543 = true := by
  decide +kernel

private theorem part_13 : entry 304 309 41 7 7 40 967798 1131365 120002 78566 0 0 6 394229 132543 1000000 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 304 309 41 7 7 40 967798 1131365 120002 78566 93177 1000000 :=
  ChainAt.split (mid:=132543) (ChainAt.endAt part_12) (ChainAt.endAt part_13)

private theorem chain_4 : ChainAt 304 309 41 7 7 40 967798 1131365 120002 84495 0 1000000 :=
  ChainAt.split (mid:=93177) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11)))

private theorem covered : Covers 304 309 41 7 7 40 967798 1131365 120002 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 304 7 41 40 967798 1131365 120002 6 = true := by
  decide +kernel

theorem closeK7H40B41N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 40 ≤ B.card) (hu : B.card ≤ 41) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
