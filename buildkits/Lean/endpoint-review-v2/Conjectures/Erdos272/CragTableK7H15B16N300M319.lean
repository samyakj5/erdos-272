module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 15 to 16. -/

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


private theorem part_0 : entry 300 319 16 7 7 15 1040281 1130291 45528 254000 170581 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 16 7 7 15 1040281 1130291 45528 170581 111761 0 2 829364 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 16 7 7 15 1040281 1130291 45528 111761 67817 0 2 671948 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 16 7 7 15 1040281 1130291 45528 67817 46551 0 3 524168 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 16 7 7 15 1040281 1130291 45528 46551 33511 0 3 434848 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 16 7 7 15 1040281 1130291 45528 33511 25262 0 4 369455 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 16 7 7 15 1040281 1130291 45528 25262 18986 0 4 321215 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 16 7 7 15 1040281 1130291 45528 18986 12121 2 4 278914 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 16 7 7 15 1040281 1130291 45528 12121 1355 2 4 223525 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 16 7 7 15 1040281 1130291 45528 1355 0 2 5 76955 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 319 16 7 7 15 1040281 1130291 45528 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (ChainAt.endAt part_9)))))))))

private theorem checked : verify 300 7 16 15 1040281 1130291 45528 20 = true := by
  decide +kernel

theorem closeK7H15B16N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 15 ≤ B.card) (hu : B.card ≤ 16) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 15) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
