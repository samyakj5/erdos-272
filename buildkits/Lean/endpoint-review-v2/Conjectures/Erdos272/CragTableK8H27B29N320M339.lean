module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 27 to 29. -/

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


private theorem part_0 : entry 320 339 29 8 8 27 1008499 1213615 78558 254000 146597 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 29 8 8 27 1008499 1213615 78558 146597 94775 0 3 769094 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 29 8 8 27 1008499 1213615 78558 94775 68640 0 4 619045 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 29 8 8 27 1008499 1213615 78558 68640 57714 0 5 527319 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 29 8 8 27 1008499 1213615 78558 57714 53527 0 5 483809 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 29 8 8 27 1008499 1213615 78558 53527 52145 0 5 466053 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 29 8 8 27 1008499 1213615 78558 52145 43367 2 5 460040 0 55191 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 29 8 8 27 1008499 1213615 78558 43367 36857 2 6 419829 0 55191 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 29 8 8 27 1008499 1213615 78558 36857 31969 2 6 387298 0 55191 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 29 8 8 27 1008499 1213615 78558 31969 0 2 6 360932 0 55191 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 29 8 8 27 1008499 1213615 78558 36857 0 55191 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem part_11 : entry 320 339 29 8 8 27 1008499 1213615 78558 52145 48586 0 6 376714 55191 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 29 8 8 27 1008499 1213615 78558 48586 44177 2 6 353497 55191 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 29 8 8 27 1008499 1213615 78558 44177 38663 2 6 321911 55191 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 29 8 8 27 1008499 1213615 78558 38663 0 2 6 276048 55191 1000000 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 320 339 29 8 8 27 1008499 1213615 78558 44177 55191 1000000 :=
  ChainAt.cons part_13 (ChainAt.endAt part_14)

private theorem chain_6 : ChainAt 320 339 29 8 8 27 1008499 1213615 78558 52145 0 1000000 :=
  ChainAt.split (mid:=55191) (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9))) (ChainAt.cons part_11 (ChainAt.cons part_12 (chain_13)))

private theorem covered : Covers 320 339 29 8 8 27 1008499 1213615 78558 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 320 8 29 27 1008499 1213615 78558 20 = true := by
  decide +kernel

theorem closeK8H27B29N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 27 ≤ B.card) (hu : B.card ≤ 29) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 27) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
