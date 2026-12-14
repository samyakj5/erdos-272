module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 20 to 22. -/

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


private theorem part_0 : entry 300 319 22 7 7 20 1021705 1175472 63128 254000 146854 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 22 7 7 20 1021705 1175472 63128 146854 86626 0 2 769765 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 22 7 7 20 1021705 1175472 63128 86626 58361 0 3 591980 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 22 7 7 20 1021705 1175472 63128 58361 45066 0 4 486495 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 22 7 7 20 1021705 1175472 63128 45066 37880 0 4 427910 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 22 7 7 20 1021705 1175472 63128 37880 34581 0 4 392590 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 22 7 7 20 1021705 1175472 63128 34581 33140 0 4 375254 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 22 7 7 20 1021705 1175472 63128 33140 26110 2 4 367422 0 34318 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 22 7 7 20 1021705 1175472 63128 26110 0 2 4 326506 0 34318 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 22 7 7 20 1021705 1175472 63128 33140 29884 0 5 292803 34318 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 22 7 7 20 1021705 1175472 63128 29884 0 2 5 265858 34318 1000000 = true := by
  decide +kernel

private theorem chain_7 : ChainAt 300 319 22 7 7 20 1021705 1175472 63128 33140 0 1000000 :=
  ChainAt.split (mid:=34318) (ChainAt.cons part_8 (ChainAt.endAt part_9)) (ChainAt.cons part_10 (ChainAt.endAt part_11))

private theorem covered : Covers 300 319 22 7 7 20 1021705 1175472 63128 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (chain_7)))))))

private theorem checked : verify 300 7 22 20 1021705 1175472 63128 20 = true := by
  decide +kernel

theorem closeK7H20B22N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 20 ≤ B.card) (hu : B.card ≤ 22) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 20) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
