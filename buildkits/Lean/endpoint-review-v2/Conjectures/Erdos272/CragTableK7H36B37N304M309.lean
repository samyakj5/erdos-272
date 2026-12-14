module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 7 to 7 and 36 to 37. -/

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


private theorem part_0 : entry 304 309 37 7 7 36 979172 1124515 108754 254000 139140 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 37 7 7 36 979172 1124515 108754 139140 92918 0 4 749364 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 37 7 7 36 979172 1124515 108754 92918 76859 0 5 612984 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 37 7 7 36 979172 1124515 108754 76859 72876 0 5 557804 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 304 309 37 7 7 36 979172 1124515 108754 72876 67887 0 5 543246 0 79139 = true := by
  decide +kernel

private theorem part_7 : entry 304 309 37 7 7 36 979172 1124515 108754 67887 0 0 7 524437 0 39569 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 37 7 7 36 979172 1124515 108754 67887 0 0 5 483330 39569 79139 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 304 309 37 7 7 36 979172 1124515 108754 67887 0 79139 :=
  ChainAt.split (mid:=39569) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 304 309 37 7 7 36 979172 1124515 108754 72876 68528 0 6 455956 79139 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 37 7 7 36 979172 1124515 108754 68528 67113 0 6 431897 79139 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 304 309 37 7 7 36 979172 1124515 108754 67113 0 0 6 423702 79139 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 304 309 37 7 7 36 979172 1124515 108754 72876 0 1000000 :=
  ChainAt.split (mid:=79139) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.endAt part_11)))

private theorem covered : Covers 304 309 37 7 7 36 979172 1124515 108754 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 304 7 37 36 979172 1124515 108754 6 = true := by
  decide +kernel

theorem closeK7H36B37N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 37) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
