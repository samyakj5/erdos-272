module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 5 to 5 and 11 to 16. -/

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


private theorem part_0 : entry 300 368 16 5 5 11 1034960 1004947 39638 254000 232497 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 16 5 5 11 1034960 1004947 39638 232497 207063 0 2 967693 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 16 5 5 11 1034960 1004947 39638 207063 185630 0 2 913418 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 16 5 5 11 1034960 1004947 39638 185630 169242 0 2 865031 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 368 16 5 5 11 1034960 1004947 39638 169242 149975 0 2 826115 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 16 5 5 11 1034960 1004947 39638 149975 133105 0 2 777867 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 16 5 5 11 1034960 1004947 39638 133105 115825 0 2 733006 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 368 16 5 5 11 1034960 1004947 39638 115825 85786 0 2 683996 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 368 16 5 5 11 1034960 1004947 39638 85786 55245 0 2 589119 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 368 16 5 5 11 1034960 1004947 39638 55245 33187 0 2 473420 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 368 16 5 5 11 1034960 1004947 39638 33187 18804 0 2 367680 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 368 16 5 5 11 1034960 1004947 39638 18804 9597 0 2 277590 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 368 16 5 5 11 1034960 1004947 39638 9597 0 0 3 199263 0 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 368 16 5 5 11 1034960 1004947 39638 55245 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem covered : Covers 300 368 16 5 5 11 1034960 1004947 39638 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 5 16 11 1034960 1004947 39638 69 = true := by
  decide +kernel

theorem closeK5H11B16N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 5 ≤ Y.card)
    (hy : Y.card ≤ 5) (hb : 11 ≤ B.card) (hu : B.card ≤ 16) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 5) hk hy
    (by decide : 5 < 11) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
