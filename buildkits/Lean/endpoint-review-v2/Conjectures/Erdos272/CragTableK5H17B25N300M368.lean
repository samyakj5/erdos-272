module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 5 to 5 and 17 to 25. -/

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


private theorem part_0 : entry 300 368 25 5 5 17 1007246 1094681 62632 254000 168726 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 25 5 5 17 1007246 1094681 62632 168726 108394 0 2 824860 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 25 5 5 17 1007246 1094681 62632 108394 65245 0 2 661799 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 25 5 5 17 1007246 1094681 62632 65245 48263 0 2 514197 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 368 25 5 5 17 1007246 1094681 62632 48263 41907 0 2 442711 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 25 5 5 17 1007246 1094681 62632 41907 39418 0 2 412758 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 25 5 5 17 1007246 1094681 62632 39418 0 0 3 400414 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 368 25 5 5 17 1007246 1094681 62632 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.endAt part_6))))))

private theorem checked : verify 300 5 25 17 1007246 1094681 62632 69 = true := by
  decide +kernel

theorem closeK5H17B25N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 5 ≤ Y.card)
    (hy : Y.card ≤ 5) (hb : 17 ≤ B.card) (hu : B.card ≤ 25) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 5) hk hy
    (by decide : 5 < 17) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
