module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 13 to 14. -/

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


private theorem part_0 : entry 340 368 14 8 8 13 1053841 1126709 34447 254000 195470 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 14 8 8 13 1053841 1126709 34447 195470 150825 0 2 887574 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 14 8 8 13 1053841 1126709 34447 150825 115011 0 2 780058 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 14 8 8 13 1053841 1126709 34447 115011 80061 0 2 681600 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 14 8 8 13 1053841 1126709 34447 80061 59307 0 2 569236 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 14 8 8 13 1053841 1126709 34447 59307 44202 0 3 490395 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 14 8 8 13 1053841 1126709 34447 44202 32990 0 3 423820 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 14 8 8 13 1053841 1126709 34447 32990 24882 0 3 366597 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 14 8 8 13 1053841 1126709 34447 24882 17476 0 4 318815 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 14 8 8 13 1053841 1126709 34447 17476 7829 2 4 267728 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 14 8 8 13 1053841 1126709 34447 7829 0 2 4 180298 0 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 340 368 14 8 8 13 1053841 1126709 34447 17476 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem covered : Covers 340 368 14 8 8 13 1053841 1126709 34447 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 340 8 14 13 1053841 1126709 34447 29 = true := by
  decide +kernel

theorem closeK8H13B14N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 13 ≤ B.card) (hu : B.card ≤ 14) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 13) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
