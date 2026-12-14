module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 22 to 25. -/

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


private theorem part_0 : entry 340 368 25 8 8 22 1023570 1232131 62632 254000 149657 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 25 8 8 22 1023570 1232131 62632 149657 93570 0 2 777045 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 25 8 8 22 1023570 1232131 62632 93570 62861 0 4 615119 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 25 8 8 22 1023570 1232131 62632 62861 47797 0 4 504776 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 25 8 8 22 1023570 1232131 62632 47797 40378 0 5 440585 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 25 8 8 22 1023570 1232131 62632 40378 35713 0 5 405220 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 25 8 8 22 1023570 1232131 62632 35713 31447 2 5 381292 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 25 8 8 22 1023570 1232131 62632 31447 26104 2 5 358001 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 25 8 8 22 1023570 1232131 62632 26104 0 2 5 326469 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 25 8 8 22 1023570 1232131 62632 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.endAt part_8))))))))

private theorem checked : verify 340 8 25 22 1023570 1232131 62632 29 = true := by
  decide +kernel

theorem closeK8H22B25N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 22 ≤ B.card) (hu : B.card ≤ 25) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 22) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
