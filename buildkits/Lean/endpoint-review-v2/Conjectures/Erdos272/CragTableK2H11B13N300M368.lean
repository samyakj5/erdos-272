module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 2 to 4 and 11 to 13. -/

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


private theorem part_0 : entry 300 368 13 2 4 11 1032265 1030212 31840 254000 222970 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 13 2 4 11 1032265 1030212 31840 222970 189876 0 2 947728 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 13 2 4 11 1032265 1030212 31840 189876 163214 0 2 874830 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 13 2 4 11 1032265 1030212 31840 163214 135092 0 2 811330 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 368 13 2 4 11 1032265 1030212 31840 135092 108593 0 2 738432 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 13 2 4 11 1032265 1030212 31840 108593 67448 0 2 662404 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 13 2 4 11 1032265 1030212 31840 67448 32290 0 2 522750 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 368 13 2 4 11 1032265 1030212 31840 32290 0 0 2 362723 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 368 13 2 4 11 1032265 1030212 31840 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.endAt part_7)))))))

private theorem checked : verify 300 2 13 11 1032265 1030212 31840 69 = true := by
  decide +kernel

theorem closeK2H11B13N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card)
    (hy : Y.card ≤ 4) (hb : 11 ≤ B.card) (hu : B.card ≤ 13) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 2) hk hy
    (by decide : 4 < 11) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
