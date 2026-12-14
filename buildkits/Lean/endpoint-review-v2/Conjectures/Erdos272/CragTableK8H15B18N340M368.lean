module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 15 to 18. -/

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


private theorem part_0 : entry 340 368 18 8 8 15 1042713 1150203 44800 254000 181889 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 18 8 8 15 1042713 1150203 44800 181889 129297 0 2 856303 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 18 8 8 15 1042713 1150203 44800 129297 96226 0 2 722492 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 18 8 8 15 1042713 1150203 44800 96226 70549 0 3 623741 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 18 8 8 15 1042713 1150203 44800 70549 53848 0 3 534556 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 18 8 8 15 1042713 1150203 44800 53848 43415 0 3 467438 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 18 8 8 15 1042713 1150203 44800 43415 36050 0 4 420060 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 18 8 8 15 1042713 1150203 44800 36050 29915 0 4 383071 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 18 8 8 15 1042713 1150203 44800 29915 25654 0 4 349254 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 18 8 8 15 1042713 1150203 44800 25654 20616 2 4 323672 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 18 8 8 15 1042713 1150203 44800 20616 13641 2 4 290500 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 18 8 8 15 1042713 1150203 44800 13641 4333 2 5 236924 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 340 368 18 8 8 15 1042713 1150203 44800 4333 0 2 5 134986 0 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 340 368 18 8 8 15 1042713 1150203 44800 25654 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem covered : Covers 340 368 18 8 8 15 1042713 1150203 44800 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 340 8 18 15 1042713 1150203 44800 29 = true := by
  decide +kernel

theorem closeK8H15B18N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 15 ≤ B.card) (hu : B.card ≤ 18) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 15) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
