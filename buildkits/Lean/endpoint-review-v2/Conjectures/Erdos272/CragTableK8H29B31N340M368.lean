module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 29 to 31. -/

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


private theorem part_0 : entry 340 368 31 8 8 29 1007496 1242476 77630 254000 138369 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 31 8 8 29 1007496 1242476 77630 138369 86317 0 3 747294 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 31 8 8 29 1007496 1242476 77630 86317 62203 0 5 590930 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 31 8 8 29 1007496 1242476 77630 62203 51933 0 5 502145 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 31 8 8 29 1007496 1242476 77630 51933 48402 0 6 459111 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 31 8 8 29 1007496 1242476 77630 48402 47180 0 6 443344 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 31 8 8 29 1007496 1242476 77630 47180 0 2 6 437754 0 49645 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 31 8 8 29 1007496 1242476 77630 47180 0 2 6 356121 49645 1000000 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 340 368 31 8 8 29 1007496 1242476 77630 47180 0 1000000 :=
  ChainAt.split (mid:=49645) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem covered : Covers 340 368 31 8 8 29 1007496 1242476 77630 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 340 8 31 29 1007496 1242476 77630 29 = true := by
  decide +kernel

theorem closeK8H29B31N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 29 ≤ B.card) (hu : B.card ≤ 31) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 29) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
