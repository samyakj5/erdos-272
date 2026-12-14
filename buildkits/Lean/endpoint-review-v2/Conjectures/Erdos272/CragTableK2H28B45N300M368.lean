module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 2 to 4 and 28 to 45. -/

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


private theorem part_0 : entry 300 368 45 2 4 28 936372 1024347 111590 254000 168011 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 45 2 4 28 936372 1024347 111590 168011 124041 0 2 823117 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 45 2 4 28 936372 1024347 111590 124041 110493 0 2 707724 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 45 2 4 28 936372 1024347 111590 110493 105955 0 2 668144 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 45 2 4 28 936372 1024347 111590 105955 0 0 2 654349 0 120468 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 45 2 4 28 936372 1024347 111590 105955 0 0 2 568096 120468 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 300 368 45 2 4 28 936372 1024347 111590 105955 0 1000000 :=
  ChainAt.split (mid:=120468) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 300 368 45 2 4 28 936372 1024347 111590 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 2 45 28 936372 1024347 111590 69 = true := by
  decide +kernel

theorem closeK2H28B45N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card)
    (hy : Y.card ≤ 4) (hb : 28 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 2) hk hy
    (by decide : 4 < 28) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
