module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 36 to 40. -/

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


private theorem part_0 : entry 340 368 40 8 8 36 983967 1187026 99627 254000 146672 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 40 8 8 36 983967 1187026 99627 146672 100307 0 4 769290 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 40 8 8 36 983967 1187026 99627 100307 81954 0 4 636760 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 40 8 8 36 983967 1187026 99627 81954 74916 0 6 575887 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 40 8 8 36 983967 1187026 99627 74916 72743 0 6 550750 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 40 8 8 36 983967 1187026 99627 72743 69898 0 6 542753 0 78981 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 40 8 8 36 983967 1187026 99627 69898 0 2 7 532099 0 39490 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 40 8 8 36 983967 1187026 99627 69898 64712 2 6 492459 39490 78981 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 40 8 8 36 983967 1187026 99627 64712 60229 2 6 468768 39490 78981 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 40 8 8 36 983967 1187026 99627 60229 0 2 6 447170 39490 78981 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 340 368 40 8 8 36 983967 1187026 99627 64712 39490 78981 :=
  ChainAt.cons part_10 (ChainAt.endAt part_11)

private theorem chain_7 : ChainAt 340 368 40 8 8 36 983967 1187026 99627 69898 0 78981 :=
  ChainAt.split (mid:=39490) (ChainAt.endAt part_8) (ChainAt.cons part_9 (chain_10))

private theorem part_12 : entry 340 368 40 8 8 36 983967 1187026 99627 72743 68889 0 6 455475 78981 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 340 368 40 8 8 36 983967 1187026 99627 68889 67548 0 6 434213 78981 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 340 368 40 8 8 36 983967 1187026 99627 67548 64256 2 6 426507 78981 112347 = true := by
  decide +kernel

private theorem part_16 : entry 340 368 40 8 8 36 983967 1187026 99627 64256 0 2 6 406815 78981 112347 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 340 368 40 8 8 36 983967 1187026 99627 67548 78981 112347 :=
  ChainAt.cons part_15 (ChainAt.endAt part_16)

private theorem part_17 : entry 340 368 40 8 8 36 983967 1187026 99627 67548 0 0 7 356762 112347 1000000 = true := by
  decide +kernel

private theorem chain_14 : ChainAt 340 368 40 8 8 36 983967 1187026 99627 67548 78981 1000000 :=
  ChainAt.split (mid:=112347) (chain_15) (ChainAt.endAt part_17)

private theorem chain_5 : ChainAt 340 368 40 8 8 36 983967 1187026 99627 72743 0 1000000 :=
  ChainAt.split (mid:=78981) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_12 (ChainAt.cons part_13 (chain_14)))

private theorem covered : Covers 340 368 40 8 8 36 983967 1187026 99627 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 340 8 40 36 983967 1187026 99627 29 = true := by
  decide +kernel

theorem closeK8H36B40N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 36 ≤ B.card) (hu : B.card ≤ 40) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
