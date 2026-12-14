module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 49 to 50. -/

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


private theorem part_0 : entry 340 368 50 8 8 49 958641 1156619 123368 254000 153294 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 50 8 8 49 958641 1156619 123368 153294 112361 0 5 786390 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 50 8 8 49 958641 1156619 123368 112361 98966 0 6 673740 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 50 8 8 49 958641 1156619 123368 98966 95589 0 6 632512 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 50 8 8 49 958641 1156619 123368 95589 91812 0 7 621684 0 107049 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 50 8 8 49 958641 1156619 123368 91812 0 0 8 609344 0 53524 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 50 8 8 49 958641 1156619 123368 91812 89532 0 7 569757 53524 107049 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 50 8 8 49 958641 1156619 123368 89532 0 2 8 560788 53524 80286 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 50 8 8 49 958641 1156619 123368 89532 88038 0 8 535286 80286 107049 = true := by
  decide +kernel

private theorem part_12 : entry 340 368 50 8 8 49 958641 1156619 123368 88038 0 2 8 528621 80286 107049 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 340 368 50 8 8 49 958641 1156619 123368 89532 80286 107049 :=
  ChainAt.cons part_11 (ChainAt.endAt part_12)

private theorem chain_9 : ChainAt 340 368 50 8 8 49 958641 1156619 123368 89532 53524 107049 :=
  ChainAt.split (mid:=80286) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 340 368 50 8 8 49 958641 1156619 123368 91812 0 107049 :=
  ChainAt.split (mid:=53524) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_13 : entry 340 368 50 8 8 49 958641 1156619 123368 95589 91264 0 7 534314 107049 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 340 368 50 8 8 49 958641 1156619 123368 91264 89854 0 7 513394 107049 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 340 368 50 8 8 49 958641 1156619 123368 89854 88297 0 7 506335 107049 153342 = true := by
  decide +kernel

private theorem part_18 : entry 340 368 50 8 8 49 958641 1156619 123368 88297 0 0 8 498391 107049 130195 = true := by
  decide +kernel

private theorem part_19 : entry 340 368 50 8 8 49 958641 1156619 123368 88297 0 0 8 464813 130195 153342 = true := by
  decide +kernel

private theorem chain_17 : ChainAt 340 368 50 8 8 49 958641 1156619 123368 88297 107049 153342 :=
  ChainAt.split (mid:=130195) (ChainAt.endAt part_18) (ChainAt.endAt part_19)

private theorem part_20 : entry 340 368 50 8 8 49 958641 1156619 123368 89854 0 0 8 432803 153342 1000000 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 340 368 50 8 8 49 958641 1156619 123368 89854 107049 1000000 :=
  ChainAt.split (mid:=153342) (ChainAt.cons part_16 (chain_17)) (ChainAt.endAt part_20)

private theorem chain_4 : ChainAt 340 368 50 8 8 49 958641 1156619 123368 95589 0 1000000 :=
  ChainAt.split (mid:=107049) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_13 (ChainAt.cons part_14 (chain_15)))

private theorem covered : Covers 340 368 50 8 8 49 958641 1156619 123368 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 340 8 50 49 958641 1156619 123368 29 = true := by
  decide +kernel

theorem closeK8H49B50N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 49 ≤ B.card) (hu : B.card ≤ 50) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 49) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
