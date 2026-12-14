module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 36 to 39. -/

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


private theorem part_0 : entry 320 339 39 8 8 36 980791 1149582 104967 254000 152183 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 39 8 8 36 980791 1149582 104967 152183 106073 0 4 783547 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 39 8 8 36 980791 1149582 104967 106073 88005 0 5 654712 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 39 8 8 36 980791 1149582 104967 88005 81432 0 6 596647 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 39 8 8 36 980791 1149582 104967 81432 79352 0 6 574060 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 39 8 8 36 980791 1149582 104967 79352 76240 0 6 566724 0 86905 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 39 8 8 36 980791 1149582 104967 76240 64892 2 7 555566 0 43452 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 39 8 8 36 980791 1149582 104967 64892 0 2 7 512813 0 43452 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 39 8 8 36 980791 1149582 104967 76240 72008 2 6 515768 43452 86905 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 39 8 8 36 980791 1149582 104967 72008 67942 2 6 497360 43452 86905 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 39 8 8 36 980791 1149582 104967 67942 64691 2 6 478935 43452 86905 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 39 8 8 36 980791 1149582 104967 64691 62089 2 6 463617 43452 86905 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 39 8 8 36 980791 1149582 104967 62089 60058 2 6 450940 43452 86905 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 39 8 8 36 980791 1149582 104967 60058 58583 2 6 440761 43452 86905 = true := by
  decide +kernel

private theorem part_16 : entry 320 339 39 8 8 36 980791 1149582 104967 58583 57322 2 6 433201 43452 86905 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 39 8 8 36 980791 1149582 104967 57322 0 2 6 426618 43452 65178 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 39 8 8 36 980791 1149582 104967 57322 0 2 6 389729 65178 86905 = true := by
  decide +kernel

private theorem chain_17 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 57322 43452 86905 :=
  ChainAt.split (mid:=65178) (ChainAt.endAt part_18) (ChainAt.endAt part_19)

private theorem chain_11 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 72008 43452 86905 :=
  ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (chain_17))))))

private theorem chain_7 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 76240 0 86905 :=
  ChainAt.split (mid:=43452) (ChainAt.cons part_8 (ChainAt.endAt part_9)) (ChainAt.cons part_10 (chain_11))

private theorem part_20 : entry 320 339 39 8 8 36 980791 1149582 104967 79352 75526 0 6 479020 86905 1000000 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 39 8 8 36 980791 1149582 104967 75526 74163 0 6 458813 86905 1000000 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 39 8 8 36 980791 1149582 104967 74163 71612 2 6 451341 86905 124124 = true := by
  decide +kernel

private theorem part_24 : entry 320 339 39 8 8 36 980791 1149582 104967 71612 69221 2 6 436924 86905 124124 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 39 8 8 36 980791 1149582 104967 69221 67312 2 6 422845 86905 124124 = true := by
  decide +kernel

private theorem part_26 : entry 320 339 39 8 8 36 980791 1149582 104967 67312 65885 2 6 411161 86905 124124 = true := by
  decide +kernel

private theorem part_28 : entry 320 339 39 8 8 36 980791 1149582 104967 65885 61302 2 7 402141 86905 105514 = true := by
  decide +kernel

private theorem part_29 : entry 320 339 39 8 8 36 980791 1149582 104967 61302 57631 2 7 371221 86905 105514 = true := by
  decide +kernel

private theorem part_30 : entry 320 339 39 8 8 36 980791 1149582 104967 57631 0 2 7 343748 86905 105514 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 39 8 8 36 980791 1149582 104967 65885 0 2 7 361129 105514 124124 = true := by
  decide +kernel

private theorem chain_27 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 65885 86905 124124 :=
  ChainAt.split (mid:=105514) (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.endAt part_30))) (ChainAt.endAt part_31)

private theorem chain_23 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 74163 86905 124124 :=
  ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (chain_27))))

private theorem part_32 : entry 320 339 39 8 8 36 980791 1149582 104967 74163 68797 0 7 380066 124124 1000000 = true := by
  decide +kernel

private theorem part_33 : entry 320 339 39 8 8 36 980791 1149582 104967 68797 0 2 7 333242 124124 1000000 = true := by
  decide +kernel

private theorem chain_32 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 74163 124124 1000000 :=
  ChainAt.cons part_32 (ChainAt.endAt part_33)

private theorem chain_22 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 74163 86905 1000000 :=
  ChainAt.split (mid:=124124) (chain_23) (chain_32)

private theorem chain_5 : ChainAt 320 339 39 8 8 36 980791 1149582 104967 79352 0 1000000 :=
  ChainAt.split (mid:=86905) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_20 (ChainAt.cons part_21 (chain_22)))

private theorem covered : Covers 320 339 39 8 8 36 980791 1149582 104967 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 320 8 39 36 980791 1149582 104967 20 = true := by
  decide +kernel

theorem closeK8H36B39N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 36 ≤ B.card) (hu : B.card ≤ 39) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
