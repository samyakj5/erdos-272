module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 40 to 41. -/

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


private theorem part_0 : entry 300 303 41 7 7 40 965502 1122047 122188 254000 145020 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 41 7 7 40 965502 1122047 122188 145020 104335 0 4 764964 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 41 7 7 40 965502 1122047 122188 104335 91377 0 5 649353 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 41 7 7 40 965502 1122047 122188 91377 87827 0 6 607907 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 41 7 7 40 965502 1122047 122188 87827 82479 0 5 596047 0 97293 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 41 7 7 40 965502 1122047 122188 82479 0 0 7 577718 0 48646 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 41 7 7 40 965502 1122047 122188 82479 81214 0 5 536739 48646 97293 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 41 7 7 40 965502 1122047 122188 81214 0 0 7 531491 48646 72969 = true := by
  decide +kernel

private theorem part_12 : entry 300 303 41 7 7 40 965502 1122047 122188 81214 0 0 6 505538 72969 85131 = true := by
  decide +kernel

private theorem part_14 : entry 300 303 41 7 7 40 965502 1122047 122188 81214 0 0 6 490761 85131 91212 = true := by
  decide +kernel

private theorem part_15 : entry 300 303 41 7 7 40 965502 1122047 122188 81214 79789 0 6 482814 91212 97293 = true := by
  decide +kernel

private theorem part_16 : entry 300 303 41 7 7 40 965502 1122047 122188 79789 0 0 6 475403 91212 97293 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 81214 85131 97293 :=
  ChainAt.split (mid:=91212) (ChainAt.endAt part_14) (ChainAt.cons part_15 (ChainAt.endAt part_16))

private theorem chain_11 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 81214 72969 97293 :=
  ChainAt.split (mid:=85131) (ChainAt.endAt part_12) (chain_13)

private theorem chain_9 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 81214 48646 97293 :=
  ChainAt.split (mid:=72969) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 82479 0 97293 :=
  ChainAt.split (mid:=48646) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_17 : entry 300 303 41 7 7 40 965502 1122047 122188 87827 83317 0 6 508289 97293 1000000 = true := by
  decide +kernel

private theorem part_18 : entry 300 303 41 7 7 40 965502 1122047 122188 83317 82042 0 6 485527 97293 1000000 = true := by
  decide +kernel

private theorem part_20 : entry 300 303 41 7 7 40 965502 1122047 122188 82042 80682 0 6 478844 97293 138820 = true := by
  decide +kernel

private theorem part_23 : entry 300 303 41 7 7 40 965502 1122047 122188 80682 0 0 6 471583 97293 107674 = true := by
  decide +kernel

private theorem part_24 : entry 300 303 41 7 7 40 965502 1122047 122188 80682 0 0 6 455934 107674 118056 = true := by
  decide +kernel

private theorem chain_22 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 80682 97293 118056 :=
  ChainAt.split (mid:=107674) (ChainAt.endAt part_23) (ChainAt.endAt part_24)

private theorem part_25 : entry 300 303 41 7 7 40 965502 1122047 122188 80682 0 0 6 438492 118056 138820 = true := by
  decide +kernel

private theorem chain_21 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 80682 97293 138820 :=
  ChainAt.split (mid:=118056) (chain_22) (ChainAt.endAt part_25)

private theorem part_26 : entry 300 303 41 7 7 40 965502 1122047 122188 82042 0 0 6 406349 138820 1000000 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 82042 97293 1000000 :=
  ChainAt.split (mid:=138820) (ChainAt.cons part_20 (chain_21)) (ChainAt.endAt part_26)

private theorem chain_4 : ChainAt 300 303 41 7 7 40 965502 1122047 122188 87827 0 1000000 :=
  ChainAt.split (mid:=97293) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19)))

private theorem covered : Covers 300 303 41 7 7 40 965502 1122047 122188 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 41 40 965502 1122047 122188 4 = true := by
  decide +kernel

theorem closeK7H40B41N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 40 ≤ B.card) (hu : B.card ≤ 41) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
