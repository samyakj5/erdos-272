module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 7 to 7 and 46 to 47. -/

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


private theorem part_0 : entry 304 309 47 7 7 46 951061 1101922 136561 254000 153836 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 47 7 7 46 951061 1101922 136561 153836 114037 0 4 787773 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 47 7 7 46 951061 1101922 136561 114037 103052 0 5 678722 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 47 7 7 46 951061 1101922 136561 103052 100689 0 5 645369 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 304 309 47 7 7 46 951061 1101922 136561 100689 95120 0 5 637965 0 113592 = true := by
  decide +kernel

private theorem part_7 : entry 304 309 47 7 7 46 951061 1101922 136561 95120 0 0 7 620165 0 56796 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 47 7 7 46 951061 1101922 136561 95120 93641 0 5 579855 56796 113592 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 47 7 7 46 951061 1101922 136561 93641 0 0 7 574132 56796 85194 = true := by
  decide +kernel

private theorem part_12 : entry 304 309 47 7 7 46 951061 1101922 136561 93641 0 0 7 548348 85194 99393 = true := by
  decide +kernel

private theorem part_14 : entry 304 309 47 7 7 46 951061 1101922 136561 93641 0 0 6 533607 99393 106492 = true := by
  decide +kernel

private theorem part_16 : entry 304 309 47 7 7 46 951061 1101922 136561 93641 0 0 5 525664 106492 110042 = true := by
  decide +kernel

private theorem part_17 : entry 304 309 47 7 7 46 951061 1101922 136561 93641 92857 0 5 521530 110042 113592 = true := by
  decide +kernel

private theorem part_18 : entry 304 309 47 7 7 46 951061 1101922 136561 92857 0 0 5 517670 110042 113592 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 93641 106492 113592 :=
  ChainAt.split (mid:=110042) (ChainAt.endAt part_16) (ChainAt.cons part_17 (ChainAt.endAt part_18))

private theorem chain_13 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 93641 99393 113592 :=
  ChainAt.split (mid:=106492) (ChainAt.endAt part_14) (chain_15)

private theorem chain_11 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 93641 85194 113592 :=
  ChainAt.split (mid:=99393) (ChainAt.endAt part_12) (chain_13)

private theorem chain_9 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 93641 56796 113592 :=
  ChainAt.split (mid:=85194) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 95120 0 113592 :=
  ChainAt.split (mid:=56796) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_19 : entry 304 309 47 7 7 46 951061 1101922 136561 100689 96777 0 6 551064 113592 1000000 = true := by
  decide +kernel

private theorem part_21 : entry 304 309 47 7 7 46 951061 1101922 136561 96777 94705 0 6 532651 113592 165359 = true := by
  decide +kernel

private theorem part_24 : entry 304 309 47 7 7 46 951061 1101922 136561 94705 93293 0 7 522561 113592 126533 = true := by
  decide +kernel

private theorem part_26 : entry 304 309 47 7 7 46 951061 1101922 136561 93293 0 0 7 515538 113592 120062 = true := by
  decide +kernel

private theorem part_27 : entry 304 309 47 7 7 46 951061 1101922 136561 93293 0 0 7 507405 120062 126533 = true := by
  decide +kernel

private theorem chain_25 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 93293 113592 126533 :=
  ChainAt.split (mid:=120062) (ChainAt.endAt part_26) (ChainAt.endAt part_27)

private theorem part_28 : entry 304 309 47 7 7 46 951061 1101922 136561 94705 0 0 7 506384 126533 139475 = true := by
  decide +kernel

private theorem chain_23 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 94705 113592 139475 :=
  ChainAt.split (mid:=126533) (ChainAt.cons part_24 (chain_25)) (ChainAt.endAt part_28)

private theorem part_29 : entry 304 309 47 7 7 46 951061 1101922 136561 94705 0 0 7 488242 139475 165359 = true := by
  decide +kernel

private theorem chain_22 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 94705 113592 165359 :=
  ChainAt.split (mid:=139475) (chain_23) (ChainAt.endAt part_29)

private theorem part_30 : entry 304 309 47 7 7 46 951061 1101922 136561 96777 0 0 7 458061 165359 1000000 = true := by
  decide +kernel

private theorem chain_20 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 96777 113592 1000000 :=
  ChainAt.split (mid:=165359) (ChainAt.cons part_21 (chain_22)) (ChainAt.endAt part_30)

private theorem chain_4 : ChainAt 304 309 47 7 7 46 951061 1101922 136561 100689 0 1000000 :=
  ChainAt.split (mid:=113592) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_19 (chain_20))

private theorem covered : Covers 304 309 47 7 7 46 951061 1101922 136561 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 304 7 47 46 951061 1101922 136561 6 = true := by
  decide +kernel

theorem closeK7H46B47N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 46 ≤ B.card) (hu : B.card ≤ 47) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
