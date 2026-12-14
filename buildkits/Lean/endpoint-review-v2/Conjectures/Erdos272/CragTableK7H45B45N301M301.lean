module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 301 through 301, with avoiders of sizes 7 to 7 and 45 to 45. -/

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


private theorem part_0 : entry 301 301 45 7 7 45 954178 1093475 134259 254000 151722 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 301 301 45 7 7 45 954178 1093475 134259 151722 111255 0 4 782365 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 301 301 45 7 7 45 954178 1093475 134259 111255 99856 0 5 670433 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 301 301 45 7 7 45 954178 1093475 134259 99856 97477 0 6 635335 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 301 301 45 7 7 45 954178 1093475 134259 97477 90620 0 6 627761 0 109458 = true := by
  decide +kernel

private theorem part_7 : entry 301 301 45 7 7 45 954178 1093475 134259 90620 0 0 7 605398 0 54729 = true := by
  decide +kernel

private theorem part_8 : entry 301 301 45 7 7 45 954178 1093475 134259 90620 0 0 6 564045 54729 109458 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 301 301 45 7 7 45 954178 1093475 134259 90620 0 109458 :=
  ChainAt.split (mid:=54729) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 301 301 45 7 7 45 954178 1093475 134259 97477 93300 0 6 540546 109458 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 301 301 45 7 7 45 954178 1093475 134259 93300 91161 0 7 520549 109458 158876 = true := by
  decide +kernel

private theorem part_14 : entry 301 301 45 7 7 45 954178 1093475 134259 91161 89748 0 7 509918 109458 121812 = true := by
  decide +kernel

private theorem part_15 : entry 301 301 45 7 7 45 954178 1093475 134259 89748 0 0 7 502737 109458 121812 = true := by
  decide +kernel

private theorem part_16 : entry 301 301 45 7 7 45 954178 1093475 134259 91161 89464 0 7 493736 121812 134167 = true := by
  decide +kernel

private theorem part_17 : entry 301 301 45 7 7 45 954178 1093475 134259 89464 0 0 7 484410 121812 134167 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 301 301 45 7 7 45 954178 1093475 134259 91161 109458 134167 :=
  ChainAt.split (mid:=121812) (ChainAt.cons part_14 (ChainAt.endAt part_15)) (ChainAt.cons part_16 (ChainAt.endAt part_17))

private theorem part_18 : entry 301 301 45 7 7 45 954178 1093475 134259 91161 0 0 7 475600 134167 158876 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 301 301 45 7 7 45 954178 1093475 134259 91161 109458 158876 :=
  ChainAt.split (mid:=134167) (chain_13) (ChainAt.endAt part_18)

private theorem part_19 : entry 301 301 45 7 7 45 954178 1093475 134259 93300 0 0 7 446270 158876 1000000 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 301 301 45 7 7 45 954178 1093475 134259 93300 109458 1000000 :=
  ChainAt.split (mid:=158876) (ChainAt.cons part_11 (chain_12)) (ChainAt.endAt part_19)

private theorem chain_4 : ChainAt 301 301 45 7 7 45 954178 1093475 134259 97477 0 1000000 :=
  ChainAt.split (mid:=109458) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (chain_10))

private theorem covered : Covers 301 301 45 7 7 45 954178 1093475 134259 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 301 7 45 45 954178 1093475 134259 1 = true := by
  decide +kernel

theorem closeK7H45B45N301M301 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 301 ≤ n) (hm : n ≤ 301) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 45 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 301) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 45) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
