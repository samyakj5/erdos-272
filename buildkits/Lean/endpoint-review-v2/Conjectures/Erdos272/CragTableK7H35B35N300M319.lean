module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 35 to 35. -/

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


private theorem part_0 : entry 300 319 35 7 7 35 982820 1130702 100048 254000 137429 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 35 7 7 35 982820 1130702 100048 137429 93101 0 3 744763 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 35 7 7 35 982820 1130702 100048 93101 75582 0 5 613584 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 35 7 7 35 982820 1130702 100048 75582 71006 0 5 553178 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 35 7 7 35 982820 1130702 100048 71006 66278 0 5 536274 0 76923 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 35 7 7 35 982820 1130702 100048 66278 0 0 6 518225 0 38461 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 35 7 7 35 982820 1130702 100048 66278 64650 0 5 477306 38461 76923 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 35 7 7 35 982820 1130702 100048 64650 0 0 6 469764 38461 57692 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 35 7 7 35 982820 1130702 100048 64650 0 0 6 443838 57692 67307 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 35 7 7 35 982820 1130702 100048 64650 0 0 6 429133 67307 76923 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 300 319 35 7 7 35 982820 1130702 100048 64650 57692 76923 :=
  ChainAt.split (mid:=67307) (ChainAt.endAt part_12) (ChainAt.endAt part_13)

private theorem chain_9 : ChainAt 300 319 35 7 7 35 982820 1130702 100048 64650 38461 76923 :=
  ChainAt.split (mid:=57692) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 300 319 35 7 7 35 982820 1130702 100048 66278 0 76923 :=
  ChainAt.split (mid:=38461) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_14 : entry 300 319 35 7 7 35 982820 1130702 100048 71006 66650 0 5 449168 76923 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 35 7 7 35 982820 1130702 100048 66650 65206 0 6 424744 76923 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 35 7 7 35 982820 1130702 100048 65206 63823 0 6 416256 76923 108585 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 35 7 7 35 982820 1130702 100048 63823 0 0 6 407921 76923 108585 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 35 7 7 35 982820 1130702 100048 65206 0 0 6 347386 108585 1000000 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 300 319 35 7 7 35 982820 1130702 100048 65206 76923 1000000 :=
  ChainAt.split (mid:=108585) (ChainAt.cons part_17 (ChainAt.endAt part_18)) (ChainAt.endAt part_19)

private theorem chain_4 : ChainAt 300 319 35 7 7 35 982820 1130702 100048 71006 0 1000000 :=
  ChainAt.split (mid:=76923) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16)))

private theorem covered : Covers 300 319 35 7 7 35 982820 1130702 100048 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 35 35 982820 1130702 100048 20 = true := by
  decide +kernel

theorem closeK7H35B35N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 35 ≤ B.card) (hu : B.card ≤ 35) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 35) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
