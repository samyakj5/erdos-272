module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 7 to 7 and 38 to 39. -/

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


private theorem part_0 : entry 304 309 39 7 7 38 973464 1107343 114399 254000 139701 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 39 7 7 38 973464 1107343 114399 139701 97397 0 4 750866 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 39 7 7 38 973464 1107343 114399 97397 82420 0 5 627504 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 39 7 7 38 973464 1107343 114399 82420 78674 0 5 577512 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 304 309 39 7 7 38 973464 1107343 114399 78674 73545 0 5 564312 0 86085 = true := by
  decide +kernel

private theorem part_7 : entry 304 309 39 7 7 38 973464 1107343 114399 73545 0 0 7 545718 0 43042 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 39 7 7 38 973464 1107343 114399 73545 71998 0 5 504578 43042 86085 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 39 7 7 38 973464 1107343 114399 71998 0 0 7 497775 43042 64563 = true := by
  decide +kernel

private theorem part_11 : entry 304 309 39 7 7 38 973464 1107343 114399 71998 0 0 5 471673 64563 86085 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 304 309 39 7 7 38 973464 1107343 114399 71998 43042 86085 :=
  ChainAt.split (mid:=64563) (ChainAt.endAt part_10) (ChainAt.endAt part_11)

private theorem chain_6 : ChainAt 304 309 39 7 7 38 973464 1107343 114399 73545 0 86085 :=
  ChainAt.split (mid:=43042) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_12 : entry 304 309 39 7 7 38 973464 1107343 114399 78674 74377 0 6 476636 86085 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 304 309 39 7 7 38 973464 1107343 114399 74377 73033 0 6 453766 86085 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 304 309 39 7 7 38 973464 1107343 114399 73033 71779 0 6 446313 86085 122368 = true := by
  decide +kernel

private theorem part_16 : entry 304 309 39 7 7 38 973464 1107343 114399 71779 0 0 6 439215 86085 122368 = true := by
  decide +kernel

private theorem part_17 : entry 304 309 39 7 7 38 973464 1107343 114399 73033 0 0 7 375442 122368 1000000 = true := by
  decide +kernel

private theorem chain_14 : ChainAt 304 309 39 7 7 38 973464 1107343 114399 73033 86085 1000000 :=
  ChainAt.split (mid:=122368) (ChainAt.cons part_15 (ChainAt.endAt part_16)) (ChainAt.endAt part_17)

private theorem chain_4 : ChainAt 304 309 39 7 7 38 973464 1107343 114399 78674 0 1000000 :=
  ChainAt.split (mid:=86085) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_12 (ChainAt.cons part_13 (chain_14)))

private theorem covered : Covers 304 309 39 7 7 38 973464 1107343 114399 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 304 7 39 38 973464 1107343 114399 6 = true := by
  decide +kernel

theorem closeK7H38B39N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 38 ≤ B.card) (hu : B.card ≤ 39) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 38) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
