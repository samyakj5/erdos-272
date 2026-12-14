module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 44 to 44. -/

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


private theorem part_0 : entry 300 303 44 7 7 44 956992 1099002 130651 254000 149544 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 44 7 7 44 956992 1099002 130651 149544 108581 0 4 776753 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 44 7 7 44 956992 1099002 130651 108581 97649 0 5 662367 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 44 7 7 44 956992 1099002 130651 97649 95058 0 6 628311 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 44 7 7 44 956992 1099002 130651 95058 89563 0 5 619964 0 106374 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 44 7 7 44 956992 1099002 130651 89563 0 0 7 601876 0 53187 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 44 7 7 44 956992 1099002 130651 89563 88026 0 5 561206 53187 106374 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 44 7 7 44 956992 1099002 130651 88026 0 0 7 555078 53187 79780 = true := by
  decide +kernel

private theorem part_12 : entry 300 303 44 7 7 44 956992 1099002 130651 88026 0 0 7 529106 79780 93077 = true := by
  decide +kernel

private theorem part_14 : entry 300 303 44 7 7 44 956992 1099002 130651 88026 0 0 6 514279 93077 99725 = true := by
  decide +kernel

private theorem part_16 : entry 300 303 44 7 7 44 956992 1099002 130651 88026 0 0 6 506295 99725 103049 = true := by
  decide +kernel

private theorem part_17 : entry 300 303 44 7 7 44 956992 1099002 130651 88026 0 0 7 502142 103049 106374 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 88026 99725 106374 :=
  ChainAt.split (mid:=103049) (ChainAt.endAt part_16) (ChainAt.endAt part_17)

private theorem chain_13 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 88026 93077 106374 :=
  ChainAt.split (mid:=99725) (ChainAt.endAt part_14) (chain_15)

private theorem chain_11 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 88026 79780 106374 :=
  ChainAt.split (mid:=93077) (ChainAt.endAt part_12) (chain_13)

private theorem chain_9 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 88026 53187 106374 :=
  ChainAt.split (mid:=79780) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 89563 0 106374 :=
  ChainAt.split (mid:=53187) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_18 : entry 300 303 44 7 7 44 956992 1099002 130651 95058 90803 0 6 532555 106374 1000000 = true := by
  decide +kernel

private theorem part_20 : entry 300 303 44 7 7 44 956992 1099002 130651 90803 88662 0 7 511927 106374 154192 = true := by
  decide +kernel

private theorem part_23 : entry 300 303 44 7 7 44 956992 1099002 130651 88662 87173 0 7 501136 106374 118328 = true := by
  decide +kernel

private theorem part_24 : entry 300 303 44 7 7 44 956992 1099002 130651 87173 0 0 7 493452 106374 118328 = true := by
  decide +kernel

private theorem part_25 : entry 300 303 44 7 7 44 956992 1099002 130651 88662 0 0 7 484972 118328 130283 = true := by
  decide +kernel

private theorem chain_22 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 88662 106374 130283 :=
  ChainAt.split (mid:=118328) (ChainAt.cons part_23 (ChainAt.endAt part_24)) (ChainAt.endAt part_25)

private theorem part_26 : entry 300 303 44 7 7 44 956992 1099002 130651 88662 0 0 7 466868 130283 154192 = true := by
  decide +kernel

private theorem chain_21 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 88662 106374 154192 :=
  ChainAt.split (mid:=130283) (chain_22) (ChainAt.endAt part_26)

private theorem part_27 : entry 300 303 44 7 7 44 956992 1099002 130651 90803 0 0 7 437889 154192 1000000 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 90803 106374 1000000 :=
  ChainAt.split (mid:=154192) (ChainAt.cons part_20 (chain_21)) (ChainAt.endAt part_27)

private theorem chain_4 : ChainAt 300 303 44 7 7 44 956992 1099002 130651 95058 0 1000000 :=
  ChainAt.split (mid:=106374) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_18 (chain_19))

private theorem covered : Covers 300 303 44 7 7 44 956992 1099002 130651 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 44 44 956992 1099002 130651 4 = true := by
  decide +kernel

theorem closeK7H44B44N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 44 ≤ B.card) (hu : B.card ≤ 44) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
