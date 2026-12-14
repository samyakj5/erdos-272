module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 34 to 34. -/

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


private theorem part_0 : entry 300 319 34 7 7 34 985745 1139247 97267 254000 134807 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 34 7 7 34 985745 1139247 97267 134807 91285 0 4 737656 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 34 7 7 34 985745 1139247 97267 91285 72924 0 5 607603 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 34 7 7 34 985745 1139247 97267 72924 68045 0 5 543423 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 34 7 7 34 985745 1139247 97267 68045 66673 0 5 525043 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 34 7 7 34 985745 1139247 97267 66673 62957 0 5 519757 0 71833 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 34 7 7 34 985745 1139247 97267 62957 0 0 6 505159 0 35916 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 34 7 7 34 985745 1139247 97267 62957 61522 0 5 465027 35916 71833 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 34 7 7 34 985745 1139247 97267 61522 0 0 6 458233 35916 53874 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 34 7 7 34 985745 1139247 97267 61522 0 0 5 433031 53874 71833 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 300 319 34 7 7 34 985745 1139247 97267 61522 35916 71833 :=
  ChainAt.split (mid:=53874) (ChainAt.endAt part_11) (ChainAt.endAt part_12)

private theorem chain_7 : ChainAt 300 319 34 7 7 34 985745 1139247 97267 62957 0 71833 :=
  ChainAt.split (mid:=35916) (ChainAt.endAt part_8) (ChainAt.cons part_9 (chain_10))

private theorem part_13 : entry 300 319 34 7 7 34 985745 1139247 97267 66673 63322 0 5 433198 71833 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 34 7 7 34 985745 1139247 97267 63322 61425 0 5 413962 71833 103854 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 34 7 7 34 985745 1139247 97267 61425 0 0 6 402572 71833 103854 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 34 7 7 34 985745 1139247 97267 63322 0 0 6 344603 103854 1000000 = true := by
  decide +kernel

private theorem chain_14 : ChainAt 300 319 34 7 7 34 985745 1139247 97267 63322 71833 1000000 :=
  ChainAt.split (mid:=103854) (ChainAt.cons part_15 (ChainAt.endAt part_16)) (ChainAt.endAt part_17)

private theorem chain_5 : ChainAt 300 319 34 7 7 34 985745 1139247 97267 66673 0 1000000 :=
  ChainAt.split (mid:=71833) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_13 (chain_14))

private theorem covered : Covers 300 319 34 7 7 34 985745 1139247 97267 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 7 34 34 985745 1139247 97267 20 = true := by
  decide +kernel

theorem closeK7H34B34N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 34 ≤ B.card) (hu : B.card ≤ 34) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 34) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
