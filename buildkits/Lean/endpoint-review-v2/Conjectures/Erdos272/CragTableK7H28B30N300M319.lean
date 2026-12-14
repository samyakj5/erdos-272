module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 28 to 30. -/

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


private theorem part_0 : entry 300 319 30 7 7 28 997555 1166091 86044 254000 141961 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 30 7 7 28 997555 1166091 86044 141961 91101 0 3 756889 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 30 7 7 28 997555 1166091 86044 91101 69213 0 4 606993 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 30 7 7 28 997555 1166091 86044 69213 60279 0 5 529502 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 30 7 7 28 997555 1166091 86044 60279 57409 0 5 494370 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 30 7 7 28 997555 1166091 86044 57409 54288 0 5 482538 0 61148 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 30 7 7 28 997555 1166091 86044 54288 0 0 5 469330 0 30574 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 30 7 7 28 997555 1166091 86044 54288 52136 0 5 430063 30574 61148 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 30 7 7 28 997555 1166091 86044 52136 0 0 5 419046 30574 45861 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 30 7 7 28 997555 1166091 86044 52136 0 0 5 394051 45861 61148 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 300 319 30 7 7 28 997555 1166091 86044 52136 30574 61148 :=
  ChainAt.split (mid:=45861) (ChainAt.endAt part_11) (ChainAt.endAt part_12)

private theorem chain_7 : ChainAt 300 319 30 7 7 28 997555 1166091 86044 54288 0 61148 :=
  ChainAt.split (mid:=30574) (ChainAt.endAt part_8) (ChainAt.cons part_9 (chain_10))

private theorem part_13 : entry 300 319 30 7 7 28 997555 1166091 86044 57409 53524 0 5 397768 61148 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 30 7 7 28 997555 1166091 86044 53524 51915 0 5 373576 61148 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 30 7 7 28 997555 1166091 86044 51915 0 0 5 362984 61148 85507 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 30 7 7 28 997555 1166091 86044 51915 0 0 6 298502 85507 1000000 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 300 319 30 7 7 28 997555 1166091 86044 51915 61148 1000000 :=
  ChainAt.split (mid:=85507) (ChainAt.endAt part_16) (ChainAt.endAt part_17)

private theorem chain_5 : ChainAt 300 319 30 7 7 28 997555 1166091 86044 57409 0 1000000 :=
  ChainAt.split (mid:=61148) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_13 (ChainAt.cons part_14 (chain_15)))

private theorem covered : Covers 300 319 30 7 7 28 997555 1166091 86044 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 7 30 28 997555 1166091 86044 20 = true := by
  decide +kernel

theorem closeK7H28B30N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 28 ≤ B.card) (hu : B.card ≤ 30) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 28) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
