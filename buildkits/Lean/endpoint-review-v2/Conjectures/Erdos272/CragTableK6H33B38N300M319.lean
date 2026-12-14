module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 33 to 38. -/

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


private theorem part_0 : entry 300 319 38 6 6 33 971553 1103736 108332 254000 136755 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 38 6 6 33 971553 1103736 108332 136755 95645 0 3 742943 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 38 6 6 33 971553 1103736 108332 95645 80214 0 4 621865 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 38 6 6 33 971553 1103736 108332 80214 76262 0 4 569776 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 38 6 6 33 971553 1103736 108332 76262 0 0 4 555646 0 83181 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 38 6 6 33 971553 1103736 108332 76262 0 0 4 468098 83181 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 300 319 38 6 6 33 971553 1103736 108332 76262 0 1000000 :=
  ChainAt.split (mid:=83181) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 300 319 38 6 6 33 971553 1103736 108332 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 6 38 33 971553 1103736 108332 20 = true := by
  decide +kernel

theorem closeK6H33B38N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 33 ≤ B.card) (hu : B.card ≤ 38) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 33) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
