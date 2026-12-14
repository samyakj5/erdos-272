module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 302 through 303, with avoiders of sizes 7 to 7 and 46 to 46. -/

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


private theorem part_0 : entry 302 303 46 7 7 46 952567 1105151 136239 254000 149746 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 302 303 46 7 7 46 952567 1105151 136239 149746 111545 0 4 777275 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 302 303 46 7 7 46 952567 1105151 136239 111545 101088 0 5 671302 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 302 303 46 7 7 46 952567 1105151 136239 101088 98884 0 5 639221 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 302 303 46 7 7 46 952567 1105151 136239 98884 92241 0 6 632251 0 111264 = true := by
  decide +kernel

private theorem part_6 : entry 302 303 46 7 7 46 952567 1105151 136239 92241 0 0 6 610759 0 111264 = true := by
  decide +kernel

private theorem part_7 : entry 302 303 46 7 7 46 952567 1105151 136239 98884 94988 0 6 545165 111264 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 302 303 46 7 7 46 952567 1105151 136239 94988 93077 0 7 526671 111264 161917 = true := by
  decide +kernel

private theorem part_12 : entry 302 303 46 7 7 46 952567 1105151 136239 93077 91648 0 7 517289 111264 123927 = true := by
  decide +kernel

private theorem part_13 : entry 302 303 46 7 7 46 952567 1105151 136239 91648 0 0 7 510128 111264 123927 = true := by
  decide +kernel

private theorem part_14 : entry 302 303 46 7 7 46 952567 1105151 136239 93077 0 0 8 501176 123927 136590 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 302 303 46 7 7 46 952567 1105151 136239 93077 111264 136590 :=
  ChainAt.split (mid:=123927) (ChainAt.cons part_12 (ChainAt.endAt part_13)) (ChainAt.endAt part_14)

private theorem part_15 : entry 302 303 46 7 7 46 952567 1105151 136239 93077 0 0 7 483122 136590 161917 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 302 303 46 7 7 46 952567 1105151 136239 93077 111264 161917 :=
  ChainAt.split (mid:=136590) (chain_11) (ChainAt.endAt part_15)

private theorem part_16 : entry 302 303 46 7 7 46 952567 1105151 136239 94988 0 0 7 452192 161917 1000000 = true := by
  decide +kernel

private theorem chain_8 : ChainAt 302 303 46 7 7 46 952567 1105151 136239 94988 111264 1000000 :=
  ChainAt.split (mid:=161917) (ChainAt.cons part_9 (chain_10)) (ChainAt.endAt part_16)

private theorem chain_4 : ChainAt 302 303 46 7 7 46 952567 1105151 136239 98884 0 1000000 :=
  ChainAt.split (mid:=111264) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.cons part_7 (chain_8))

private theorem covered : Covers 302 303 46 7 7 46 952567 1105151 136239 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 302 7 46 46 952567 1105151 136239 2 = true := by
  decide +kernel

theorem closeK7H46B46N302M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 302 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 46 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 302) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
