module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 2 to 4 and 9 to 10. -/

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


private theorem part_1 : entry 300 368 10 2 4 9 1041834 980187 23976 254000 239112 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 10 2 4 9 1041834 980187 23976 239112 234850 0 2 981316 0 500000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 10 2 4 9 1041834 980187 23976 234850 230903 0 2 972561 0 500000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 10 2 4 9 1041834 980187 23976 230903 208482 0 2 964382 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 10 2 4 9 1041834 980187 23976 208482 196118 0 2 916531 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 300 368 10 2 4 9 1041834 980187 23976 196118 189950 0 2 889039 0 250000 = true := by
  decide +kernel

private theorem part_8 : entry 300 368 10 2 4 9 1041834 980187 23976 189950 186802 0 2 875000 0 250000 = true := by
  decide +kernel

private theorem part_10 : entry 300 368 10 2 4 9 1041834 980187 23976 186802 172222 0 2 867746 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 300 368 10 2 4 9 1041834 980187 23976 172222 157975 0 2 833327 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 300 368 10 2 4 9 1041834 980187 23976 157975 144695 0 2 798256 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 300 368 10 2 4 9 1041834 980187 23976 144695 133377 0 2 764110 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 300 368 10 2 4 9 1041834 980187 23976 133377 122541 0 2 733751 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 300 368 10 2 4 9 1041834 980187 23976 122541 100850 0 2 703452 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 300 368 10 2 4 9 1041834 980187 23976 100850 71415 0 2 638472 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 300 368 10 2 4 9 1041834 980187 23976 71415 41860 0 2 537806 0 125000 = true := by
  decide +kernel

private theorem part_18 : entry 300 368 10 2 4 9 1041834 980187 23976 41860 16033 0 2 412529 0 125000 = true := by
  decide +kernel

private theorem part_19 : entry 300 368 10 2 4 9 1041834 980187 23976 16033 0 0 2 256577 0 125000 = true := by
  decide +kernel

private theorem part_20 : entry 300 368 10 2 4 9 1041834 980187 23976 186802 163686 0 2 844458 125000 250000 = true := by
  decide +kernel

private theorem part_21 : entry 300 368 10 2 4 9 1041834 980187 23976 163686 142684 0 2 776693 125000 250000 = true := by
  decide +kernel

private theorem part_22 : entry 300 368 10 2 4 9 1041834 980187 23976 142684 112451 0 2 708301 125000 250000 = true := by
  decide +kernel

private theorem part_23 : entry 300 368 10 2 4 9 1041834 980187 23976 112451 74011 0 2 592478 125000 250000 = true := by
  decide +kernel

private theorem part_24 : entry 300 368 10 2 4 9 1041834 980187 23976 74011 25836 0 2 376667 125000 250000 = true := by
  decide +kernel

private theorem chain_25 : ChainAt 300 368 10 2 4 9 1041834 980187 23976 25836 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 25836) < 125000)

private theorem chain_9 : ChainAt 300 368 10 2 4 9 1041834 980187 23976 186802 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.endAt part_19)))))))))) (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25))))))

private theorem part_26 : entry 300 368 10 2 4 9 1041834 980187 23976 230903 190350 0 2 950552 250000 500000 = true := by
  decide +kernel

private theorem part_27 : entry 300 368 10 2 4 9 1041834 980187 23976 190350 174076 0 2 822457 250000 500000 = true := by
  decide +kernel

private theorem part_28 : entry 300 368 10 2 4 9 1041834 980187 23976 174076 148549 0 2 762062 250000 500000 = true := by
  decide +kernel

private theorem part_29 : entry 300 368 10 2 4 9 1041834 980187 23976 148549 108718 0 2 649183 250000 500000 = true := by
  decide +kernel

private theorem chain_30 : ChainAt 300 368 10 2 4 9 1041834 980187 23976 108718 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108718) < 250000)

private theorem chain_4 : ChainAt 300 368 10 2 4 9 1041834 980187 23976 230903 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9))))) (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (chain_30)))))

private theorem part_31 : entry 300 368 10 2 4 9 1041834 980187 23976 254000 207862 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_32 : entry 300 368 10 2 4 9 1041834 980187 23976 207862 145900 0 2 788725 500000 1000000 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 300 368 10 2 4 9 1041834 980187 23976 145900 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 145900) < 500000)

private theorem chain_0 : ChainAt 300 368 10 2 4 9 1041834 980187 23976 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4)))) (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33)))

private theorem covered : Covers 300 368 10 2 4 9 1041834 980187 23976 :=
  chain_0

private theorem checked : verify 300 2 10 9 1041834 980187 23976 69 = true := by
  decide +kernel

theorem closeK2H9B10N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card)
    (hy : Y.card ≤ 4) (hb : 9 ≤ B.card) (hu : B.card ≤ 10) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 2) hk hy
    (by decide : 4 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
