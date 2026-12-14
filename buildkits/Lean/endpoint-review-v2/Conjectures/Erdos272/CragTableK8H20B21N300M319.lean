module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 20 to 21. -/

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


private theorem part_0 : entry 300 319 21 8 8 20 1027163 1184677 60219 254000 162935 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 21 8 8 20 1027163 1184677 60219 162935 110944 0 2 810639 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 21 8 8 20 1027163 1184677 60219 110944 78772 0 3 669500 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 21 8 8 20 1027163 1184677 60219 78772 61925 0 4 564661 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 21 8 8 20 1027163 1184677 60219 61925 53135 0 4 501029 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 21 8 8 20 1027163 1184677 60219 53135 47791 0 4 464355 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 21 8 8 20 1027163 1184677 60219 47791 45370 0 4 440558 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 21 8 8 20 1027163 1184677 60219 45370 39360 2 5 429339 0 47640 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 21 8 8 20 1027163 1184677 60219 39360 34463 2 5 400122 0 47640 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 21 8 8 20 1027163 1184677 60219 34463 30512 2 5 374619 0 47640 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 21 8 8 20 1027163 1184677 60219 30512 27230 2 5 352688 0 47640 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 21 8 8 20 1027163 1184677 60219 27230 24689 2 5 333365 0 47640 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 21 8 8 20 1027163 1184677 60219 24689 22599 2 5 317589 0 47640 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 21 8 8 20 1027163 1184677 60219 22599 20670 2 5 303994 0 47640 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 21 8 8 20 1027163 1184677 60219 20670 18476 2 5 290876 0 47640 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 21 8 8 20 1027163 1184677 60219 18476 15951 2 5 275187 0 47640 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 21 8 8 20 1027163 1184677 60219 15951 12968 2 5 255929 0 47640 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 21 8 8 20 1027163 1184677 60219 12968 9190 2 6 231089 0 47640 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 21 8 8 20 1027163 1184677 60219 9190 0 2 6 195063 0 47640 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 21 8 8 20 1027163 1184677 60219 39360 0 47640 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.endAt part_19))))))))))

private theorem part_20 : entry 300 319 21 8 8 20 1027163 1184677 60219 45370 40463 0 5 348413 47640 1000000 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 21 8 8 20 1027163 1184677 60219 40463 36624 0 5 313351 47640 1000000 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 21 8 8 20 1027163 1184677 60219 36624 31835 2 5 282244 47640 1000000 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 21 8 8 20 1027163 1184677 60219 31835 25315 2 6 236257 47640 1000000 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 21 8 8 20 1027163 1184677 60219 25315 15243 2 6 141802 47640 1000000 = true := by
  decide +kernel

private theorem chain_25 : ChainAt 300 319 21 8 8 20 1027163 1184677 60219 15243 47640 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 15243) < 47640)

private theorem chain_21 : ChainAt 300 319 21 8 8 20 1027163 1184677 60219 40463 47640 1000000 :=
  ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25))))

private theorem chain_7 : ChainAt 300 319 21 8 8 20 1027163 1184677 60219 45370 0 1000000 :=
  ChainAt.split (mid:=47640) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_20 (chain_21))

private theorem covered : Covers 300 319 21 8 8 20 1027163 1184677 60219 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (chain_7)))))))

private theorem checked : verify 300 8 21 20 1027163 1184677 60219 20 = true := by
  decide +kernel

theorem closeK8H20B21N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 20 ≤ B.card) (hu : B.card ≤ 21) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 20) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
