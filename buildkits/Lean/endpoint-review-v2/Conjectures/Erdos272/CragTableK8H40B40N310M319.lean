module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 8 to 8 and 40 to 40. -/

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


private theorem part_0 : entry 310 319 40 8 8 40 974940 1153686 113805 254000 152378 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 40 8 8 40 974940 1153686 113805 152378 106513 0 4 784047 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 40 8 8 40 974940 1153686 113805 106513 90502 0 6 656061 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 40 8 8 40 974940 1153686 113805 90502 85937 0 6 605006 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 40 8 8 40 974940 1153686 113805 85937 82195 0 7 589635 0 94953 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 40 8 8 40 974940 1153686 113805 82195 67295 2 8 576728 0 47476 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 40 8 8 40 974940 1153686 113805 67295 0 2 8 522160 0 47476 = true := by
  decide +kernel

private theorem part_9 : entry 310 319 40 8 8 40 974940 1153686 113805 82195 75833 2 7 536693 47476 94953 = true := by
  decide +kernel

private theorem part_10 : entry 310 319 40 8 8 40 974940 1153686 113805 75833 69959 2 7 509759 47476 94953 = true := by
  decide +kernel

private theorem part_11 : entry 310 319 40 8 8 40 974940 1153686 113805 69959 64387 2 7 483405 47476 94953 = true := by
  decide +kernel

private theorem part_12 : entry 310 319 40 8 8 40 974940 1153686 113805 64387 60066 2 7 456828 47476 94953 = true := by
  decide +kernel

private theorem part_13 : entry 310 319 40 8 8 40 974940 1153686 113805 60066 0 2 8 434954 47476 94953 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 310 319 40 8 8 40 974940 1153686 113805 69959 47476 94953 :=
  ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.endAt part_13))

private theorem chain_6 : ChainAt 310 319 40 8 8 40 974940 1153686 113805 82195 0 94953 :=
  ChainAt.split (mid:=47476) (ChainAt.cons part_7 (ChainAt.endAt part_8)) (ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11)))

private theorem part_14 : entry 310 319 40 8 8 40 974940 1153686 113805 85937 80775 0 7 501844 94953 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 310 319 40 8 8 40 974940 1153686 113805 80775 78992 0 7 475395 94953 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 310 319 40 8 8 40 974940 1153686 113805 78992 73056 2 7 465817 94953 133946 = true := by
  decide +kernel

private theorem part_18 : entry 310 319 40 8 8 40 974940 1153686 113805 73056 68020 2 7 431955 94953 133946 = true := by
  decide +kernel

private theorem part_19 : entry 310 319 40 8 8 40 974940 1153686 113805 68020 64247 2 7 400264 94953 133946 = true := by
  decide +kernel

private theorem part_20 : entry 310 319 40 8 8 40 974940 1153686 113805 64247 0 2 7 374146 94953 133946 = true := by
  decide +kernel

private theorem chain_18 : ChainAt 310 319 40 8 8 40 974940 1153686 113805 73056 94953 133946 :=
  ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.endAt part_20))

private theorem part_21 : entry 310 319 40 8 8 40 974940 1153686 113805 78992 72092 2 7 394219 133946 1000000 = true := by
  decide +kernel

private theorem part_22 : entry 310 319 40 8 8 40 974940 1153686 113805 72092 0 2 8 333284 133946 1000000 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 310 319 40 8 8 40 974940 1153686 113805 78992 94953 1000000 :=
  ChainAt.split (mid:=133946) (ChainAt.cons part_17 (chain_18)) (ChainAt.cons part_21 (ChainAt.endAt part_22))

private theorem chain_4 : ChainAt 310 319 40 8 8 40 974940 1153686 113805 85937 0 1000000 :=
  ChainAt.split (mid:=94953) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16)))

private theorem covered : Covers 310 319 40 8 8 40 974940 1153686 113805 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 8 40 40 974940 1153686 113805 10 = true := by
  decide +kernel

theorem closeK8H40B40N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 40 ≤ B.card) (hu : B.card ≤ 40) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
