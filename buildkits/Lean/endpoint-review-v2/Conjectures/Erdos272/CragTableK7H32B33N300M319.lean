module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 32 to 33. -/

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


private theorem part_0 : entry 300 319 33 7 7 32 988681 1146802 94476 254000 138090 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 33 7 7 32 988681 1146802 94476 138090 92441 0 3 746544 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 33 7 7 32 988681 1146802 94476 92441 73019 0 5 611417 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 33 7 7 32 988681 1146802 94476 73019 67229 0 5 543775 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 33 7 7 32 988681 1146802 94476 67229 65577 0 5 521906 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 33 7 7 32 988681 1146802 94476 65577 63144 0 5 515495 0 70555 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 33 7 7 32 988681 1146802 94476 63144 0 0 6 505904 0 35277 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 33 7 7 32 988681 1146802 94476 63144 61023 0 5 466708 35277 70555 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 33 7 7 32 988681 1146802 94476 61023 0 0 6 456681 35277 52916 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 33 7 7 32 988681 1146802 94476 61023 59355 0 6 431830 52916 70555 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 33 7 7 32 988681 1146802 94476 59355 0 0 6 422840 52916 61735 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 33 7 7 32 988681 1146802 94476 59355 0 0 6 408233 61735 70555 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 300 319 33 7 7 32 988681 1146802 94476 59355 52916 70555 :=
  ChainAt.split (mid:=61735) (ChainAt.endAt part_14) (ChainAt.endAt part_15)

private theorem chain_10 : ChainAt 300 319 33 7 7 32 988681 1146802 94476 61023 35277 70555 :=
  ChainAt.split (mid:=52916) (ChainAt.endAt part_11) (ChainAt.cons part_12 (chain_13))

private theorem chain_7 : ChainAt 300 319 33 7 7 32 988681 1146802 94476 63144 0 70555 :=
  ChainAt.split (mid:=35277) (ChainAt.endAt part_8) (ChainAt.cons part_9 (chain_10))

private theorem part_16 : entry 300 319 33 7 7 32 988681 1146802 94476 65577 61921 0 6 429102 70555 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 33 7 7 32 988681 1146802 94476 61921 60353 0 6 407884 70555 1000000 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 33 7 7 32 988681 1146802 94476 60353 58879 0 6 398358 70555 99793 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 33 7 7 32 988681 1146802 94476 58879 0 0 6 389142 70555 99793 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 319 33 7 7 32 988681 1146802 94476 60353 70555 99793 :=
  ChainAt.cons part_19 (ChainAt.endAt part_20)

private theorem part_21 : entry 300 319 33 7 7 32 988681 1146802 94476 60353 0 0 6 330690 99793 1000000 = true := by
  decide +kernel

private theorem chain_18 : ChainAt 300 319 33 7 7 32 988681 1146802 94476 60353 70555 1000000 :=
  ChainAt.split (mid:=99793) (chain_19) (ChainAt.endAt part_21)

private theorem chain_5 : ChainAt 300 319 33 7 7 32 988681 1146802 94476 65577 0 1000000 :=
  ChainAt.split (mid:=70555) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_16 (ChainAt.cons part_17 (chain_18)))

private theorem covered : Covers 300 319 33 7 7 32 988681 1146802 94476 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 7 33 32 988681 1146802 94476 20 = true := by
  decide +kernel

theorem closeK7H32B33N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 32 ≤ B.card) (hu : B.card ≤ 33) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 32) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
