module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 30 to 35. -/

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


private theorem part_0 : entry 320 339 35 8 8 30 991758 1174934 94508 254000 158827 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 35 8 8 30 991758 1174934 94508 158827 110080 0 3 800397 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 35 8 8 30 991758 1174934 94508 110080 87033 0 4 666901 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 35 8 8 30 991758 1174934 94508 87033 78316 0 5 593362 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 35 8 8 30 991758 1174934 94508 78316 73706 0 5 563034 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 35 8 8 30 991758 1174934 94508 73706 72176 0 5 546311 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 35 8 8 30 991758 1174934 94508 72176 69253 0 5 540646 0 78308 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 35 8 8 30 991758 1174934 94508 69253 58304 2 6 529654 0 39154 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 35 8 8 30 991758 1174934 94508 58304 48726 2 6 486259 0 39154 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 35 8 8 30 991758 1174934 94508 48726 41939 2 6 444814 0 39154 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 35 8 8 30 991758 1174934 94508 41939 0 2 6 412915 0 39154 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 35 8 8 30 991758 1174934 94508 69253 0 39154 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem part_13 : entry 320 339 35 8 8 30 991758 1174934 94508 69253 64133 2 6 489967 39154 78308 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 35 8 8 30 991758 1174934 94508 64133 59505 2 6 466466 39154 78308 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 35 8 8 30 991758 1174934 94508 59505 55760 2 6 444042 39154 78308 = true := by
  decide +kernel

private theorem part_16 : entry 320 339 35 8 8 30 991758 1174934 94508 55760 52770 2 6 424935 39154 78308 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 35 8 8 30 991758 1174934 94508 52770 50552 2 6 408965 39154 78308 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 35 8 8 30 991758 1174934 94508 50552 48809 2 6 396654 39154 78308 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 35 8 8 30 991758 1174934 94508 48809 47566 2 6 386670 39154 78308 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 35 8 8 30 991758 1174934 94508 47566 42898 2 6 379370 39154 58731 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 35 8 8 30 991758 1174934 94508 42898 0 2 6 350412 39154 58731 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 35 8 8 30 991758 1174934 94508 47566 0 2 6 338202 58731 78308 = true := by
  decide +kernel

private theorem chain_20 : ChainAt 320 339 35 8 8 30 991758 1174934 94508 47566 39154 78308 :=
  ChainAt.split (mid:=58731) (ChainAt.cons part_21 (ChainAt.endAt part_22)) (ChainAt.endAt part_23)

private theorem chain_13 : ChainAt 320 339 35 8 8 30 991758 1174934 94508 69253 39154 78308 :=
  ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (chain_20)))))))

private theorem chain_8 : ChainAt 320 339 35 8 8 30 991758 1174934 94508 69253 0 78308 :=
  ChainAt.split (mid:=39154) (chain_9) (chain_13)

private theorem part_24 : entry 320 339 35 8 8 30 991758 1174934 94508 72176 67292 0 6 453422 78308 1000000 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 35 8 8 30 991758 1174934 94508 67292 65289 0 6 426148 78308 1000000 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 35 8 8 30 991758 1174934 94508 65289 60481 2 6 414317 78308 109374 = true := by
  decide +kernel

private theorem part_28 : entry 320 339 35 8 8 30 991758 1174934 94508 60481 56558 2 6 384033 78308 109374 = true := by
  decide +kernel

private theorem part_29 : entry 320 339 35 8 8 30 991758 1174934 94508 56558 53508 2 6 356866 78308 109374 = true := by
  decide +kernel

private theorem part_30 : entry 320 339 35 8 8 30 991758 1174934 94508 53508 51018 2 6 333730 78308 109374 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 35 8 8 30 991758 1174934 94508 51018 0 2 7 313134 78308 109374 = true := by
  decide +kernel

private theorem part_32 : entry 320 339 35 8 8 30 991758 1174934 94508 65289 61148 0 6 345884 109374 1000000 = true := by
  decide +kernel

private theorem part_33 : entry 320 339 35 8 8 30 991758 1174934 94508 61148 56050 2 7 307148 109374 1000000 = true := by
  decide +kernel

private theorem part_34 : entry 320 339 35 8 8 30 991758 1174934 94508 56050 0 2 7 244673 109374 1000000 = true := by
  decide +kernel

private theorem chain_26 : ChainAt 320 339 35 8 8 30 991758 1174934 94508 65289 78308 1000000 :=
  ChainAt.split (mid:=109374) (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.endAt part_31))))) (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.endAt part_34)))

private theorem chain_6 : ChainAt 320 339 35 8 8 30 991758 1174934 94508 72176 0 1000000 :=
  ChainAt.split (mid:=78308) (ChainAt.cons part_7 (chain_8)) (ChainAt.cons part_24 (ChainAt.cons part_25 (chain_26)))

private theorem covered : Covers 320 339 35 8 8 30 991758 1174934 94508 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 320 8 35 30 991758 1174934 94508 20 = true := by
  decide +kernel

theorem closeK8H30B35N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 30 ≤ B.card) (hu : B.card ≤ 35) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 30) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
