module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 22 to 24. -/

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


private theorem part_0 : entry 300 319 24 8 8 22 1017990 1182293 68916 254000 162924 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 24 8 8 22 1017990 1182293 68916 162924 113343 0 3 810611 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 24 8 8 22 1017990 1182293 68916 113343 83624 0 3 676664 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 24 8 8 22 1017990 1182293 68916 83624 69181 0 4 581691 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 24 8 8 22 1017990 1182293 68916 69181 61903 0 4 529380 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 24 8 8 22 1017990 1182293 68916 61903 58865 0 5 500941 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 24 8 8 22 1017990 1182293 68916 58865 56392 0 4 488577 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 24 8 8 22 1017990 1182293 68916 56392 51454 0 5 478274 0 59991 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 24 8 8 22 1017990 1182293 68916 51454 48835 2 5 457004 0 59991 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 24 8 8 22 1017990 1182293 68916 48835 46477 2 5 445307 0 59991 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 24 8 8 22 1017990 1182293 68916 46477 44626 2 5 434505 0 59991 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 24 8 8 22 1017990 1182293 68916 44626 43014 2 5 425832 0 59991 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 24 8 8 22 1017990 1182293 68916 43014 34001 2 5 418131 0 29995 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 24 8 8 22 1017990 1182293 68916 34001 27325 2 6 372122 0 29995 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 24 8 8 22 1017990 1182293 68916 27325 22691 2 6 333940 0 29995 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 24 8 8 22 1017990 1182293 68916 22691 19335 2 6 304605 0 29995 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 24 8 8 22 1017990 1182293 68916 19335 16955 2 6 281435 0 29995 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 24 8 8 22 1017990 1182293 68916 16955 0 2 6 263757 0 29995 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 24 8 8 22 1017990 1182293 68916 43014 38783 2 5 369433 29995 59991 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 24 8 8 22 1017990 1182293 68916 38783 35291 2 5 343235 29995 59991 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 24 8 8 22 1017990 1182293 68916 35291 32513 2 6 319815 29995 59991 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 24 8 8 22 1017990 1182293 68916 32513 30170 2 6 299716 29995 59991 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 24 8 8 22 1017990 1182293 68916 30170 28252 2 6 281502 29995 59991 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 24 8 8 22 1017990 1182293 68916 28252 26215 2 6 265531 29995 59991 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 24 8 8 22 1017990 1182293 68916 26215 23801 2 6 247268 29995 59991 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 24 8 8 22 1017990 1182293 68916 23801 20592 2 6 223366 29995 59991 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 24 8 8 22 1017990 1182293 68916 20592 0 2 6 185900 29995 59991 = true := by
  decide +kernel

private theorem chain_25 : ChainAt 300 319 24 8 8 22 1017990 1182293 68916 28252 29995 59991 :=
  ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.endAt part_28)))

private theorem chain_13 : ChainAt 300 319 24 8 8 22 1017990 1182293 68916 43014 0 59991 :=
  ChainAt.split (mid:=29995) (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.endAt part_19)))))) (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25))))))

private theorem chain_9 : ChainAt 300 319 24 8 8 22 1017990 1182293 68916 51454 0 59991 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (chain_13))))

private theorem part_29 : entry 300 319 24 8 8 22 1017990 1182293 68916 56392 50743 0 5 393757 59991 1000000 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 24 8 8 22 1017990 1182293 68916 50743 46590 0 5 357585 59991 1000000 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 24 8 8 22 1017990 1182293 68916 46590 44297 0 5 327857 59991 1000000 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 24 8 8 22 1017990 1182293 68916 44297 41028 2 6 309912 59991 1000000 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 24 8 8 22 1017990 1182293 68916 41028 36396 2 6 281795 59991 1000000 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 24 8 8 22 1017990 1182293 68916 36396 30104 2 6 234208 59991 1000000 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 24 8 8 22 1017990 1182293 68916 30104 0 2 6 126831 59991 1000000 = true := by
  decide +kernel

private theorem chain_30 : ChainAt 300 319 24 8 8 22 1017990 1182293 68916 50743 59991 1000000 :=
  ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.endAt part_35)))))

private theorem chain_7 : ChainAt 300 319 24 8 8 22 1017990 1182293 68916 56392 0 1000000 :=
  ChainAt.split (mid:=59991) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_29 (chain_30))

private theorem covered : Covers 300 319 24 8 8 22 1017990 1182293 68916 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (chain_7)))))))

private theorem checked : verify 300 8 24 22 1017990 1182293 68916 20 = true := by
  decide +kernel

theorem closeK8H22B24N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 22 ≤ B.card) (hu : B.card ≤ 24) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 22) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
