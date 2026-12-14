module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 27 to 29. -/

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


private theorem part_0 : entry 300 319 29 8 8 27 1002924 1171480 83214 254000 158360 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 29 8 8 27 1002924 1171480 83214 158360 108064 0 3 799224 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 29 8 8 27 1002924 1171480 83214 108064 82712 0 4 660796 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 29 8 8 27 1002924 1171480 83214 82712 73354 0 5 578528 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 29 8 8 27 1002924 1171480 83214 73354 67790 0 5 545013 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 29 8 8 27 1002924 1171480 83214 67790 65660 0 5 524065 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 29 8 8 27 1002924 1171480 83214 65660 62414 0 5 515819 0 70652 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 29 8 8 27 1002924 1171480 83214 62414 52299 2 6 502990 0 35326 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 29 8 8 27 1002924 1171480 83214 52299 44365 2 6 460714 0 35326 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 29 8 8 27 1002924 1171480 83214 44365 38669 2 6 424595 0 35326 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 29 8 8 27 1002924 1171480 83214 38669 34766 2 6 396623 0 35326 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 29 8 8 27 1002924 1171480 83214 34766 32357 2 6 376247 0 35326 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 29 8 8 27 1002924 1171480 83214 32357 30689 2 6 363096 0 35326 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 29 8 8 27 1002924 1171480 83214 30689 29469 2 6 353700 0 35326 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 29 8 8 27 1002924 1171480 83214 29469 0 2 6 346665 0 17663 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 29 8 8 27 1002924 1171480 83214 29469 0 2 6 308855 17663 35326 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 29469 0 35326 :=
  ChainAt.split (mid:=17663) (ChainAt.endAt part_17) (ChainAt.endAt part_18)

private theorem chain_9 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 62414 0 35326 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16)))))))

private theorem part_19 : entry 300 319 29 8 8 27 1002924 1171480 83214 62414 57863 2 5 463221 35326 70652 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 29 8 8 27 1002924 1171480 83214 57863 54292 2 6 441212 35326 70652 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 29 8 8 27 1002924 1171480 83214 54292 51391 2 6 423061 35326 70652 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 29 8 8 27 1002924 1171480 83214 51391 49122 2 6 407659 35326 70652 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 29 8 8 27 1002924 1171480 83214 49122 47349 2 6 395149 35326 70652 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 29 8 8 27 1002924 1171480 83214 47349 45830 2 6 385059 35326 70652 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 29 8 8 27 1002924 1171480 83214 45830 41268 2 6 376175 35326 52989 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 29 8 8 27 1002924 1171480 83214 41268 37795 2 6 347963 35326 52989 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 29 8 8 27 1002924 1171480 83214 37795 35139 2 6 324625 35326 52989 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 29 8 8 27 1002924 1171480 83214 35139 33116 2 6 305404 35326 52989 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 29 8 8 27 1002924 1171480 83214 33116 31560 2 6 289778 35326 52989 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 29 8 8 27 1002924 1171480 83214 31560 0 2 6 277063 35326 52989 = true := by
  decide +kernel

private theorem chain_29 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 35139 35326 52989 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.endAt part_31))

private theorem part_32 : entry 300 319 29 8 8 27 1002924 1171480 83214 45830 42499 2 6 339431 52989 70652 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 29 8 8 27 1002924 1171480 83214 42499 39866 2 6 314830 52989 70652 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 29 8 8 27 1002924 1171480 83214 39866 37820 2 6 293587 52989 70652 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 29 8 8 27 1002924 1171480 83214 37820 36265 2 6 275663 52989 70652 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 29 8 8 27 1002924 1171480 83214 36265 33456 2 6 260994 52989 61820 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 29 8 8 27 1002924 1171480 83214 33456 0 2 6 231406 52989 61820 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 29 8 8 27 1002924 1171480 83214 36265 0 2 6 224031 61820 70652 = true := by
  decide +kernel

private theorem chain_36 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 36265 52989 70652 :=
  ChainAt.split (mid:=61820) (ChainAt.cons part_37 (ChainAt.endAt part_38)) (ChainAt.endAt part_39)

private theorem chain_35 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 37820 52989 70652 :=
  ChainAt.cons part_35 (chain_36)

private theorem chain_25 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 45830 35326 70652 :=
  ChainAt.split (mid:=52989) (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29)))) (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))))

private theorem chain_19 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 62414 35326 70652 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25))))))

private theorem chain_8 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 62414 0 70652 :=
  ChainAt.split (mid:=35326) (chain_9) (chain_19)

private theorem part_40 : entry 300 319 29 8 8 27 1002924 1171480 83214 65660 61472 0 5 429413 70652 1000000 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 29 8 8 27 1002924 1171480 83214 61472 58906 0 6 405009 70652 1000000 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 29 8 8 27 1002924 1171480 83214 58906 57678 0 6 389124 70652 1000000 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 29 8 8 27 1002924 1171480 83214 57678 53652 2 6 381232 70652 96781 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 29 8 8 27 1002924 1171480 83214 53652 50468 2 6 353800 70652 96781 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 29 8 8 27 1002924 1171480 83214 50468 47893 2 6 330033 70652 96781 = true := by
  decide +kernel

private theorem part_47 : entry 300 319 29 8 8 27 1002924 1171480 83214 47893 45709 2 6 309060 70652 96781 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 29 8 8 27 1002924 1171480 83214 45709 43749 2 6 289680 70652 96781 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 29 8 8 27 1002924 1171480 83214 43749 41426 2 6 270668 70652 96781 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 29 8 8 27 1002924 1171480 83214 41426 38322 2 7 245427 70652 96781 = true := by
  decide +kernel

private theorem part_51 : entry 300 319 29 8 8 27 1002924 1171480 83214 38322 0 2 7 204277 70652 96781 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 29 8 8 27 1002924 1171480 83214 57678 53013 0 6 315792 96781 1000000 = true := by
  decide +kernel

private theorem part_53 : entry 300 319 29 8 8 27 1002924 1171480 83214 53013 47525 2 6 267018 96781 1000000 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 29 8 8 27 1002924 1171480 83214 47525 0 2 7 176957 96781 1000000 = true := by
  decide +kernel

private theorem chain_43 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 57678 70652 1000000 :=
  ChainAt.split (mid:=96781) (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.endAt part_51)))))))) (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.endAt part_54)))

private theorem chain_42 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 58906 70652 1000000 :=
  ChainAt.cons part_42 (chain_43)

private theorem chain_6 : ChainAt 300 319 29 8 8 27 1002924 1171480 83214 65660 0 1000000 :=
  ChainAt.split (mid:=70652) (ChainAt.cons part_7 (chain_8)) (ChainAt.cons part_40 (ChainAt.cons part_41 (chain_42)))

private theorem covered : Covers 300 319 29 8 8 27 1002924 1171480 83214 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 300 8 29 27 1002924 1171480 83214 20 = true := by
  decide +kernel

theorem closeK8H27B29N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 27 ≤ B.card) (hu : B.card ≤ 29) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 27) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
