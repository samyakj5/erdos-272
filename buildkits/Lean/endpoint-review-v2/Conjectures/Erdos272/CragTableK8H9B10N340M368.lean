module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 9 to 10. -/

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


private theorem part_1 : entry 340 368 10 8 8 9 1065053 1021319 23976 254000 245163 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 10 8 8 9 1065053 1021319 23976 245163 243690 0 2 993613 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 10 8 8 9 1065053 1021319 23976 243690 224327 0 2 990634 0 250000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 10 8 8 9 1065053 1021319 23976 224327 212871 0 2 950598 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 10 8 8 9 1065053 1021319 23976 212871 207570 0 2 926093 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 10 8 8 9 1065053 1021319 23976 207570 205019 0 2 914532 0 250000 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 10 8 8 9 1065053 1021319 23976 205019 193144 0 2 908915 0 125000 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 10 8 8 9 1065053 1021319 23976 193144 185665 0 2 882298 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 10 8 8 9 1065053 1021319 23976 185665 181922 0 2 865112 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 340 368 10 8 8 9 1065053 1021319 23976 181922 176675 0 2 856381 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 340 368 10 8 8 9 1065053 1021319 23976 176675 173044 0 2 843989 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 340 368 10 8 8 9 1065053 1021319 23976 173044 171361 0 2 835306 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 340 368 10 8 8 9 1065053 1021319 23976 171361 169044 0 2 831250 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 340 368 10 8 8 9 1065053 1021319 23976 169044 167748 0 2 825634 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 340 368 10 8 8 9 1065053 1021319 23976 167748 165530 0 2 822476 0 125000 = true := by
  decide +kernel

private theorem part_18 : entry 340 368 10 8 8 9 1065053 1021319 23976 165530 164229 0 2 817042 0 125000 = true := by
  decide +kernel

private theorem part_20 : entry 340 368 10 8 8 9 1065053 1021319 23976 164229 151654 0 2 813838 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 340 368 10 8 8 9 1065053 1021319 23976 151654 140011 0 2 782190 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 340 368 10 8 8 9 1065053 1021319 23976 140011 128339 0 2 751695 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 340 368 10 8 8 9 1065053 1021319 23976 128339 118217 0 2 719823 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 340 368 10 8 8 9 1065053 1021319 23976 118217 102760 0 2 690988 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 340 368 10 8 8 9 1065053 1021319 23976 102760 86823 0 2 644459 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 340 368 10 8 8 9 1065053 1021319 23976 86823 72615 0 2 592649 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 340 368 10 8 8 9 1065053 1021319 23976 72615 61999 0 2 542278 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 340 368 10 8 8 9 1065053 1021319 23976 61999 54939 0 2 501326 0 62500 = true := by
  decide +kernel

private theorem part_29 : entry 340 368 10 8 8 9 1065053 1021319 23976 54939 50744 0 2 472116 0 62500 = true := by
  decide +kernel

private theorem part_30 : entry 340 368 10 8 8 9 1065053 1021319 23976 50744 48124 0 2 453863 0 62500 = true := by
  decide +kernel

private theorem part_31 : entry 340 368 10 8 8 9 1065053 1021319 23976 48124 46626 0 2 442078 0 62500 = true := by
  decide +kernel

private theorem part_33 : entry 340 368 10 8 8 9 1065053 1021319 23976 46626 41020 0 2 435196 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 340 368 10 8 8 9 1065053 1021319 23976 41020 38049 0 2 408402 0 31250 = true := by
  decide +kernel

private theorem part_35 : entry 340 368 10 8 8 9 1065053 1021319 23976 38049 36390 0 2 393458 0 31250 = true := by
  decide +kernel

private theorem part_37 : entry 340 368 10 8 8 9 1065053 1021319 23976 36390 32504 0 3 384858 0 15625 = true := by
  decide +kernel

private theorem part_38 : entry 340 368 10 8 8 9 1065053 1021319 23976 32504 28197 0 3 363912 0 15625 = true := by
  decide +kernel

private theorem part_39 : entry 340 368 10 8 8 9 1065053 1021319 23976 28197 23965 0 3 339174 0 15625 = true := by
  decide +kernel

private theorem part_40 : entry 340 368 10 8 8 9 1065053 1021319 23976 23965 19943 0 3 312947 0 15625 = true := by
  decide +kernel

private theorem part_41 : entry 340 368 10 8 8 9 1065053 1021319 23976 19943 15880 2 3 285774 0 15625 = true := by
  decide +kernel

private theorem part_42 : entry 340 368 10 8 8 9 1065053 1021319 23976 15880 10999 2 3 255366 0 15625 = true := by
  decide +kernel

private theorem part_43 : entry 340 368 10 8 8 9 1065053 1021319 23976 10999 5329 2 3 213087 0 15625 = true := by
  decide +kernel

private theorem part_44 : entry 340 368 10 8 8 9 1065053 1021319 23976 5329 0 2 3 149335 0 15625 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 28197 0 15625 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.endAt part_44)))))

private theorem part_45 : entry 340 368 10 8 8 9 1065053 1021319 23976 36390 32844 0 3 357418 15625 31250 = true := by
  decide +kernel

private theorem part_46 : entry 340 368 10 8 8 9 1065053 1021319 23976 32844 29196 0 3 335772 15625 31250 = true := by
  decide +kernel

private theorem part_47 : entry 340 368 10 8 8 9 1065053 1021319 23976 29196 25440 0 3 311839 15625 31250 = true := by
  decide +kernel

private theorem part_48 : entry 340 368 10 8 8 9 1065053 1021319 23976 25440 21435 0 3 284956 15625 31250 = true := by
  decide +kernel

private theorem part_49 : entry 340 368 10 8 8 9 1065053 1021319 23976 21435 17233 0 3 252913 15625 31250 = true := by
  decide +kernel

private theorem part_50 : entry 340 368 10 8 8 9 1065053 1021319 23976 17233 13000 0 3 213706 15625 31250 = true := by
  decide +kernel

private theorem part_51 : entry 340 368 10 8 8 9 1065053 1021319 23976 13000 7252 2 3 163853 15625 31250 = true := by
  decide +kernel

private theorem chain_52 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 7252 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 7252) < 15625)

private theorem chain_47 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 29196 15625 31250 :=
  ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (chain_52)))))

private theorem chain_36 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 36390 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))) (ChainAt.cons part_45 (ChainAt.cons part_46 (chain_47)))

private theorem part_53 : entry 340 368 10 8 8 9 1065053 1021319 23976 46626 41939 0 2 388110 31250 62500 = true := by
  decide +kernel

private theorem part_54 : entry 340 368 10 8 8 9 1065053 1021319 23976 41939 39318 0 2 360518 31250 62500 = true := by
  decide +kernel

private theorem part_55 : entry 340 368 10 8 8 9 1065053 1021319 23976 39318 37466 0 3 344017 31250 62500 = true := by
  decide +kernel

private theorem part_56 : entry 340 368 10 8 8 9 1065053 1021319 23976 37466 35407 0 3 331806 31250 62500 = true := by
  decide +kernel

private theorem part_57 : entry 340 368 10 8 8 9 1065053 1021319 23976 35407 33043 0 3 317612 31250 62500 = true := by
  decide +kernel

private theorem part_58 : entry 340 368 10 8 8 9 1065053 1021319 23976 33043 30398 0 3 300382 31250 62500 = true := by
  decide +kernel

private theorem part_59 : entry 340 368 10 8 8 9 1065053 1021319 23976 30398 27480 0 3 279673 31250 62500 = true := by
  decide +kernel

private theorem part_60 : entry 340 368 10 8 8 9 1065053 1021319 23976 27480 22643 0 3 254577 31250 62500 = true := by
  decide +kernel

private theorem part_61 : entry 340 368 10 8 8 9 1065053 1021319 23976 22643 15628 0 3 205021 31250 62500 = true := by
  decide +kernel

private theorem part_62 : entry 340 368 10 8 8 9 1065053 1021319 23976 15628 4283 0 3 66026 31250 62500 = true := by
  decide +kernel

private theorem chain_63 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 4283 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 4283) < 31250)

private theorem chain_59 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 30398 31250 62500 :=
  ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (chain_63))))

private theorem chain_32 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 46626 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.cons part_35 (chain_36)))) (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (chain_59)))))))

private theorem chain_29 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 54939 0 62500 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (chain_32)))

private theorem part_64 : entry 340 368 10 8 8 9 1065053 1021319 23976 164229 149010 0 2 797833 62500 125000 = true := by
  decide +kernel

private theorem part_65 : entry 340 368 10 8 8 9 1065053 1021319 23976 149010 135647 0 2 754998 62500 125000 = true := by
  decide +kernel

private theorem part_66 : entry 340 368 10 8 8 9 1065053 1021319 23976 135647 117179 0 2 715060 62500 125000 = true := by
  decide +kernel

private theorem part_67 : entry 340 368 10 8 8 9 1065053 1021319 23976 117179 97684 0 2 655429 62500 125000 = true := by
  decide +kernel

private theorem part_68 : entry 340 368 10 8 8 9 1065053 1021319 23976 97684 78743 0 2 585105 62500 125000 = true := by
  decide +kernel

private theorem part_69 : entry 340 368 10 8 8 9 1065053 1021319 23976 78743 63421 0 2 506151 62500 125000 = true := by
  decide +kernel

private theorem part_70 : entry 340 368 10 8 8 9 1065053 1021319 23976 63421 53554 0 2 429964 62500 125000 = true := by
  decide +kernel

private theorem part_71 : entry 340 368 10 8 8 9 1065053 1021319 23976 53554 46205 0 2 370994 62500 125000 = true := by
  decide +kernel

private theorem part_72 : entry 340 368 10 8 8 9 1065053 1021319 23976 46205 40252 0 2 318275 62500 125000 = true := by
  decide +kernel

private theorem part_73 : entry 340 368 10 8 8 9 1065053 1021319 23976 40252 31609 0 3 265620 62500 125000 = true := by
  decide +kernel

private theorem part_74 : entry 340 368 10 8 8 9 1065053 1021319 23976 31609 16502 0 3 138925 62500 125000 = true := by
  decide +kernel

private theorem chain_75 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 16502 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 16502) < 62500)

private theorem chain_73 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 40252 62500 125000 :=
  ChainAt.cons part_73 (ChainAt.cons part_74 (chain_75))

private theorem chain_19 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 164229 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29)))))))))) (ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (chain_73))))))))))

private theorem chain_9 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 205019 0 125000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))))))))))

private theorem part_76 : entry 340 368 10 8 8 9 1065053 1021319 23976 205019 186226 0 2 893646 125000 250000 = true := by
  decide +kernel

private theorem part_77 : entry 340 368 10 8 8 9 1065053 1021319 23976 186226 175757 0 2 842848 125000 250000 = true := by
  decide +kernel

private theorem part_78 : entry 340 368 10 8 8 9 1065053 1021319 23976 175757 166418 0 2 812917 125000 250000 = true := by
  decide +kernel

private theorem part_79 : entry 340 368 10 8 8 9 1065053 1021319 23976 166418 158468 0 2 785067 125000 250000 = true := by
  decide +kernel

private theorem part_80 : entry 340 368 10 8 8 9 1065053 1021319 23976 158468 151730 0 2 760392 125000 250000 = true := by
  decide +kernel

private theorem part_81 : entry 340 368 10 8 8 9 1065053 1021319 23976 151730 141462 0 2 738699 125000 250000 = true := by
  decide +kernel

private theorem part_82 : entry 340 368 10 8 8 9 1065053 1021319 23976 141462 126878 0 2 704071 125000 250000 = true := by
  decide +kernel

private theorem part_83 : entry 340 368 10 8 8 9 1065053 1021319 23976 126878 110322 0 2 650960 125000 250000 = true := by
  decide +kernel

private theorem part_84 : entry 340 368 10 8 8 9 1065053 1021319 23976 110322 93438 0 2 583211 125000 250000 = true := by
  decide +kernel

private theorem part_85 : entry 340 368 10 8 8 9 1065053 1021319 23976 93438 74376 0 2 501667 125000 250000 = true := by
  decide +kernel

private theorem part_86 : entry 340 368 10 8 8 9 1065053 1021319 23976 74376 55194 0 2 379589 125000 250000 = true := by
  decide +kernel

private theorem chain_87 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 55194 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55194) < 125000)

private theorem chain_86 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 74376 125000 250000 :=
  ChainAt.cons part_86 (chain_87)

private theorem chain_76 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 205019 125000 250000 :=
  ChainAt.cons part_76 (ChainAt.cons part_77 (ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (chain_86))))))))))

private theorem chain_8 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 205019 0 250000 :=
  ChainAt.split (mid:=125000) (chain_9) (chain_76)

private theorem part_88 : entry 340 368 10 8 8 9 1065053 1021319 23976 243690 206201 0 2 986315 250000 500000 = true := by
  decide +kernel

private theorem part_89 : entry 340 368 10 8 8 9 1065053 1021319 23976 206201 190510 0 2 875672 250000 500000 = true := by
  decide +kernel

private theorem part_90 : entry 340 368 10 8 8 9 1065053 1021319 23976 190510 185196 0 2 823019 250000 500000 = true := by
  decide +kernel

private theorem part_91 : entry 340 368 10 8 8 9 1065053 1021319 23976 185196 182026 0 2 804047 250000 500000 = true := by
  decide +kernel

private theorem part_92 : entry 340 368 10 8 8 9 1065053 1021319 23976 182026 175028 0 2 792411 250000 500000 = true := by
  decide +kernel

private theorem part_93 : entry 340 368 10 8 8 9 1065053 1021319 23976 175028 163435 0 2 765791 250000 500000 = true := by
  decide +kernel

private theorem part_94 : entry 340 368 10 8 8 9 1065053 1021319 23976 163435 146955 0 2 718351 250000 500000 = true := by
  decide +kernel

private theorem part_95 : entry 340 368 10 8 8 9 1065053 1021319 23976 146955 122523 0 2 641046 250000 500000 = true := by
  decide +kernel

private theorem part_96 : entry 340 368 10 8 8 9 1065053 1021319 23976 122523 87087 0 2 482664 250000 500000 = true := by
  decide +kernel

private theorem chain_97 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 87087 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 87087) < 250000)

private theorem chain_93 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 175028 250000 500000 :=
  ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (chain_97))))

private theorem chain_3 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 243690 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (chain_8))))) (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (chain_93))))))

private theorem part_98 : entry 340 368 10 8 8 9 1065053 1021319 23976 254000 214158 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_99 : entry 340 368 10 8 8 9 1065053 1021319 23976 214158 165853 0 2 829880 500000 1000000 = true := by
  decide +kernel

private theorem chain_100 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 165853 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 165853) < 500000)

private theorem chain_0 : ChainAt 340 368 10 8 8 9 1065053 1021319 23976 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3))) (ChainAt.cons part_98 (ChainAt.cons part_99 (chain_100)))

private theorem covered : Covers 340 368 10 8 8 9 1065053 1021319 23976 :=
  chain_0

private theorem checked : verify 340 8 10 9 1065053 1021319 23976 29 = true := by
  decide +kernel

theorem closeK8H9B10N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 10) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
