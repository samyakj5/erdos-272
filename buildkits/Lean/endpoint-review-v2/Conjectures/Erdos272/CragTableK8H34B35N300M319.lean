module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 34 to 35. -/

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


private theorem part_0 : entry 300 319 35 8 8 34 985209 1130447 100048 254000 156671 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 35 8 8 34 985209 1130447 100048 156671 109396 0 4 794968 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 35 8 8 34 985209 1130447 100048 109396 90286 0 5 664836 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 35 8 8 34 985209 1130447 100048 90286 82723 0 5 604287 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 35 8 8 34 985209 1130447 100048 82723 80616 0 5 578567 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 35 8 8 34 985209 1130447 100048 80616 77483 0 6 571194 0 88437 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 35 8 8 34 985209 1130447 100048 77483 70143 2 7 560050 0 44218 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 35 8 8 34 985209 1130447 100048 70143 62408 2 7 533025 0 44218 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 35 8 8 34 985209 1130447 100048 62408 55975 2 7 502966 0 44218 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 35 8 8 34 985209 1130447 100048 55975 51208 2 7 476515 0 44218 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 35 8 8 34 985209 1130447 100048 51208 47918 2 7 455918 0 44218 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 35 8 8 34 985209 1130447 100048 47918 45660 2 7 441138 0 44218 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 35 8 8 34 985209 1130447 100048 45660 0 2 7 430699 0 44218 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 70143 0 44218 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.endAt part_14)))))

private theorem part_15 : entry 300 319 35 8 8 34 985209 1130447 100048 77483 74815 0 6 520259 44218 88437 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 35 8 8 34 985209 1130447 100048 74815 68381 2 6 508832 44218 66327 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 35 8 8 34 985209 1130447 100048 68381 62961 2 6 480037 44218 66327 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 35 8 8 34 985209 1130447 100048 62961 58846 2 6 454201 44218 66327 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 35 8 8 34 985209 1130447 100048 58846 55764 2 6 433432 44218 66327 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 35 8 8 34 985209 1130447 100048 55764 53743 2 6 417113 44218 66327 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 35 8 8 34 985209 1130447 100048 53743 52351 2 6 406009 44218 66327 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 35 8 8 34 985209 1130447 100048 52351 47810 2 7 398157 44218 55272 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 35 8 8 34 985209 1130447 100048 47810 44924 2 7 371218 44218 55272 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 35 8 8 34 985209 1130447 100048 44924 0 2 7 352864 44218 55272 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 35 8 8 34 985209 1130447 100048 52351 50140 2 7 377848 55272 66327 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 35 8 8 34 985209 1130447 100048 50140 48626 2 7 363682 55272 66327 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 35 8 8 34 985209 1130447 100048 48626 47399 2 7 353590 55272 66327 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 35 8 8 34 985209 1130447 100048 47399 45024 2 7 345150 55272 60799 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 35 8 8 34 985209 1130447 100048 45024 0 2 7 328063 55272 60799 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 35 8 8 34 985209 1130447 100048 47399 45704 2 7 331892 60799 66327 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 35 8 8 34 985209 1130447 100048 45704 0 2 7 318917 60799 66327 = true := by
  decide +kernel

private theorem chain_30 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 47399 55272 66327 :=
  ChainAt.split (mid:=60799) (ChainAt.cons part_31 (ChainAt.endAt part_32)) (ChainAt.cons part_33 (ChainAt.endAt part_34))

private theorem chain_29 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 48626 55272 66327 :=
  ChainAt.cons part_29 (chain_30)

private theorem chain_23 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 52351 44218 66327 :=
  ChainAt.split (mid:=55272) (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.endAt part_26))) (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29)))

private theorem part_35 : entry 300 319 35 8 8 34 985209 1130447 100048 74815 71323 2 6 483189 66327 88437 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 35 8 8 34 985209 1130447 100048 71323 67874 2 6 465941 66327 88437 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 35 8 8 34 985209 1130447 100048 67874 65076 2 6 448134 66327 88437 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 35 8 8 34 985209 1130447 100048 65076 62877 2 6 433047 66327 88437 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 35 8 8 34 985209 1130447 100048 62877 61280 2 6 420736 66327 88437 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 35 8 8 34 985209 1130447 100048 61280 59866 2 7 411517 66327 88437 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 35 8 8 34 985209 1130447 100048 59866 56746 2 7 403142 66327 77382 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 35 8 8 34 985209 1130447 100048 56746 54278 2 7 383874 66327 77382 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 35 8 8 34 985209 1130447 100048 54278 52398 2 7 367751 66327 77382 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 35 8 8 34 985209 1130447 100048 52398 50949 2 7 354858 66327 77382 = true := by
  decide +kernel

private theorem part_47 : entry 300 319 35 8 8 34 985209 1130447 100048 50949 48692 2 7 344509 66327 71854 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 35 8 8 34 985209 1130447 100048 48692 47004 2 7 327563 66327 71854 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 35 8 8 34 985209 1130447 100048 47004 0 2 7 314123 66327 71854 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 35 8 8 34 985209 1130447 100048 50949 48994 2 7 330631 71854 77382 = true := by
  decide +kernel

private theorem part_51 : entry 300 319 35 8 8 34 985209 1130447 100048 48994 47686 2 7 314836 71854 77382 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 35 8 8 34 985209 1130447 100048 47686 0 2 7 303659 71854 77382 = true := by
  decide +kernel

private theorem chain_46 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 50949 66327 77382 :=
  ChainAt.split (mid:=71854) (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.endAt part_49))) (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.endAt part_52)))

private theorem chain_44 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 54278 66327 77382 :=
  ChainAt.cons part_44 (ChainAt.cons part_45 (chain_46))

private theorem part_53 : entry 300 319 35 8 8 34 985209 1130447 100048 59866 57306 2 7 381861 77382 88437 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 35 8 8 34 985209 1130447 100048 57306 55342 2 7 364350 77382 88437 = true := by
  decide +kernel

private theorem part_55 : entry 300 319 35 8 8 34 985209 1130447 100048 55342 53789 2 7 350145 77382 88437 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 35 8 8 34 985209 1130447 100048 53789 51514 2 7 338360 77382 82909 = true := by
  decide +kernel

private theorem part_58 : entry 300 319 35 8 8 34 985209 1130447 100048 51514 49748 2 7 320049 77382 82909 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 35 8 8 34 985209 1130447 100048 49748 48468 2 7 304806 77382 82909 = true := by
  decide +kernel

private theorem part_60 : entry 300 319 35 8 8 34 985209 1130447 100048 48468 0 2 7 293075 77382 82909 = true := by
  decide +kernel

private theorem part_61 : entry 300 319 35 8 8 34 985209 1130447 100048 53789 51839 2 7 323334 82909 88437 = true := by
  decide +kernel

private theorem part_62 : entry 300 319 35 8 8 34 985209 1130447 100048 51839 50225 2 7 306271 82909 88437 = true := by
  decide +kernel

private theorem part_64 : entry 300 319 35 8 8 34 985209 1130447 100048 50225 48474 2 7 291075 82909 85673 = true := by
  decide +kernel

private theorem part_65 : entry 300 319 35 8 8 34 985209 1130447 100048 48474 0 2 7 273198 82909 85673 = true := by
  decide +kernel

private theorem part_66 : entry 300 319 35 8 8 34 985209 1130447 100048 50225 0 2 7 281085 85673 88437 = true := by
  decide +kernel

private theorem chain_63 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 50225 82909 88437 :=
  ChainAt.split (mid:=85673) (ChainAt.cons part_64 (ChainAt.endAt part_65)) (ChainAt.endAt part_66)

private theorem chain_56 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 53789 77382 88437 :=
  ChainAt.split (mid:=82909) (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.endAt part_60)))) (ChainAt.cons part_61 (ChainAt.cons part_62 (chain_63)))

private theorem chain_55 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 55342 77382 88437 :=
  ChainAt.cons part_55 (chain_56)

private theorem chain_41 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 59866 66327 88437 :=
  ChainAt.split (mid:=77382) (ChainAt.cons part_42 (ChainAt.cons part_43 (chain_44))) (ChainAt.cons part_53 (ChainAt.cons part_54 (chain_55)))

private theorem chain_16 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 74815 44218 88437 :=
  ChainAt.split (mid:=66327) (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (chain_23))))))) (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (chain_41)))))))

private theorem chain_7 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 77483 0 88437 :=
  ChainAt.split (mid:=44218) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_15 (chain_16))

private theorem part_67 : entry 300 319 35 8 8 34 985209 1130447 100048 80616 76552 0 6 483449 88437 1000000 = true := by
  decide +kernel

private theorem part_68 : entry 300 319 35 8 8 34 985209 1130447 100048 76552 74887 0 6 462116 88437 1000000 = true := by
  decide +kernel

private theorem part_70 : entry 300 319 35 8 8 34 985209 1130447 100048 74887 73082 0 7 453013 88437 125754 = true := by
  decide +kernel

private theorem part_72 : entry 300 319 35 8 8 34 985209 1130447 100048 73082 69960 2 7 442877 88437 107095 = true := by
  decide +kernel

private theorem part_73 : entry 300 319 35 8 8 34 985209 1130447 100048 69960 67042 2 7 424618 88437 107095 = true := by
  decide +kernel

private theorem part_74 : entry 300 319 35 8 8 34 985209 1130447 100048 67042 64569 2 7 406597 88437 107095 = true := by
  decide +kernel

private theorem part_75 : entry 300 319 35 8 8 34 985209 1130447 100048 64569 62606 2 7 390474 88437 107095 = true := by
  decide +kernel

private theorem part_76 : entry 300 319 35 8 8 34 985209 1130447 100048 62606 61117 2 7 377028 88437 107095 = true := by
  decide +kernel

private theorem part_77 : entry 300 319 35 8 8 34 985209 1130447 100048 61117 59744 2 7 366390 88437 107095 = true := by
  decide +kernel

private theorem part_79 : entry 300 319 35 8 8 34 985209 1130447 100048 59744 56870 2 7 356201 88437 97766 = true := by
  decide +kernel

private theorem part_80 : entry 300 319 35 8 8 34 985209 1130447 100048 56870 54695 2 7 333488 88437 97766 = true := by
  decide +kernel

private theorem part_81 : entry 300 319 35 8 8 34 985209 1130447 100048 54695 52875 2 7 314767 88437 97766 = true := by
  decide +kernel

private theorem part_82 : entry 300 319 35 8 8 34 985209 1130447 100048 52875 51455 2 7 297798 88437 97766 = true := by
  decide +kernel

private theorem part_84 : entry 300 319 35 8 8 34 985209 1130447 100048 51455 0 2 7 283519 88437 93101 = true := by
  decide +kernel

private theorem part_85 : entry 300 319 35 8 8 34 985209 1130447 100048 51455 0 2 7 264619 93101 97766 = true := by
  decide +kernel

private theorem chain_83 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 51455 88437 97766 :=
  ChainAt.split (mid:=93101) (ChainAt.endAt part_84) (ChainAt.endAt part_85)

private theorem chain_80 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 56870 88437 97766 :=
  ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (chain_83)))

private theorem part_86 : entry 300 319 35 8 8 34 985209 1130447 100048 59744 55921 2 7 331323 97766 107095 = true := by
  decide +kernel

private theorem part_87 : entry 300 319 35 8 8 34 985209 1130447 100048 55921 52973 2 7 295292 97766 107095 = true := by
  decide +kernel

private theorem part_88 : entry 300 319 35 8 8 34 985209 1130447 100048 52973 0 2 7 262092 97766 107095 = true := by
  decide +kernel

private theorem chain_87 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 55921 97766 107095 :=
  ChainAt.cons part_87 (ChainAt.endAt part_88)

private theorem chain_78 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 59744 88437 107095 :=
  ChainAt.split (mid:=97766) (ChainAt.cons part_79 (chain_80)) (ChainAt.cons part_86 (chain_87))

private theorem part_89 : entry 300 319 35 8 8 34 985209 1130447 100048 73082 68375 2 7 409774 107095 125754 = true := by
  decide +kernel

private theorem part_90 : entry 300 319 35 8 8 34 985209 1130447 100048 68375 64357 2 7 376473 107095 125754 = true := by
  decide +kernel

private theorem part_91 : entry 300 319 35 8 8 34 985209 1130447 100048 64357 60992 2 7 344326 107095 125754 = true := by
  decide +kernel

private theorem part_92 : entry 300 319 35 8 8 34 985209 1130447 100048 60992 58213 2 7 313524 107095 125754 = true := by
  decide +kernel

private theorem part_93 : entry 300 319 35 8 8 34 985209 1130447 100048 58213 55533 2 7 284013 107095 125754 = true := by
  decide +kernel

private theorem part_94 : entry 300 319 35 8 8 34 985209 1130447 100048 55533 0 2 7 249754 107095 125754 = true := by
  decide +kernel

private theorem chain_71 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 73082 88437 125754 :=
  ChainAt.split (mid:=107095) (ChainAt.cons part_72 (ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (ChainAt.cons part_76 (ChainAt.cons part_77 (chain_78))))))) (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.endAt part_94))))))

private theorem chain_70 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 74887 88437 125754 :=
  ChainAt.cons part_70 (chain_71)

private theorem part_95 : entry 300 319 35 8 8 34 985209 1130447 100048 74887 68857 0 7 381782 125754 1000000 = true := by
  decide +kernel

private theorem part_96 : entry 300 319 35 8 8 34 985209 1130447 100048 68857 65755 0 7 328423 125754 1000000 = true := by
  decide +kernel

private theorem part_97 : entry 300 319 35 8 8 34 985209 1130447 100048 65755 62100 2 7 294394 125754 1000000 = true := by
  decide +kernel

private theorem part_98 : entry 300 319 35 8 8 34 985209 1130447 100048 62100 0 2 7 241810 125754 1000000 = true := by
  decide +kernel

private theorem chain_95 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 74887 125754 1000000 :=
  ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (ChainAt.endAt part_98)))

private theorem chain_69 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 74887 88437 1000000 :=
  ChainAt.split (mid:=125754) (chain_70) (chain_95)

private theorem chain_5 : ChainAt 300 319 35 8 8 34 985209 1130447 100048 80616 0 1000000 :=
  ChainAt.split (mid:=88437) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_67 (ChainAt.cons part_68 (chain_69)))

private theorem covered : Covers 300 319 35 8 8 34 985209 1130447 100048 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 35 34 985209 1130447 100048 20 = true := by
  decide +kernel

theorem closeK8H34B35N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 34 ≤ B.card) (hu : B.card ≤ 35) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 34) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
