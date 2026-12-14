module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 8 to 8 and 44 to 47. -/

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


private theorem part_0 : entry 304 309 47 8 8 44 953410 1084501 136561 254000 166323 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 47 8 8 44 953410 1084501 136561 166323 127183 0 5 818989 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 47 8 8 44 953410 1084501 136561 127183 117983 0 5 716589 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 47 8 8 44 953410 1084501 136561 117983 112415 0 6 690308 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 304 309 47 8 8 44 953410 1084501 136561 112415 110289 0 6 673901 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 304 309 47 8 8 44 953410 1084501 136561 110289 106516 0 7 667530 0 126221 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 47 8 8 44 953410 1084501 136561 106516 97030 0 8 656070 0 63110 = true := by
  decide +kernel

private theorem part_9 : entry 304 309 47 8 8 44 953410 1084501 136561 97030 90390 2 8 626327 0 63110 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 47 8 8 44 953410 1084501 136561 90390 83696 2 8 604633 0 63110 = true := by
  decide +kernel

private theorem part_11 : entry 304 309 47 8 8 44 953410 1084501 136561 83696 78216 2 8 581940 0 63110 = true := by
  decide +kernel

private theorem part_12 : entry 304 309 47 8 8 44 953410 1084501 136561 78216 0 2 8 562677 0 63110 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 97030 0 63110 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem part_13 : entry 304 309 47 8 8 44 953410 1084501 136561 106516 103478 0 7 617649 63110 126221 = true := by
  decide +kernel

private theorem part_15 : entry 304 309 47 8 8 44 953410 1084501 136561 103478 97046 2 7 606514 63110 94665 = true := by
  decide +kernel

private theorem part_16 : entry 304 309 47 8 8 44 953410 1084501 136561 97046 90541 2 7 582145 63110 94665 = true := by
  decide +kernel

private theorem part_17 : entry 304 309 47 8 8 44 953410 1084501 136561 90541 84456 2 7 556268 63110 94665 = true := by
  decide +kernel

private theorem part_18 : entry 304 309 47 8 8 44 953410 1084501 136561 84456 79158 2 7 530758 63110 94665 = true := by
  decide +kernel

private theorem part_19 : entry 304 309 47 8 8 44 953410 1084501 136561 79158 74699 2 7 507347 63110 94665 = true := by
  decide +kernel

private theorem part_20 : entry 304 309 47 8 8 44 953410 1084501 136561 74699 71042 2 7 486634 63110 94665 = true := by
  decide +kernel

private theorem part_21 : entry 304 309 47 8 8 44 953410 1084501 136561 71042 0 2 7 468851 63110 94665 = true := by
  decide +kernel

private theorem part_22 : entry 304 309 47 8 8 44 953410 1084501 136561 103478 101397 2 7 581263 94665 126221 = true := by
  decide +kernel

private theorem part_23 : entry 304 309 47 8 8 44 953410 1084501 136561 101397 98926 2 7 572572 94665 126221 = true := by
  decide +kernel

private theorem part_24 : entry 304 309 47 8 8 44 953410 1084501 136561 98926 96283 2 7 562042 94665 126221 = true := by
  decide +kernel

private theorem part_25 : entry 304 309 47 8 8 44 953410 1084501 136561 96283 93548 2 7 550507 94665 126221 = true := by
  decide +kernel

private theorem part_26 : entry 304 309 47 8 8 44 953410 1084501 136561 93548 91016 2 7 538253 94665 126221 = true := by
  decide +kernel

private theorem part_27 : entry 304 309 47 8 8 44 953410 1084501 136561 91016 89142 2 7 526597 94665 126221 = true := by
  decide +kernel

private theorem part_28 : entry 304 309 47 8 8 44 953410 1084501 136561 89142 87246 2 7 517761 94665 126221 = true := by
  decide +kernel

private theorem part_29 : entry 304 309 47 8 8 44 953410 1084501 136561 87246 85425 2 7 508628 94665 126221 = true := by
  decide +kernel

private theorem part_30 : entry 304 309 47 8 8 44 953410 1084501 136561 85425 83728 2 7 499660 94665 126221 = true := by
  decide +kernel

private theorem part_31 : entry 304 309 47 8 8 44 953410 1084501 136561 83728 82523 2 7 491120 94665 126221 = true := by
  decide +kernel

private theorem part_32 : entry 304 309 47 8 8 44 953410 1084501 136561 82523 81293 2 7 484941 94665 126221 = true := by
  decide +kernel

private theorem part_34 : entry 304 309 47 8 8 44 953410 1084501 136561 81293 77591 2 7 478530 94665 110443 = true := by
  decide +kernel

private theorem part_35 : entry 304 309 47 8 8 44 953410 1084501 136561 77591 74468 2 8 458548 94665 110443 = true := by
  decide +kernel

private theorem part_36 : entry 304 309 47 8 8 44 953410 1084501 136561 74468 72042 2 8 440787 94665 110443 = true := by
  decide +kernel

private theorem part_37 : entry 304 309 47 8 8 44 953410 1084501 136561 72042 70294 2 8 426328 94665 110443 = true := by
  decide +kernel

private theorem part_38 : entry 304 309 47 8 8 44 953410 1084501 136561 70294 0 2 8 415501 94665 110443 = true := by
  decide +kernel

private theorem part_39 : entry 304 309 47 8 8 44 953410 1084501 136561 81293 78128 2 7 455075 110443 126221 = true := by
  decide +kernel

private theorem part_40 : entry 304 309 47 8 8 44 953410 1084501 136561 78128 75738 2 7 435994 110443 126221 = true := by
  decide +kernel

private theorem part_41 : entry 304 309 47 8 8 44 953410 1084501 136561 75738 73668 2 7 420801 110443 126221 = true := by
  decide +kernel

private theorem part_42 : entry 304 309 47 8 8 44 953410 1084501 136561 73668 72180 2 8 407007 110443 126221 = true := by
  decide +kernel

private theorem part_43 : entry 304 309 47 8 8 44 953410 1084501 136561 72180 0 2 8 396676 110443 126221 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 81293 94665 126221 :=
  ChainAt.split (mid:=110443) (ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.endAt part_38))))) (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.endAt part_43)))))

private theorem chain_31 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 83728 94665 126221 :=
  ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33))

private theorem chain_14 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 103478 63110 126221 :=
  ChainAt.split (mid:=94665) (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.endAt part_21))))))) (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.cons part_30 (chain_31))))))))))

private theorem chain_7 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 106516 0 126221 :=
  ChainAt.split (mid:=63110) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_13 (chain_14))

private theorem part_44 : entry 304 309 47 8 8 44 953410 1084501 136561 110289 104032 0 7 581933 126221 1000000 = true := by
  decide +kernel

private theorem part_45 : entry 304 309 47 8 8 44 953410 1084501 136561 104032 102049 0 7 553369 126221 1000000 = true := by
  decide +kernel

private theorem part_47 : entry 304 309 47 8 8 44 953410 1084501 136561 102049 100089 0 7 543905 126221 178467 = true := by
  decide +kernel

private theorem part_49 : entry 304 309 47 8 8 44 953410 1084501 136561 100089 95662 2 7 534334 126221 152344 = true := by
  decide +kernel

private theorem part_50 : entry 304 309 47 8 8 44 953410 1084501 136561 95662 91406 2 7 511835 126221 152344 = true := by
  decide +kernel

private theorem part_51 : entry 304 309 47 8 8 44 953410 1084501 136561 91406 87881 2 8 488880 126221 152344 = true := by
  decide +kernel

private theorem part_52 : entry 304 309 47 8 8 44 953410 1084501 136561 87881 84579 2 8 468692 126221 152344 = true := by
  decide +kernel

private theorem part_53 : entry 304 309 47 8 8 44 953410 1084501 136561 84579 81953 2 8 448626 126221 152344 = true := by
  decide +kernel

private theorem part_54 : entry 304 309 47 8 8 44 953410 1084501 136561 81953 79684 2 8 431717 126221 152344 = true := by
  decide +kernel

private theorem part_55 : entry 304 309 47 8 8 44 953410 1084501 136561 79684 77853 2 8 416306 126221 152344 = true := by
  decide +kernel

private theorem part_56 : entry 304 309 47 8 8 44 953410 1084501 136561 77853 76441 2 8 403237 126221 152344 = true := by
  decide +kernel

private theorem part_57 : entry 304 309 47 8 8 44 953410 1084501 136561 76441 0 2 8 392717 126221 152344 = true := by
  decide +kernel

private theorem part_58 : entry 304 309 47 8 8 44 953410 1084501 136561 100089 95018 2 7 500463 152344 178467 = true := by
  decide +kernel

private theorem part_59 : entry 304 309 47 8 8 44 953410 1084501 136561 95018 90074 2 7 469673 152344 178467 = true := by
  decide +kernel

private theorem part_60 : entry 304 309 47 8 8 44 953410 1084501 136561 90074 86021 2 8 436422 152344 178467 = true := by
  decide +kernel

private theorem part_61 : entry 304 309 47 8 8 44 953410 1084501 136561 86021 82451 2 8 405888 152344 178467 = true := by
  decide +kernel

private theorem part_62 : entry 304 309 47 8 8 44 953410 1084501 136561 82451 79642 2 8 375507 152344 178467 = true := by
  decide +kernel

private theorem part_63 : entry 304 309 47 8 8 44 953410 1084501 136561 79642 0 2 8 348263 152344 178467 = true := by
  decide +kernel

private theorem chain_48 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 100089 126221 178467 :=
  ChainAt.split (mid:=152344) (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.endAt part_57))))))))) (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.endAt part_63))))))

private theorem chain_47 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 102049 126221 178467 :=
  ChainAt.cons part_47 (chain_48)

private theorem part_64 : entry 304 309 47 8 8 44 953410 1084501 136561 102049 97483 0 7 470094 178467 1000000 = true := by
  decide +kernel

private theorem part_65 : entry 304 309 47 8 8 44 953410 1084501 136561 97483 95293 2 7 436455 178467 1000000 = true := by
  decide +kernel

private theorem part_66 : entry 304 309 47 8 8 44 953410 1084501 136561 95293 92322 2 7 418632 178467 1000000 = true := by
  decide +kernel

private theorem part_67 : entry 304 309 47 8 8 44 953410 1084501 136561 92322 88334 2 8 392050 178467 1000000 = true := by
  decide +kernel

private theorem part_68 : entry 304 309 47 8 8 44 953410 1084501 136561 88334 83192 2 8 349886 178467 1000000 = true := by
  decide +kernel

private theorem part_69 : entry 304 309 47 8 8 44 953410 1084501 136561 83192 0 2 8 269463 178467 1000000 = true := by
  decide +kernel

private theorem chain_64 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 102049 178467 1000000 :=
  ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.endAt part_69)))))

private theorem chain_46 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 102049 126221 1000000 :=
  ChainAt.split (mid:=178467) (chain_47) (chain_64)

private theorem chain_5 : ChainAt 304 309 47 8 8 44 953410 1084501 136561 110289 0 1000000 :=
  ChainAt.split (mid:=126221) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_44 (ChainAt.cons part_45 (chain_46)))

private theorem covered : Covers 304 309 47 8 8 44 953410 1084501 136561 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 304 8 47 44 953410 1084501 136561 6 = true := by
  decide +kernel

theorem closeK8H44B47N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 44 ≤ B.card) (hu : B.card ≤ 47) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
