module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 7 and an avoider of size between 21 and 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini7v21h35n369m399_0 : entry 369 399 35 8586 88059 7 7 21 254000 158570 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_1 : entry 369 399 35 8586 88059 7 7 21 158570 104551 1 2 799751 0 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_2 : entry 369 399 35 8586 88059 7 7 21 104551 81129 1 3 650021 0 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_3 : entry 369 399 35 8586 88059 7 7 21 81129 71373 1 3 572998 0 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_4 : entry 369 399 35 8586 88059 7 7 21 71373 67899 1 3 537649 0 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_6 : entry 369 399 35 8586 88059 7 7 21 67899 61045 1 4 524483 0 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_7 : entry 369 399 35 8586 88059 7 7 21 61045 58650 1 4 497480 0 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_9 : entry 369 399 35 8586 88059 7 7 21 58650 55214 1 4 487690 0 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_11 : entry 369 399 35 8586 88059 7 7 21 55214 46767 2 4 473288 0 18316 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_12 : entry 369 399 35 8586 88059 7 7 21 46767 36204 2 5 435848 0 18316 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_13 : entry 369 399 35 8586 88059 7 7 21 36204 24626 2 5 383881 0 18316 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_14 : entry 369 399 35 8586 88059 7 7 21 24626 14090 2 5 317188 0 18316 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_15 : entry 369 399 35 8586 88059 7 7 21 14090 5422 2 5 240737 0 18316 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_16 : entry 369 399 35 8586 88059 7 7 21 5422 0 2 5 150603 0 18316 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_13 : ChainAt 369 399 35 8586 88059 7 7 21 36204 0 18316 :=
  ChainAt.cons partMini7v21h35n369m399_13 (ChainAt.cons partMini7v21h35n369m399_14 (ChainAt.cons partMini7v21h35n369m399_15 (ChainAt.endAt partMini7v21h35n369m399_16)))

private theorem partMini7v21h35n369m399_17 : entry 369 399 35 8586 88059 7 7 21 55214 51316 2 4 451254 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_18 : entry 369 399 35 8586 88059 7 7 21 51316 46409 2 4 432707 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_19 : entry 369 399 35 8586 88059 7 7 21 46409 40741 2 4 408095 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_20 : entry 369 399 35 8586 88059 7 7 21 40741 34060 2 5 377554 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_21 : entry 369 399 35 8586 88059 7 7 21 34060 26961 2 5 337789 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_22 : entry 369 399 35 8586 88059 7 7 21 26961 20115 2 5 289134 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_23 : entry 369 399 35 8586 88059 7 7 21 20115 13811 2 5 231802 18316 36633 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_24 : entry 369 399 35 8586 88059 7 7 21 13811 5629 2 5 159300 18316 36633 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_25 : ChainAt 369 399 35 8586 88059 7 7 21 5629 18316 36633 :=
  ChainAt.close (by decide +kernel : min 36633 (Maple.exteriorCost 5629) < 18316)

private theorem chainMini7v21h35n369m399_19 : ChainAt 369 399 35 8586 88059 7 7 21 46409 18316 36633 :=
  ChainAt.cons partMini7v21h35n369m399_19 (ChainAt.cons partMini7v21h35n369m399_20 (ChainAt.cons partMini7v21h35n369m399_21 (ChainAt.cons partMini7v21h35n369m399_22 (ChainAt.cons partMini7v21h35n369m399_23 (ChainAt.cons partMini7v21h35n369m399_24 (chainMini7v21h35n369m399_25))))))

private theorem chainMini7v21h35n369m399_10 : ChainAt 369 399 35 8586 88059 7 7 21 55214 0 36633 :=
  ChainAt.split (mid:=18316) (ChainAt.cons partMini7v21h35n369m399_11 (ChainAt.cons partMini7v21h35n369m399_12 (chainMini7v21h35n369m399_13))) (ChainAt.cons partMini7v21h35n369m399_17 (ChainAt.cons partMini7v21h35n369m399_18 (chainMini7v21h35n369m399_19)))

private theorem partMini7v21h35n369m399_26 : entry 369 399 35 8586 88059 7 7 21 58650 56683 1 4 443299 36633 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_28 : entry 369 399 35 8586 88059 7 7 21 56683 54837 2 4 433424 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_29 : entry 369 399 35 8586 88059 7 7 21 54837 52524 2 4 423926 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_30 : entry 369 399 35 8586 88059 7 7 21 52524 49812 2 4 411682 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_31 : entry 369 399 35 8586 88059 7 7 21 49812 46794 2 4 396792 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_32 : entry 369 399 35 8586 88059 7 7 21 46794 43147 2 5 379455 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_33 : entry 369 399 35 8586 88059 7 7 21 43147 38949 2 5 357243 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_34 : entry 369 399 35 8586 88059 7 7 21 38949 34368 2 5 329574 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_35 : entry 369 399 35 8586 88059 7 7 21 34368 29663 2 5 295991 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_36 : entry 369 399 35 8586 88059 7 7 21 29663 24789 2 5 256134 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_37 : entry 369 399 35 8586 88059 7 7 21 24789 18650 2 5 204989 36633 54950 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_38 : entry 369 399 35 8586 88059 7 7 21 18650 8728 2 5 91697 36633 54950 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_39 : ChainAt 369 399 35 8586 88059 7 7 21 8728 36633 54950 :=
  ChainAt.close (by decide +kernel : min 54950 (Maple.exteriorCost 8728) < 36633)

private theorem chainMini7v21h35n369m399_30 : ChainAt 369 399 35 8586 88059 7 7 21 52524 36633 54950 :=
  ChainAt.cons partMini7v21h35n369m399_30 (ChainAt.cons partMini7v21h35n369m399_31 (ChainAt.cons partMini7v21h35n369m399_32 (ChainAt.cons partMini7v21h35n369m399_33 (ChainAt.cons partMini7v21h35n369m399_34 (ChainAt.cons partMini7v21h35n369m399_35 (ChainAt.cons partMini7v21h35n369m399_36 (ChainAt.cons partMini7v21h35n369m399_37 (ChainAt.cons partMini7v21h35n369m399_38 (chainMini7v21h35n369m399_39)))))))))

private theorem partMini7v21h35n369m399_40 : entry 369 399 35 8586 88059 7 7 21 56683 53308 1 4 404480 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_41 : entry 369 399 35 8586 88059 7 7 21 53308 50567 2 4 384400 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_42 : entry 369 399 35 8586 88059 7 7 21 50567 47269 2 4 367133 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_43 : entry 369 399 35 8586 88059 7 7 21 47269 43484 2 5 344982 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_44 : entry 369 399 35 8586 88059 7 7 21 43484 39291 2 5 317235 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_45 : entry 369 399 35 8586 88059 7 7 21 39291 34467 2 5 282524 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_46 : entry 369 399 35 8586 88059 7 7 21 34467 28566 2 5 234317 54950 73267 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_47 : entry 369 399 35 8586 88059 7 7 21 28566 18368 2 5 144212 54950 73267 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_48 : ChainAt 369 399 35 8586 88059 7 7 21 18368 54950 73267 :=
  ChainAt.close (by decide +kernel : min 73267 (Maple.exteriorCost 18368) < 54950)

private theorem chainMini7v21h35n369m399_42 : ChainAt 369 399 35 8586 88059 7 7 21 50567 54950 73267 :=
  ChainAt.cons partMini7v21h35n369m399_42 (ChainAt.cons partMini7v21h35n369m399_43 (ChainAt.cons partMini7v21h35n369m399_44 (ChainAt.cons partMini7v21h35n369m399_45 (ChainAt.cons partMini7v21h35n369m399_46 (ChainAt.cons partMini7v21h35n369m399_47 (chainMini7v21h35n369m399_48))))))

private theorem chainMini7v21h35n369m399_27 : ChainAt 369 399 35 8586 88059 7 7 21 56683 36633 73267 :=
  ChainAt.split (mid:=54950) (ChainAt.cons partMini7v21h35n369m399_28 (ChainAt.cons partMini7v21h35n369m399_29 (chainMini7v21h35n369m399_30))) (ChainAt.cons partMini7v21h35n369m399_40 (ChainAt.cons partMini7v21h35n369m399_41 (chainMini7v21h35n369m399_42)))

private theorem chainMini7v21h35n369m399_8 : ChainAt 369 399 35 8586 88059 7 7 21 58650 0 73267 :=
  ChainAt.split (mid:=36633) (ChainAt.cons partMini7v21h35n369m399_9 (chainMini7v21h35n369m399_10)) (ChainAt.cons partMini7v21h35n369m399_26 (chainMini7v21h35n369m399_27))

private theorem partMini7v21h35n369m399_49 : entry 369 399 35 8586 88059 7 7 21 67899 61460 1 4 437753 73267 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_50 : entry 369 399 35 8586 88059 7 7 21 61460 58426 1 4 400135 73267 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_51 : entry 369 399 35 8586 88059 7 7 21 58426 56008 1 4 380802 73267 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_53 : entry 369 399 35 8586 88059 7 7 21 56008 53377 1 4 364466 73267 96189 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_55 : entry 369 399 35 8586 88059 7 7 21 53377 50095 2 4 345566 73267 84728 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_56 : entry 369 399 35 8586 88059 7 7 21 50095 46415 2 4 319941 73267 84728 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_57 : entry 369 399 35 8586 88059 7 7 21 46415 42189 2 5 287538 73267 84728 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_58 : entry 369 399 35 8586 88059 7 7 21 42189 37116 2 5 242704 73267 84728 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_59 : entry 369 399 35 8586 88059 7 7 21 37116 28392 2 5 162030 73267 84728 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_60 : ChainAt 369 399 35 8586 88059 7 7 21 28392 73267 84728 :=
  ChainAt.close (by decide +kernel : min 84728 (Maple.exteriorCost 28392) < 73267)

private theorem chainMini7v21h35n369m399_56 : ChainAt 369 399 35 8586 88059 7 7 21 50095 73267 84728 :=
  ChainAt.cons partMini7v21h35n369m399_56 (ChainAt.cons partMini7v21h35n369m399_57 (ChainAt.cons partMini7v21h35n369m399_58 (ChainAt.cons partMini7v21h35n369m399_59 (chainMini7v21h35n369m399_60))))

private theorem partMini7v21h35n369m399_61 : entry 369 399 35 8586 88059 7 7 21 53377 50314 2 5 314405 84728 96189 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_62 : entry 369 399 35 8586 88059 7 7 21 50314 46616 2 5 285493 84728 96189 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_63 : entry 369 399 35 8586 88059 7 7 21 46616 41962 2 5 243584 84728 96189 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_64 : entry 369 399 35 8586 88059 7 7 21 41962 33567 2 5 162701 84728 96189 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_65 : ChainAt 369 399 35 8586 88059 7 7 21 33567 84728 96189 :=
  ChainAt.close (by decide +kernel : min 96189 (Maple.exteriorCost 33567) < 84728)

private theorem chainMini7v21h35n369m399_62 : ChainAt 369 399 35 8586 88059 7 7 21 50314 84728 96189 :=
  ChainAt.cons partMini7v21h35n369m399_62 (ChainAt.cons partMini7v21h35n369m399_63 (ChainAt.cons partMini7v21h35n369m399_64 (chainMini7v21h35n369m399_65)))

private theorem chainMini7v21h35n369m399_54 : ChainAt 369 399 35 8586 88059 7 7 21 53377 73267 96189 :=
  ChainAt.split (mid:=84728) (ChainAt.cons partMini7v21h35n369m399_55 (chainMini7v21h35n369m399_56)) (ChainAt.cons partMini7v21h35n369m399_61 (chainMini7v21h35n369m399_62))

private theorem partMini7v21h35n369m399_66 : entry 369 399 35 8586 88059 7 7 21 56008 51446 1 4 301777 96189 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_67 : entry 369 399 35 8586 88059 7 7 21 51446 47209 2 5 250050 96189 1000000 = true := by
  decide +kernel

private theorem partMini7v21h35n369m399_68 : entry 369 399 35 8586 88059 7 7 21 47209 39829 2 5 175090 96189 1000000 = true := by
  decide +kernel

private theorem chainMini7v21h35n369m399_69 : ChainAt 369 399 35 8586 88059 7 7 21 39829 96189 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 39829) < 96189)

private theorem chainMini7v21h35n369m399_52 : ChainAt 369 399 35 8586 88059 7 7 21 56008 73267 1000000 :=
  ChainAt.split (mid:=96189) (ChainAt.cons partMini7v21h35n369m399_53 (chainMini7v21h35n369m399_54)) (ChainAt.cons partMini7v21h35n369m399_66 (ChainAt.cons partMini7v21h35n369m399_67 (ChainAt.cons partMini7v21h35n369m399_68 (chainMini7v21h35n369m399_69))))

private theorem chainMini7v21h35n369m399_5 : ChainAt 369 399 35 8586 88059 7 7 21 67899 0 1000000 :=
  ChainAt.split (mid:=73267) (ChainAt.cons partMini7v21h35n369m399_6 (ChainAt.cons partMini7v21h35n369m399_7 (chainMini7v21h35n369m399_8))) (ChainAt.cons partMini7v21h35n369m399_49 (ChainAt.cons partMini7v21h35n369m399_50 (ChainAt.cons partMini7v21h35n369m399_51 (chainMini7v21h35n369m399_52))))

theorem coverMini7v21h35n369m399 : Covers 369 399 35 8586 88059 7 7 21 :=
  ChainAt.cons partMini7v21h35n369m399_0 (ChainAt.cons partMini7v21h35n369m399_1 (ChainAt.cons partMini7v21h35n369m399_2 (ChainAt.cons partMini7v21h35n369m399_3 (ChainAt.cons partMini7v21h35n369m399_4 (chainMini7v21h35n369m399_5)))))

private theorem gainMini7v21h35n369m399 : WorstPoint.Gram.checkGain false 7 8487 369 31 = true := by
  decide +kernel

private theorem tollMini7v21h35n369m399 : PairRay.CrestPrime.toll 369 399 7 399 ≤ 8586*369 := by
  decide +kernel

theorem rangeMini7v21h35n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 7 ≤ Y.card) (hY : Y.card ≤ 7) (hb : 21 ≤ B.card) (hB : B.card ≤ 35) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=7) (H:=7) (p:=8586) (L:=88059) (m:=35) (v:=21) (P:=8487)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini7v21h35n369m399 (by decide) gainMini7v21h35n369m399
    (by decide) (by decide) coverMini7v21h35n369m399

end Conjectures.Erdos272.ShortBound.Skerry
