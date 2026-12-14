module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 9 and 9 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k9v21_0 : entry 400 449 36 10460 90816 9 9 21 254000 184150 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_1 : entry 400 449 36 10460 90816 9 9 21 184150 144488 1 2 860755 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_2 : entry 400 449 36 10460 90816 9 9 21 144488 123943 1 2 762732 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_3 : entry 400 449 36 10460 90816 9 9 21 123943 109864 1 3 706611 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_4 : entry 400 449 36 10460 90816 9 9 21 109864 100879 1 3 665415 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_5 : entry 400 449 36 10460 90816 9 9 21 100879 95921 1 4 637730 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_6 : entry 400 449 36 10460 90816 9 9 21 95921 93543 1 4 621923 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_8 : entry 400 449 36 10460 90816 9 9 21 93543 85836 1 4 614197 0 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_9 : entry 400 449 36 10460 90816 9 9 21 85836 82943 1 4 588456 0 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_11 : entry 400 449 36 10460 90816 9 9 21 82943 72367 2 4 578497 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_12 : entry 400 449 36 10460 90816 9 9 21 72367 63132 2 5 540523 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_13 : entry 400 449 36 10460 90816 9 9 21 63132 55046 2 5 505022 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_14 : entry 400 449 36 10460 90816 9 9 21 55046 48563 2 5 471738 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_15 : entry 400 449 36 10460 90816 9 9 21 48563 43591 2 5 443241 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_16 : entry 400 449 36 10460 90816 9 9 21 43591 39877 2 5 420070 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_17 : entry 400 449 36 10460 90816 9 9 21 39877 37157 2 5 401885 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_18 : entry 400 449 36 10460 90816 9 9 21 37157 35074 2 5 388024 0 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_20 : entry 400 449 36 10460 90816 9 9 21 35074 27662 2 5 377062 0 26113 = true := by
  decide +kernel

private theorem partMini400k9v21_21 : entry 400 449 36 10460 90816 9 9 21 27662 19846 3 5 335138 0 26113 = true := by
  decide +kernel

private theorem partMini400k9v21_22 : entry 400 449 36 10460 90816 9 9 21 19846 11114 3 6 284252 0 26113 = true := by
  decide +kernel

private theorem partMini400k9v21_23 : entry 400 449 36 10460 90816 9 9 21 11114 1040 3 6 213346 0 26113 = true := by
  decide +kernel

private theorem partMini400k9v21_24 : entry 400 449 36 10460 90816 9 9 21 1040 0 3 7 66999 0 26113 = true := by
  decide +kernel

private theorem partMini400k9v21_25 : entry 400 449 36 10460 90816 9 9 21 35074 31490 2 6 326526 26113 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_26 : entry 400 449 36 10460 90816 9 9 21 31490 27570 3 6 301406 26113 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_27 : entry 400 449 36 10460 90816 9 9 21 27570 22895 3 6 270968 26113 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_28 : entry 400 449 36 10460 90816 9 9 21 22895 15970 3 6 228703 26113 52227 = true := by
  decide +kernel

private theorem partMini400k9v21_29 : entry 400 449 36 10460 90816 9 9 21 15970 3377 3 6 139681 26113 52227 = true := by
  decide +kernel

private theorem chainMini400k9v21_30 : ChainAt 400 449 36 10460 90816 9 9 21 3377 26113 52227 :=
  ChainAt.close (by decide +kernel : min 52227 (Maple.exteriorCost 3377) < 26113)

private theorem chainMini400k9v21_19 : ChainAt 400 449 36 10460 90816 9 9 21 35074 0 52227 :=
  ChainAt.split (mid:=26113) (ChainAt.cons partMini400k9v21_20 (ChainAt.cons partMini400k9v21_21 (ChainAt.cons partMini400k9v21_22 (ChainAt.cons partMini400k9v21_23 (ChainAt.endAt partMini400k9v21_24))))) (ChainAt.cons partMini400k9v21_25 (ChainAt.cons partMini400k9v21_26 (ChainAt.cons partMini400k9v21_27 (ChainAt.cons partMini400k9v21_28 (ChainAt.cons partMini400k9v21_29 (chainMini400k9v21_30))))))

private theorem chainMini400k9v21_13 : ChainAt 400 449 36 10460 90816 9 9 21 63132 0 52227 :=
  ChainAt.cons partMini400k9v21_13 (ChainAt.cons partMini400k9v21_14 (ChainAt.cons partMini400k9v21_15 (ChainAt.cons partMini400k9v21_16 (ChainAt.cons partMini400k9v21_17 (ChainAt.cons partMini400k9v21_18 (chainMini400k9v21_19))))))

private theorem partMini400k9v21_31 : entry 400 449 36 10460 90816 9 9 21 82943 77171 2 4 534358 52227 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_32 : entry 400 449 36 10460 90816 9 9 21 77171 71714 2 4 509653 52227 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_33 : entry 400 449 36 10460 90816 9 9 21 71714 67494 2 4 484994 52227 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_34 : entry 400 449 36 10460 90816 9 9 21 67494 64192 2 4 464910 52227 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_35 : entry 400 449 36 10460 90816 9 9 21 64192 61144 2 4 448481 52227 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_36 : entry 400 449 36 10460 90816 9 9 21 61144 58992 2 4 432682 52227 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_38 : entry 400 449 36 10460 90816 9 9 21 58992 51355 2 5 421118 52227 78340 = true := by
  decide +kernel

private theorem partMini400k9v21_39 : entry 400 449 36 10460 90816 9 9 21 51355 45057 2 5 376742 52227 78340 = true := by
  decide +kernel

private theorem partMini400k9v21_40 : entry 400 449 36 10460 90816 9 9 21 45057 40147 2 5 334909 52227 78340 = true := by
  decide +kernel

private theorem partMini400k9v21_41 : entry 400 449 36 10460 90816 9 9 21 40147 36265 2 5 297342 52227 78340 = true := by
  decide +kernel

private theorem partMini400k9v21_42 : entry 400 449 36 10460 90816 9 9 21 36265 32259 2 6 262895 52227 78340 = true := by
  decide +kernel

private theorem partMini400k9v21_43 : entry 400 449 36 10460 90816 9 9 21 32259 24126 3 6 219984 52227 78340 = true := by
  decide +kernel

private theorem chainMini400k9v21_44 : ChainAt 400 449 36 10460 90816 9 9 21 24126 52227 78340 :=
  ChainAt.close (by decide +kernel : min 78340 (Maple.exteriorCost 24126) < 52227)

private theorem partMini400k9v21_45 : entry 400 449 36 10460 90816 9 9 21 58992 53769 2 5 373116 78340 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_46 : entry 400 449 36 10460 90816 9 9 21 53769 49435 2 5 334874 78340 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_47 : entry 400 449 36 10460 90816 9 9 21 49435 45723 2 5 298090 78340 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_48 : entry 400 449 36 10460 90816 9 9 21 45723 39994 2 5 260699 78340 104454 = true := by
  decide +kernel

private theorem partMini400k9v21_49 : entry 400 449 36 10460 90816 9 9 21 39994 30548 3 6 177965 78340 104454 = true := by
  decide +kernel

private theorem chainMini400k9v21_50 : ChainAt 400 449 36 10460 90816 9 9 21 30548 78340 104454 :=
  ChainAt.close (by decide +kernel : min 104454 (Maple.exteriorCost 30548) < 78340)

private theorem chainMini400k9v21_37 : ChainAt 400 449 36 10460 90816 9 9 21 58992 52227 104454 :=
  ChainAt.split (mid:=78340) (ChainAt.cons partMini400k9v21_38 (ChainAt.cons partMini400k9v21_39 (ChainAt.cons partMini400k9v21_40 (ChainAt.cons partMini400k9v21_41 (ChainAt.cons partMini400k9v21_42 (ChainAt.cons partMini400k9v21_43 (chainMini400k9v21_44))))))) (ChainAt.cons partMini400k9v21_45 (ChainAt.cons partMini400k9v21_46 (ChainAt.cons partMini400k9v21_47 (ChainAt.cons partMini400k9v21_48 (ChainAt.cons partMini400k9v21_49 (chainMini400k9v21_50))))))

private theorem chainMini400k9v21_33 : ChainAt 400 449 36 10460 90816 9 9 21 71714 52227 104454 :=
  ChainAt.cons partMini400k9v21_33 (ChainAt.cons partMini400k9v21_34 (ChainAt.cons partMini400k9v21_35 (ChainAt.cons partMini400k9v21_36 (chainMini400k9v21_37))))

private theorem chainMini400k9v21_10 : ChainAt 400 449 36 10460 90816 9 9 21 82943 0 104454 :=
  ChainAt.split (mid:=52227) (ChainAt.cons partMini400k9v21_11 (ChainAt.cons partMini400k9v21_12 (chainMini400k9v21_13))) (ChainAt.cons partMini400k9v21_31 (ChainAt.cons partMini400k9v21_32 (chainMini400k9v21_33)))

private theorem partMini400k9v21_51 : entry 400 449 36 10460 90816 9 9 21 93543 84616 1 4 526686 104454 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_52 : entry 400 449 36 10460 90816 9 9 21 84616 79455 1 4 481743 104454 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_53 : entry 400 449 36 10460 90816 9 9 21 79455 76835 1 4 453109 104454 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_54 : entry 400 449 36 10460 90816 9 9 21 76835 74903 1 4 437624 104454 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_56 : entry 400 449 36 10460 90816 9 9 21 74903 68870 2 4 425725 104454 133781 = true := by
  decide +kernel

private theorem partMini400k9v21_57 : entry 400 449 36 10460 90816 9 9 21 68870 64166 2 4 385312 104454 133781 = true := by
  decide +kernel

private theorem partMini400k9v21_58 : entry 400 449 36 10460 90816 9 9 21 64166 60049 2 5 349166 104454 133781 = true := by
  decide +kernel

private theorem partMini400k9v21_59 : entry 400 449 36 10460 90816 9 9 21 60049 55388 2 5 312378 104454 133781 = true := by
  decide +kernel

private theorem partMini400k9v21_60 : entry 400 449 36 10460 90816 9 9 21 55388 47750 2 5 260430 104454 133781 = true := by
  decide +kernel

private theorem chainMini400k9v21_61 : ChainAt 400 449 36 10460 90816 9 9 21 47750 104454 133781 :=
  ChainAt.close (by decide +kernel : min 133781 (Maple.exteriorCost 47750) < 104454)

private theorem chainMini400k9v21_56 : ChainAt 400 449 36 10460 90816 9 9 21 74903 104454 133781 :=
  ChainAt.cons partMini400k9v21_56 (ChainAt.cons partMini400k9v21_57 (ChainAt.cons partMini400k9v21_58 (ChainAt.cons partMini400k9v21_59 (ChainAt.cons partMini400k9v21_60 (chainMini400k9v21_61)))))

private theorem partMini400k9v21_62 : entry 400 449 36 10460 90816 9 9 21 74903 69602 2 5 359771 133781 1000000 = true := by
  decide +kernel

private theorem partMini400k9v21_63 : entry 400 449 36 10460 90816 9 9 21 69602 62085 2 5 305820 133781 1000000 = true := by
  decide +kernel

private theorem chainMini400k9v21_64 : ChainAt 400 449 36 10460 90816 9 9 21 62085 133781 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62085) < 133781)

private theorem chainMini400k9v21_62 : ChainAt 400 449 36 10460 90816 9 9 21 74903 133781 1000000 :=
  ChainAt.cons partMini400k9v21_62 (ChainAt.cons partMini400k9v21_63 (chainMini400k9v21_64))

private theorem chainMini400k9v21_55 : ChainAt 400 449 36 10460 90816 9 9 21 74903 104454 1000000 :=
  ChainAt.split (mid:=133781) (chainMini400k9v21_56) (chainMini400k9v21_62)

private theorem chainMini400k9v21_7 : ChainAt 400 449 36 10460 90816 9 9 21 93543 0 1000000 :=
  ChainAt.split (mid:=104454) (ChainAt.cons partMini400k9v21_8 (ChainAt.cons partMini400k9v21_9 (chainMini400k9v21_10))) (ChainAt.cons partMini400k9v21_51 (ChainAt.cons partMini400k9v21_52 (ChainAt.cons partMini400k9v21_53 (ChainAt.cons partMini400k9v21_54 (chainMini400k9v21_55)))))

theorem coverMini400k9v21 : Covers 400 449 36 10460 90816 9 9 21 :=
  ChainAt.cons partMini400k9v21_0 (ChainAt.cons partMini400k9v21_1 (ChainAt.cons partMini400k9v21_2 (ChainAt.cons partMini400k9v21_3 (ChainAt.cons partMini400k9v21_4 (ChainAt.cons partMini400k9v21_5 (ChainAt.cons partMini400k9v21_6 (chainMini400k9v21_7)))))))


private theorem gainMini400k9v21 : WorstPoint.Gram.checkGain false 9 13850 400 50 = true := by
  decide +kernel

private theorem tollMini400k9v21 : PairRay.CrestPrime.toll 400 449 9 449 ≤ 10460*400 := by
  decide +kernel

theorem rangeMini400k9v21 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 9 ≤ Y.card) (hY : Y.card ≤ 9) (hb : 21 ≤ B.card) (hB : B.card ≤ 36) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=9) (H:=9) (p:=10460) (L:=90816) (m:=36) (v:=21) (P:=13850)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k9v21 (by decide) gainMini400k9v21
    (by decide) (by decide) coverMini400k9v21

end Conjectures.Erdos272.ShortBound.Glen
