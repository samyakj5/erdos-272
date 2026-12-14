module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 14 and 14 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k14v40_0 : entry 407 449 44 13603 97553 14 14 40 254000 196914 1 7 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_1 : entry 407 449 44 13603 97553 14 14 40 196914 165064 1 7 890000 0 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_2 : entry 407 449 44 13603 97553 14 14 40 165064 148606 1 7 815062 0 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_3 : entry 407 449 44 13603 97553 14 14 40 148606 142446 1 7 773489 0 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_4 : entry 407 449 44 13603 97553 14 14 40 142446 139878 1 7 757341 0 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_6 : entry 407 449 44 13603 97553 14 14 40 139878 123673 2 7 750506 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_7 : entry 407 449 44 13603 97553 14 14 40 123673 108071 2 7 705844 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_8 : entry 407 449 44 13603 97553 14 14 40 108071 94907 2 8 659984 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_9 : entry 407 449 44 13603 97553 14 14 40 94907 85879 3 8 618640 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_10 : entry 407 449 44 13603 97553 14 14 40 85879 80360 3 8 588603 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_11 : entry 407 449 44 13603 97553 14 14 40 80360 76998 3 8 569457 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_12 : entry 407 449 44 13603 97553 14 14 40 76998 75133 3 8 557471 0 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_14 : entry 407 449 44 13603 97553 14 14 40 75133 60992 3 8 550708 0 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_15 : entry 407 449 44 13603 97553 14 14 40 60992 53608 4 8 496432 0 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_16 : entry 407 449 44 13603 97553 14 14 40 53608 48690 4 8 465569 0 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_17 : entry 407 449 44 13603 97553 14 14 40 48690 45623 4 8 443817 0 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_18 : entry 407 449 44 13603 97553 14 14 40 45623 43672 4 8 429691 0 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_20 : entry 407 449 44 13603 97553 14 14 40 43672 33252 4 8 420457 0 40914 = true := by
  decide +kernel

private theorem partMini407k14v40_21 : entry 407 449 44 13603 97553 14 14 40 33252 27991 4 8 367203 0 40914 = true := by
  decide +kernel

private theorem partMini407k14v40_22 : entry 407 449 44 13603 97553 14 14 40 27991 25513 4 8 337111 0 40914 = true := by
  decide +kernel

private theorem partMini407k14v40_24 : entry 407 449 44 13603 97553 14 14 40 25513 19875 4 8 321956 0 20457 = true := by
  decide +kernel

private theorem partMini407k14v40_25 : entry 407 449 44 13603 97553 14 14 40 19875 8996 4 9 284458 0 20457 = true := by
  decide +kernel

private theorem partMini407k14v40_26 : entry 407 449 44 13603 97553 14 14 40 8996 0 3 9 192195 0 20457 = true := by
  decide +kernel

private theorem partMini407k14v40_27 : entry 407 449 44 13603 97553 14 14 40 25513 22564 4 9 271063 20457 40914 = true := by
  decide +kernel

private theorem partMini407k14v40_28 : entry 407 449 44 13603 97553 14 14 40 22564 15794 4 9 246028 20457 40914 = true := by
  decide +kernel

private theorem partMini407k14v40_29 : entry 407 449 44 13603 97553 14 14 40 15794 0 4 9 173558 20457 40914 = true := by
  decide +kernel

private theorem chainMini407k14v40_23 : ChainAt 407 449 44 13603 97553 14 14 40 25513 0 40914 :=
  ChainAt.split (mid:=20457) (ChainAt.cons partMini407k14v40_24 (ChainAt.cons partMini407k14v40_25 (ChainAt.endAt partMini407k14v40_26))) (ChainAt.cons partMini407k14v40_27 (ChainAt.cons partMini407k14v40_28 (ChainAt.endAt partMini407k14v40_29)))

private theorem partMini407k14v40_30 : entry 407 449 44 13603 97553 14 14 40 43672 39290 4 8 350878 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_31 : entry 407 449 44 13603 97553 14 14 40 39290 36636 4 8 320914 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_32 : entry 407 449 44 13603 97553 14 14 40 36636 34252 4 8 301077 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_33 : entry 407 449 44 13603 97553 14 14 40 34252 31842 4 8 281855 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_34 : entry 407 449 44 13603 97553 14 14 40 31842 29534 4 8 260702 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_35 : entry 407 449 44 13603 97553 14 14 40 29534 27320 4 8 238304 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_36 : entry 407 449 44 13603 97553 14 14 40 27320 24567 4 9 214078 40914 81829 = true := by
  decide +kernel

private theorem partMini407k14v40_37 : entry 407 449 44 13603 97553 14 14 40 24567 16518 4 9 178003 40914 81829 = true := by
  decide +kernel

private theorem chainMini407k14v40_38 : ChainAt 407 449 44 13603 97553 14 14 40 16518 40914 81829 :=
  ChainAt.close (by decide +kernel : min 81829 (Maple.exteriorCost 16518) < 40914)

private theorem chainMini407k14v40_37 : ChainAt 407 449 44 13603 97553 14 14 40 24567 40914 81829 :=
  ChainAt.cons partMini407k14v40_37 (chainMini407k14v40_38)

private theorem chainMini407k14v40_19 : ChainAt 407 449 44 13603 97553 14 14 40 43672 0 81829 :=
  ChainAt.split (mid:=40914) (ChainAt.cons partMini407k14v40_20 (ChainAt.cons partMini407k14v40_21 (ChainAt.cons partMini407k14v40_22 (chainMini407k14v40_23)))) (ChainAt.cons partMini407k14v40_30 (ChainAt.cons partMini407k14v40_31 (ChainAt.cons partMini407k14v40_32 (ChainAt.cons partMini407k14v40_33 (ChainAt.cons partMini407k14v40_34 (ChainAt.cons partMini407k14v40_35 (ChainAt.cons partMini407k14v40_36 (chainMini407k14v40_37))))))))

private theorem partMini407k14v40_39 : entry 407 449 44 13603 97553 14 14 40 75133 67401 3 8 463236 81829 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_40 : entry 407 449 44 13603 97553 14 14 40 67401 59708 3 8 419951 81829 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_41 : entry 407 449 44 13603 97553 14 14 40 59708 51711 4 8 370459 81829 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_42 : entry 407 449 44 13603 97553 14 14 40 51711 43379 4 8 307672 81829 168154 = true := by
  decide +kernel

private theorem partMini407k14v40_43 : entry 407 449 44 13603 97553 14 14 40 43379 34363 4 8 212992 81829 168154 = true := by
  decide +kernel

private theorem chainMini407k14v40_44 : ChainAt 407 449 44 13603 97553 14 14 40 34363 81829 168154 :=
  ChainAt.close (by decide +kernel : min 168154 (Maple.exteriorCost 34363) < 81829)

private theorem chainMini407k14v40_13 : ChainAt 407 449 44 13603 97553 14 14 40 75133 0 168154 :=
  ChainAt.split (mid:=81829) (ChainAt.cons partMini407k14v40_14 (ChainAt.cons partMini407k14v40_15 (ChainAt.cons partMini407k14v40_16 (ChainAt.cons partMini407k14v40_17 (ChainAt.cons partMini407k14v40_18 (chainMini407k14v40_19)))))) (ChainAt.cons partMini407k14v40_39 (ChainAt.cons partMini407k14v40_40 (ChainAt.cons partMini407k14v40_41 (ChainAt.cons partMini407k14v40_42 (ChainAt.cons partMini407k14v40_43 (chainMini407k14v40_44))))))

private theorem partMini407k14v40_45 : entry 407 449 44 13603 97553 14 14 40 139878 120560 2 7 672132 168154 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_46 : entry 407 449 44 13603 97553 14 14 40 120560 103679 2 8 588037 168154 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_47 : entry 407 449 44 13603 97553 14 14 40 103679 87218 3 8 497279 168154 1000000 = true := by
  decide +kernel

private theorem partMini407k14v40_48 : entry 407 449 44 13603 97553 14 14 40 87218 68678 3 8 372743 168154 1000000 = true := by
  decide +kernel

private theorem chainMini407k14v40_49 : ChainAt 407 449 44 13603 97553 14 14 40 68678 168154 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 68678) < 168154)

private theorem chainMini407k14v40_5 : ChainAt 407 449 44 13603 97553 14 14 40 139878 0 1000000 :=
  ChainAt.split (mid:=168154) (ChainAt.cons partMini407k14v40_6 (ChainAt.cons partMini407k14v40_7 (ChainAt.cons partMini407k14v40_8 (ChainAt.cons partMini407k14v40_9 (ChainAt.cons partMini407k14v40_10 (ChainAt.cons partMini407k14v40_11 (ChainAt.cons partMini407k14v40_12 (chainMini407k14v40_13)))))))) (ChainAt.cons partMini407k14v40_45 (ChainAt.cons partMini407k14v40_46 (ChainAt.cons partMini407k14v40_47 (ChainAt.cons partMini407k14v40_48 (chainMini407k14v40_49)))))

theorem coverMini407k14v40 : Covers 407 449 44 13603 97553 14 14 40 :=
  ChainAt.cons partMini407k14v40_0 (ChainAt.cons partMini407k14v40_1 (ChainAt.cons partMini407k14v40_2 (ChainAt.cons partMini407k14v40_3 (ChainAt.cons partMini407k14v40_4 (chainMini407k14v40_5)))))


private theorem gainMini407k14v40 : WorstPoint.Gram.checkGain false 14 25950 407 43 = true := by
  decide +kernel

private theorem tollMini407k14v40 : PairRay.CrestPrime.toll 407 449 14 449 ≤ 13603*407 := by
  decide +kernel

theorem rangeMini407k14v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 14 ≤ Y.card) (hY : Y.card ≤ 14) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=14) (H:=14) (p:=13603) (L:=97553) (m:=44) (v:=40) (P:=25950)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k14v40 (by decide) gainMini407k14v40
    (by decide) (by decide) coverMini407k14v40

end Conjectures.Erdos272.ShortBound.Glen
