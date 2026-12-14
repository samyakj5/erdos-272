module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 8 and 8 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k8v21_0 : entry 400 449 36 9216 89231 8 8 21 254000 166766 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_1 : entry 400 449 36 9216 89231 8 8 21 166766 117161 1 2 819240 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_2 : entry 400 449 36 9216 89231 8 8 21 117161 93913 1 3 687076 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_3 : entry 400 449 36 9216 89231 8 8 21 93913 81911 1 3 615405 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_4 : entry 400 449 36 9216 89231 8 8 21 81911 77019 1 3 574902 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_5 : entry 400 449 36 9216 89231 8 8 21 77019 74248 1 4 557546 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_7 : entry 400 449 36 9216 89231 8 8 21 74248 67540 1 4 547470 0 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_8 : entry 400 449 36 9216 89231 8 8 21 67540 64986 1 4 522270 0 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_10 : entry 400 449 36 9216 89231 8 8 21 64986 54906 2 4 512348 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_11 : entry 400 449 36 9216 89231 8 8 21 54906 45141 2 4 471141 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_12 : entry 400 449 36 9216 89231 8 8 21 45141 36368 2 5 427429 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_13 : entry 400 449 36 9216 89231 8 8 21 36368 29088 2 5 383908 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_14 : entry 400 449 36 9216 89231 8 8 21 29088 23190 2 5 343605 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_15 : entry 400 449 36 9216 89231 8 8 21 23190 18548 2 5 307066 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_16 : entry 400 449 36 9216 89231 8 8 21 18548 14321 2 5 274883 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_17 : entry 400 449 36 9216 89231 8 8 21 14321 9251 2 5 241841 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_18 : entry 400 449 36 9216 89231 8 8 21 9251 2614 2 6 194865 0 40386 = true := by
  decide +kernel

private theorem partMini400k8v21_19 : entry 400 449 36 9216 89231 8 8 21 2614 0 3 6 104755 0 40386 = true := by
  decide +kernel

private theorem chainMini400k8v21_13 : ChainAt 400 449 36 9216 89231 8 8 21 36368 0 40386 :=
  ChainAt.cons partMini400k8v21_13 (ChainAt.cons partMini400k8v21_14 (ChainAt.cons partMini400k8v21_15 (ChainAt.cons partMini400k8v21_16 (ChainAt.cons partMini400k8v21_17 (ChainAt.cons partMini400k8v21_18 (ChainAt.endAt partMini400k8v21_19))))))

private theorem partMini400k8v21_20 : entry 400 449 36 9216 89231 8 8 21 64986 59157 2 4 468096 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_21 : entry 400 449 36 9216 89231 8 8 21 59157 53701 2 4 439733 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_22 : entry 400 449 36 9216 89231 8 8 21 53701 49112 2 4 411211 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_23 : entry 400 449 36 9216 89231 8 8 21 49112 44852 2 5 385388 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_24 : entry 400 449 36 9216 89231 8 8 21 44852 40983 2 5 359536 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_25 : entry 400 449 36 9216 89231 8 8 21 40983 37534 2 5 334075 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_26 : entry 400 449 36 9216 89231 8 8 21 37534 33823 2 5 309335 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_27 : entry 400 449 36 9216 89231 8 8 21 33823 28468 2 5 279849 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_28 : entry 400 449 36 9216 89231 8 8 21 28468 21049 2 5 229249 40386 80772 = true := by
  decide +kernel

private theorem partMini400k8v21_29 : entry 400 449 36 9216 89231 8 8 21 21049 9568 2 6 113985 40386 80772 = true := by
  decide +kernel

private theorem chainMini400k8v21_30 : ChainAt 400 449 36 9216 89231 8 8 21 9568 40386 80772 :=
  ChainAt.close (by decide +kernel : min 80772 (Maple.exteriorCost 9568) < 40386)

private theorem chainMini400k8v21_23 : ChainAt 400 449 36 9216 89231 8 8 21 49112 40386 80772 :=
  ChainAt.cons partMini400k8v21_23 (ChainAt.cons partMini400k8v21_24 (ChainAt.cons partMini400k8v21_25 (ChainAt.cons partMini400k8v21_26 (ChainAt.cons partMini400k8v21_27 (ChainAt.cons partMini400k8v21_28 (ChainAt.cons partMini400k8v21_29 (chainMini400k8v21_30)))))))

private theorem chainMini400k8v21_9 : ChainAt 400 449 36 9216 89231 8 8 21 64986 0 80772 :=
  ChainAt.split (mid:=40386) (ChainAt.cons partMini400k8v21_10 (ChainAt.cons partMini400k8v21_11 (ChainAt.cons partMini400k8v21_12 (chainMini400k8v21_13)))) (ChainAt.cons partMini400k8v21_20 (ChainAt.cons partMini400k8v21_21 (ChainAt.cons partMini400k8v21_22 (chainMini400k8v21_23))))

private theorem partMini400k8v21_31 : entry 400 449 36 9216 89231 8 8 21 74248 67175 1 4 460064 80772 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_32 : entry 400 449 36 9216 89231 8 8 21 67175 63596 1 4 420437 80772 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_33 : entry 400 449 36 9216 89231 8 8 21 63596 61117 1 4 398493 80772 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_35 : entry 400 449 36 9216 89231 8 8 21 61117 54616 2 4 382351 80772 105780 = true := by
  decide +kernel

private theorem partMini400k8v21_36 : entry 400 449 36 9216 89231 8 8 21 54616 48841 2 4 335154 80772 105780 = true := by
  decide +kernel

private theorem partMini400k8v21_37 : entry 400 449 36 9216 89231 8 8 21 48841 42548 2 5 284131 80772 105780 = true := by
  decide +kernel

private theorem partMini400k8v21_38 : entry 400 449 36 9216 89231 8 8 21 42548 32079 2 5 206448 80772 105780 = true := by
  decide +kernel

private theorem chainMini400k8v21_39 : ChainAt 400 449 36 9216 89231 8 8 21 32079 80772 105780 :=
  ChainAt.close (by decide +kernel : min 105780 (Maple.exteriorCost 32079) < 80772)

private theorem chainMini400k8v21_37 : ChainAt 400 449 36 9216 89231 8 8 21 48841 80772 105780 :=
  ChainAt.cons partMini400k8v21_37 (ChainAt.cons partMini400k8v21_38 (chainMini400k8v21_39))

private theorem partMini400k8v21_40 : entry 400 449 36 9216 89231 8 8 21 61117 55829 2 4 318274 105780 1000000 = true := by
  decide +kernel

private theorem partMini400k8v21_41 : entry 400 449 36 9216 89231 8 8 21 55829 47271 2 5 259758 105780 1000000 = true := by
  decide +kernel

private theorem chainMini400k8v21_42 : ChainAt 400 449 36 9216 89231 8 8 21 47271 105780 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 47271) < 105780)

private theorem chainMini400k8v21_34 : ChainAt 400 449 36 9216 89231 8 8 21 61117 80772 1000000 :=
  ChainAt.split (mid:=105780) (ChainAt.cons partMini400k8v21_35 (ChainAt.cons partMini400k8v21_36 (chainMini400k8v21_37))) (ChainAt.cons partMini400k8v21_40 (ChainAt.cons partMini400k8v21_41 (chainMini400k8v21_42)))

private theorem chainMini400k8v21_6 : ChainAt 400 449 36 9216 89231 8 8 21 74248 0 1000000 :=
  ChainAt.split (mid:=80772) (ChainAt.cons partMini400k8v21_7 (ChainAt.cons partMini400k8v21_8 (chainMini400k8v21_9))) (ChainAt.cons partMini400k8v21_31 (ChainAt.cons partMini400k8v21_32 (ChainAt.cons partMini400k8v21_33 (chainMini400k8v21_34))))

theorem coverMini400k8v21 : Covers 400 449 36 9216 89231 8 8 21 :=
  ChainAt.cons partMini400k8v21_0 (ChainAt.cons partMini400k8v21_1 (ChainAt.cons partMini400k8v21_2 (ChainAt.cons partMini400k8v21_3 (ChainAt.cons partMini400k8v21_4 (ChainAt.cons partMini400k8v21_5 (chainMini400k8v21_6))))))


private theorem gainMini400k8v21 : WorstPoint.Gram.checkGain false 8 11004 400 50 = true := by
  decide +kernel

private theorem tollMini400k8v21 : PairRay.CrestPrime.toll 400 449 8 449 ≤ 9216*400 := by
  decide +kernel

theorem rangeMini400k8v21 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 8 ≤ Y.card) (hY : Y.card ≤ 8) (hb : 21 ≤ B.card) (hB : B.card ≤ 36) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=8) (H:=8) (p:=9216) (L:=89231) (m:=36) (v:=21) (P:=11004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k8v21 (by decide) gainMini400k8v21
    (by decide) (by decide) coverMini400k8v21

end Conjectures.Erdos272.ShortBound.Glen
