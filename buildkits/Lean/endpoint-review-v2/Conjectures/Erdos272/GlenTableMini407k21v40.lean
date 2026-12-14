module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 21 and 44 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k21v40_0 : entry 407 449 44 17681 103070 21 44 40 254000 251935 5 9 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k21v40_2 : entry 407 449 44 17681 103070 21 44 40 251935 228866 5 9 0 0 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_3 : entry 407 449 44 17681 103070 21 44 40 228866 221330 5 9 959299 0 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_4 : entry 407 449 44 17681 103070 21 44 40 221330 215774 5 9 943415 0 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_5 : entry 407 449 44 17681 103070 21 44 40 215774 213638 5 9 931530 0 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_7 : entry 407 449 44 17681 103070 21 44 40 213638 203377 5 47802 926920 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_8 : entry 407 449 44 17681 103070 21 44 40 203377 193640 5 63866 904447 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_9 : entry 407 449 44 17681 103070 21 44 40 193640 185185 5 79300 882591 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_10 : entry 407 449 44 17681 103070 21 44 40 185185 177069 5 92857 863163 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_11 : entry 407 449 44 17681 103070 21 44 40 177069 164964 5 106012 844092 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_12 : entry 407 449 44 17681 103070 21 44 40 164964 152433 5 125899 814816 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_13 : entry 407 449 44 17681 103070 21 44 40 152433 139094 5 146837 783354 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_14 : entry 407 449 44 17681 103070 21 44 40 139094 126405 5 169539 748407 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_15 : entry 407 449 44 17681 103070 21 44 40 126405 114322 5 9 713570 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_16 : entry 407 449 44 17681 103070 21 44 40 114322 89809 5 9 678731 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_17 : entry 407 449 44 17681 103070 21 44 40 89809 58692 5 9 601863 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_18 : entry 407 449 44 17681 103070 21 44 40 58692 19303 5 9 487029 0 250000 = true := by
  decide +kernel

private theorem partMini407k21v40_19 : entry 407 449 44 17681 103070 21 44 40 19303 0 4 9 280371 0 250000 = true := by
  decide +kernel

private theorem chainMini407k21v40_13 : ChainAt 407 449 44 17681 103070 21 44 40 152433 0 250000 :=
  ChainAt.cons partMini407k21v40_13 (ChainAt.cons partMini407k21v40_14 (ChainAt.cons partMini407k21v40_15 (ChainAt.cons partMini407k21v40_16 (ChainAt.cons partMini407k21v40_17 (ChainAt.cons partMini407k21v40_18 (ChainAt.endAt partMini407k21v40_19))))))

private theorem partMini407k21v40_20 : entry 407 449 44 17681 103070 21 44 40 213638 193067 6 9 898296 250000 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_21 : entry 407 449 44 17681 103070 21 44 40 193067 174731 5 9 831092 250000 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_22 : entry 407 449 44 17681 103070 21 44 40 174731 146674 5 9 763797 250000 500000 = true := by
  decide +kernel

private theorem partMini407k21v40_23 : entry 407 449 44 17681 103070 21 44 40 146674 109286 5 9 638759 250000 500000 = true := by
  decide +kernel

private theorem chainMini407k21v40_24 : ChainAt 407 449 44 17681 103070 21 44 40 109286 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 109286) < 250000)

private theorem chainMini407k21v40_6 : ChainAt 407 449 44 17681 103070 21 44 40 213638 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partMini407k21v40_7 (ChainAt.cons partMini407k21v40_8 (ChainAt.cons partMini407k21v40_9 (ChainAt.cons partMini407k21v40_10 (ChainAt.cons partMini407k21v40_11 (ChainAt.cons partMini407k21v40_12 (chainMini407k21v40_13))))))) (ChainAt.cons partMini407k21v40_20 (ChainAt.cons partMini407k21v40_21 (ChainAt.cons partMini407k21v40_22 (ChainAt.cons partMini407k21v40_23 (chainMini407k21v40_24)))))

private theorem partMini407k21v40_25 : entry 407 449 44 17681 103070 21 44 40 251935 212582 5 9 0 500000 1000000 = true := by
  decide +kernel

private theorem partMini407k21v40_26 : entry 407 449 44 17681 103070 21 44 40 212582 164412 6 9 819246 500000 1000000 = true := by
  decide +kernel

private theorem chainMini407k21v40_27 : ChainAt 407 449 44 17681 103070 21 44 40 164412 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 164412) < 500000)

private theorem chainMini407k21v40_1 : ChainAt 407 449 44 17681 103070 21 44 40 251935 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partMini407k21v40_2 (ChainAt.cons partMini407k21v40_3 (ChainAt.cons partMini407k21v40_4 (ChainAt.cons partMini407k21v40_5 (chainMini407k21v40_6))))) (ChainAt.cons partMini407k21v40_25 (ChainAt.cons partMini407k21v40_26 (chainMini407k21v40_27)))

theorem coverMini407k21v40 : Covers 407 449 44 17681 103070 21 44 40 :=
  ChainAt.cons partMini407k21v40_0 (chainMini407k21v40_1)


private theorem gainMini407k21v40 : WorstPoint.Gram.checkGain false 21 35859 407 43 = true := by
  decide +kernel

private theorem tollMini407k21v40 : PairRay.CrestPrime.toll 407 449 21 449 ≤ 17681*407 := by
  decide +kernel

theorem rangeMini407k21v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 21 ≤ Y.card) (hY : Y.card ≤ 44) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=21) (H:=44) (p:=17681) (L:=103070) (m:=44) (v:=40) (P:=35859)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k21v40 (by decide) gainMini407k21v40
    (by decide) (by decide) coverMini407k21v40

end Conjectures.Erdos272.ShortBound.Glen
