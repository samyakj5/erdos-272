module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 7 and 7 and an avoider of size at least 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k7v37_0 : entry 400 449 39 8332 87561 7 7 37 254000 110224 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v37_1 : entry 400 449 39 8332 87561 7 7 37 110224 61900 1 4 666501 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v37_2 : entry 400 449 39 8332 87561 7 7 37 61900 47860 1 5 500095 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v37_3 : entry 400 449 39 8332 87561 7 7 37 47860 44149 1 5 440039 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v37_5 : entry 400 449 39 8332 87561 7 7 37 44149 32473 2 6 422734 0 46292 = true := by
  decide +kernel

private theorem partMini400k7v37_6 : entry 400 449 39 8332 87561 7 7 37 32473 20560 2 7 362906 0 46292 = true := by
  decide +kernel

private theorem partMini400k7v37_7 : entry 400 449 39 8332 87561 7 7 37 20560 9314 2 7 289276 0 46292 = true := by
  decide +kernel

private theorem partMini400k7v37_8 : entry 400 449 39 8332 87561 7 7 37 9314 0 2 7 195519 0 46292 = true := by
  decide +kernel

private theorem partMini400k7v37_9 : entry 400 449 39 8332 87561 7 7 37 44149 37608 2 6 342314 46292 1000000 = true := by
  decide +kernel

private theorem partMini400k7v37_10 : entry 400 449 39 8332 87561 7 7 37 37608 27683 2 6 293723 46292 1000000 = true := by
  decide +kernel

private theorem partMini400k7v37_11 : entry 400 449 39 8332 87561 7 7 37 27683 13118 2 7 191239 46292 1000000 = true := by
  decide +kernel

private theorem chainMini400k7v37_12 : ChainAt 400 449 39 8332 87561 7 7 37 13118 46292 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 13118) < 46292)

private theorem chainMini400k7v37_4 : ChainAt 400 449 39 8332 87561 7 7 37 44149 0 1000000 :=
  ChainAt.split (mid:=46292) (ChainAt.cons partMini400k7v37_5 (ChainAt.cons partMini400k7v37_6 (ChainAt.cons partMini400k7v37_7 (ChainAt.endAt partMini400k7v37_8)))) (ChainAt.cons partMini400k7v37_9 (ChainAt.cons partMini400k7v37_10 (ChainAt.cons partMini400k7v37_11 (chainMini400k7v37_12))))

theorem coverMini400k7v37 : Covers 400 449 39 8332 87561 7 7 37 :=
  ChainAt.cons partMini400k7v37_0 (ChainAt.cons partMini400k7v37_1 (ChainAt.cons partMini400k7v37_2 (ChainAt.cons partMini400k7v37_3 (chainMini400k7v37_4))))


private theorem gainMini400k7v37 : WorstPoint.Gram.checkGain false 7 8004 400 50 = true := by
  decide +kernel

private theorem tollMini400k7v37 : PairRay.CrestPrime.toll 400 449 7 449 ≤ 8332*400 := by
  decide +kernel

theorem rangeMini400k7v37 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 7 ≤ Y.card) (hY : Y.card ≤ 7) (hb : 37 ≤ B.card) (hB : B.card ≤ 39) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=7) (H:=7) (p:=8332) (L:=87561) (m:=39) (v:=37) (P:=8004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k7v37 (by decide) gainMini400k7v37
    (by decide) (by decide) coverMini400k7v37

end Conjectures.Erdos272.ShortBound.Glen
