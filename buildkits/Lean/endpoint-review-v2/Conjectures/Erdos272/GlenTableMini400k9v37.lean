module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 9 and 9 and an avoider of size at least 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k9v37_0 : entry 400 449 39 10460 90816 9 9 37 254000 142140 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_1 : entry 400 449 39 10460 90816 9 9 37 142140 90786 1 4 756530 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_2 : entry 400 449 39 10460 90816 9 9 37 90786 69889 1 5 605115 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_3 : entry 400 449 39 10460 90816 9 9 37 69889 61099 2 7 531231 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_4 : entry 400 449 39 10460 90816 9 9 37 61099 51361 2 7 496865 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_5 : entry 400 449 39 10460 90816 9 9 37 51361 41304 2 7 455760 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_6 : entry 400 449 39 10460 90816 9 9 37 41304 31351 2 7 408968 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_7 : entry 400 449 39 10460 90816 9 9 37 31351 21721 2 7 356625 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_8 : entry 400 449 39 10460 90816 9 9 37 21721 7032 3 8 297261 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v37_9 : entry 400 449 39 10460 90816 9 9 37 7032 0 3 8 170215 0 1000000 = true := by
  decide +kernel

theorem coverMini400k9v37 : Covers 400 449 39 10460 90816 9 9 37 :=
  ChainAt.cons partMini400k9v37_0 (ChainAt.cons partMini400k9v37_1 (ChainAt.cons partMini400k9v37_2 (ChainAt.cons partMini400k9v37_3 (ChainAt.cons partMini400k9v37_4 (ChainAt.cons partMini400k9v37_5 (ChainAt.cons partMini400k9v37_6 (ChainAt.cons partMini400k9v37_7 (ChainAt.cons partMini400k9v37_8 (ChainAt.endAt partMini400k9v37_9)))))))))


private theorem gainMini400k9v37 : WorstPoint.Gram.checkGain false 9 13850 400 50 = true := by
  decide +kernel

private theorem tollMini400k9v37 : PairRay.CrestPrime.toll 400 449 9 449 ≤ 10460*400 := by
  decide +kernel

theorem rangeMini400k9v37 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 9 ≤ Y.card) (hY : Y.card ≤ 9) (hb : 37 ≤ B.card) (hB : B.card ≤ 39) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=9) (H:=9) (p:=10460) (L:=90816) (m:=39) (v:=37) (P:=13850)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k9v37 (by decide) gainMini400k9v37
    (by decide) (by decide) coverMini400k9v37

end Conjectures.Erdos272.ShortBound.Glen
