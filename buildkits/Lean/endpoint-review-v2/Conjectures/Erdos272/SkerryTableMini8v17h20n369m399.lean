module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 8 and an avoider of size between 17 and 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini8v17h20n369m399_0 : entry 369 399 20 9479 89926 8 8 17 254000 161329 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_1 : entry 369 399 20 9479 89926 8 8 17 161329 102302 1 2 806650 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_2 : entry 369 399 20 9479 89926 8 8 17 102302 67080 1 3 643028 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_3 : entry 369 399 20 9479 89926 8 8 17 67080 47444 1 3 521331 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_4 : entry 369 399 20 9479 89926 8 8 17 47444 35630 1 4 438967 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_5 : entry 369 399 20 9479 89926 8 8 17 35630 26761 2 4 380853 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_6 : entry 369 399 20 9479 89926 8 8 17 26761 14456 2 4 330510 0 1000000 = true := by
  decide +kernel

private theorem partMini8v17h20n369m399_7 : entry 369 399 20 9479 89926 8 8 17 14456 0 2 5 243801 0 1000000 = true := by
  decide +kernel

theorem coverMini8v17h20n369m399 : Covers 369 399 20 9479 89926 8 8 17 :=
  ChainAt.cons partMini8v17h20n369m399_0 (ChainAt.cons partMini8v17h20n369m399_1 (ChainAt.cons partMini8v17h20n369m399_2 (ChainAt.cons partMini8v17h20n369m399_3 (ChainAt.cons partMini8v17h20n369m399_4 (ChainAt.cons partMini8v17h20n369m399_5 (ChainAt.cons partMini8v17h20n369m399_6 (ChainAt.endAt partMini8v17h20n369m399_7)))))))

private theorem gainMini8v17h20n369m399 : WorstPoint.Gram.checkGain false 8 11467 369 31 = true := by
  decide +kernel

private theorem tollMini8v17h20n369m399 : PairRay.CrestPrime.toll 369 399 8 399 ≤ 9479*369 := by
  decide +kernel

theorem rangeMini8v17h20n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 8 ≤ Y.card) (hY : Y.card ≤ 8) (hb : 17 ≤ B.card) (hB : B.card ≤ 20) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=8) (H:=8) (p:=9479) (L:=89926) (m:=20) (v:=17) (P:=11467)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini8v17h20n369m399 (by decide) gainMini8v17h20n369m399
    (by decide) (by decide) coverMini8v17h20n369m399

end Conjectures.Erdos272.ShortBound.Skerry
