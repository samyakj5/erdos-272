module

public import Conjectures.Erdos272.BirchK3N300B1849
public import Conjectures.Erdos272.BirchK3N320B1740
public import Conjectures.Erdos272.BirchK3N340B1603
public import Conjectures.Erdos272.BirchK6N300B1661
public import Conjectures.Erdos272.BirchK6N320B1504
public import Conjectures.Erdos272.BirchK6N340B1385
public import Conjectures.Erdos272.BirchK7N300B1551
public import Conjectures.Erdos272.BirchK7N300B1900
public import Conjectures.Erdos272.BirchK7N304B1553
public import Conjectures.Erdos272.BirchK7N310B1504
public import Conjectures.Erdos272.BirchK10N300B1442
public import Conjectures.Erdos272.BirchK10N320B1356
public import Conjectures.Erdos272.BirchK10N340B1249
public import Conjectures.Erdos272.BirchK14N300B1379
public import Conjectures.Erdos272.BirchK14N320B1297
public import Conjectures.Erdos272.BirchK14N340B1195
public import Conjectures.Erdos272.BirchK3N300B2100

/-! Complement of the remaining boxes of small avoiders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical

namespace Birch
open WorstPoint Dominant ReserveGrid
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 100000
set_option maxHeartbeats 140000000

theorem height (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card) (hn : 300 ≤ n) (hm : n ≤ 368) (hbad : szabo n < F.card) :
    B.card ≤ 58 ∧ (6 ≤ Y.card → B.card ≤ 52) ∧ (10 ≤ Y.card → B.card ≤ 45) ∧
    (14 ≤ Y.card → B.card ≤ 43) ∧ (7 ≤ Y.card → n ≤ 303 → B.card ≤ 46) ∧
    (7 ≤ Y.card → n ≤ 319 → B.card ≤ 47) ∧ (6 ≤ Y.card → 320 ≤ n → B.card ≤ 50) := by
  by_cases hl : 44 ≤ B.card
  case neg => omega
  have h1 : 10000*B.card ≤ 7100*n := by
    by_contra! h
    exact hbad.not_ge (PairRay.seventy w.good w.inside w.point (by omega) (fun S hs => by
      have := w.lower S hs; omega))
  have h2 : 10000*B.card ≤ 2100*n := by
    by_contra! h
    exact hbad.not_ge (winBirchK3N300B2100 w r hy hb hn hm hl h h1)
  have sub1 : 300 ≤ n → n ≤ 319 → 2 ≤ Y.card → B.card ≤ 58 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK3N300B1849 w r hy hb hn0 hm0 hl (by omega) (by omega))
  have sub2 : 320 ≤ n → n ≤ 339 → 2 ≤ Y.card → B.card ≤ 58 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK3N320B1740 w r hy hb hn0 hm0 hl (by omega) (by omega))
  have sub3 : 340 ≤ n → n ≤ 368 → 2 ≤ Y.card → B.card ≤ 58 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK3N340B1603 w r hy hb hn0 hm0 hl (by omega) (by omega))
  have sub4 : 300 ≤ n → n ≤ 319 → 6 ≤ Y.card → B.card ≤ 52 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK6N300B1661 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub5 : 320 ≤ n → n ≤ 339 → 6 ≤ Y.card → B.card ≤ 50 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK6N320B1504 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub6 : 340 ≤ n → n ≤ 368 → 6 ≤ Y.card → B.card ≤ 50 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK6N340B1385 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub7 : 300 ≤ n → n ≤ 303 → 7 ≤ Y.card → B.card ≤ 46 := by
    intro hn0 hm0 hk
    by_contra! h
    by_cases step0 : 10000*B.card ≤ 1900*n
    · exact hbad.not_ge (winBirchK7N300B1551 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
    exact hbad.not_ge (winBirchK7N300B1900 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub8 : 304 ≤ n → n ≤ 309 → 7 ≤ Y.card → B.card ≤ 47 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK7N304B1553 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub9 : 310 ≤ n → n ≤ 319 → 7 ≤ Y.card → B.card ≤ 47 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK7N310B1504 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub10 : 300 ≤ n → n ≤ 319 → 10 ≤ Y.card → B.card ≤ 45 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK10N300B1442 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub11 : 320 ≤ n → n ≤ 339 → 10 ≤ Y.card → B.card ≤ 45 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK10N320B1356 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub12 : 340 ≤ n → n ≤ 368 → 10 ≤ Y.card → B.card ≤ 45 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK10N340B1249 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub13 : 300 ≤ n → n ≤ 319 → 14 ≤ Y.card → B.card ≤ 43 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK14N300B1379 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub14 : 320 ≤ n → n ≤ 339 → 14 ≤ Y.card → B.card ≤ 43 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK14N320B1297 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  have sub15 : 340 ≤ n → n ≤ 368 → 14 ≤ Y.card → B.card ≤ 43 := by
    intro hn0 hm0 hk
    by_contra! h
    exact hbad.not_ge (winBirchK14N340B1195 w r hy hb hk hn0 hm0 hl (by omega) (by omega))
  omega

end Birch
end
end Conjectures.Erdos272
