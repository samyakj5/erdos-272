module

public import Conjectures.Erdos272.CragRates
public import Conjectures.Erdos272.BirchFew
public import Conjectures.Erdos272.BirchHeight
public import Conjectures.Erdos272.CragBatch0
public import Conjectures.Erdos272.CragBatch1
public import Conjectures.Erdos272.CragBatch2
public import Conjectures.Erdos272.CragBatch3
public import Conjectures.Erdos272.CragBatch4
public import Conjectures.Erdos272.CragBatch5
public import Conjectures.Erdos272.CragBatch6
public import Conjectures.Erdos272.CragBatch7
public import Conjectures.Erdos272.CragBatch8
public import Conjectures.Erdos272.CragBatch9

/-! All remaining small second-avoider cases with height more than twice its size. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset ShortBound WorstPoint
noncomputable section

namespace Crag
variable {n : ℕ} {F : Family} {B Y : Block} {c x : ℤ}
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

theorem lowSeven (w : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card) (hy : Y.card ≤ 7)
    (hb : 2*Y.card < B.card) : F.card ≤ szabo n := by
  have h' : Y.card ≤ B.card := by omega
  by_cases hz : B.card ≤ 8
  · apply Birch.little w r hn hm (by omega) hk hz _ (Birch.few_sound Birch.few8 hn (by omega))
    exact (Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2).trans (by decide)
  by_contra! hbad
  obtain ⟨h0,h1,_,_,h4,h5,h6⟩ := Birch.height w r hk h' hn hm hbad
  apply hbad.not_ge
  by_cases ha : Y.card ≤ 4
  · exact batch0 rates w r hn hm hk ha (by omega) h0
  by_cases ha' : Y.card = 5
  · exact batch1 rates w r hn hm (by omega) (by omega) (by omega) h0
  have hl : 6 ≤ Y.card := by omega
  by_cases hk6 : Y.card = 6
  · by_cases hu : n ≤ 319
    · exact batch2 rates w r hn hu hl (by omega) (by omega) (h1 hl)
    exact batch3 rates w r (by omega) hm hl (by omega) (by omega) (h6 hl (by omega))
  have hk7 : 7 ≤ Y.card := by omega
  by_cases hu : n ≤ 319
  · by_cases hh : B.card ≤ 35
    · exact batch4 rates w r hn hu hk7 hy (by omega) hh
    by_cases h : n ≤ 303
    · exact batch5 rates w r hn h hk7 hy (by omega) (h4 hk7 h)
    by_cases he : n ≤ 309
    · exact batch6 rates w r (by omega) he hk7 hy (by omega) (h5 hk7 hu)
    exact batch7 rates w r (by omega) hu hk7 hy (by omega) (h5 hk7 hu)
  by_cases he : n ≤ 339
  · exact batch8 rates w r (by omega) he hk7 hy (by omega) (h6 hl (by omega))
  exact batch9 rates w r (by omega) hm hk7 hy (by omega) (h6 hl (by omega))

end Crag
end
end Conjectures.Erdos272

