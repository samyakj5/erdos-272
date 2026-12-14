module

public import Conjectures.Erdos272.CragRates
public import Conjectures.Erdos272.BirchFew
public import Conjectures.Erdos272.BirchHeight
public import Conjectures.Erdos272.CragBatch10
public import Conjectures.Erdos272.CragBatch11
public import Conjectures.Erdos272.CragBatch12
public import Conjectures.Erdos272.CragBatch13
public import Conjectures.Erdos272.CragBatch14
public import Conjectures.Erdos272.CragBatch15
public import Conjectures.Erdos272.CragBatch16
public import Conjectures.Erdos272.CragBatch17
public import Conjectures.Erdos272.CragBatch18
public import Conjectures.Erdos272.CragBatch19
public import Conjectures.Erdos272.CragBatch20

/-! Height at least nine and second height equal to eight. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset ShortBound WorstPoint
noncomputable section

namespace Crag
variable {n : ℕ} {F : Family} {B Y : Block} {c x : ℤ}
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

theorem eight (w : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hm : n ≤ 368) (hk : Y.card = 8)
    (hb : 9 ≤ B.card) : F.card ≤ szabo n := by
  have h' : Y.card ≤ B.card := by omega
  by_contra! hbad
  obtain ⟨_,_,_,_,h4,h5,h6⟩ := Birch.height w r (by omega) h' hn hm hbad
  apply hbad.not_ge
  by_cases hu : n ≤ 319
  · by_cases hh : B.card = 9
    · by_cases ha : n ≤ 307
      · exact batch19 rates w r hn ha hk.ge hk.le hb hh.le
      exact batch20 rates w r (by omega) hu hk.ge hk.le hb hh.le
    by_cases hx : B.card ≤ 29
    · exact batch10 rates w r hn hu hk.ge hk.le (by omega) hx
    by_cases hy : B.card ≤ 40
    · exact batch11 rates w r hn hu hk.ge hk.le (by omega) hy
    by_cases h : n ≤ 303
    · exact batch12 rates w r hn h hk.ge hk.le (by omega) (h4 (by omega) h)
    by_cases he : n ≤ 309
    · exact batch13 rates w r (by omega) he hk.ge hk.le (by omega) (h5 (by omega) hu)
    exact batch14 rates w r (by omega) hu hk.ge hk.le (by omega) (h5 (by omega) hu)
  have b := h6 (by omega) (by omega)
  by_cases he : n ≤ 339
  · by_cases hj : B.card ≤ 35
    · exact batch15 rates w r (by omega) he hk.ge hk.le hb hj
    exact batch16 rates w r (by omega) he hk.ge hk.le (by omega) b
  by_cases hj : B.card ≤ 35
  · exact batch17 rates w r (by omega) hm hk.ge hk.le hb hj
  exact batch18 rates w r (by omega) hm hk.ge hk.le (by omega) b

end Crag
end
end Conjectures.Erdos272

