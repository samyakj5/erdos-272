module

public import Conjectures.Erdos272.MillDominantNumbers
public import Conjectures.Erdos272.MillDominantWeighted
public import Conjectures.Erdos272.MillDominantRows
public import Conjectures.Erdos272.PairRayIntervals

/-! The large witness argument assuming the regular count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint

variable {n : ℕ} {F : Family} {B : Block} {c : ℤ}

theorem Witness.dominant_given (wit : Witness F n c B) (hn : 1500 ≤ n) (hu : n ≤ 2199)
    (hr : 4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1656*n^2)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n := by
  have hf := wit.good
  have hb := wit.inside
  by_cases hl : 4*B.card < 3*n
  · obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have ht := wit.tiny_large (by omega)
    obtain ⟨hu',hv⟩ := estimates1500 lim hn wit.two
    have hw := ReserveGrid.weighted1500 hf hb wit.point hn hu wit.lower hh
    have ha := Dominant.numeric1500 hn hh hl hr hp hu' hv hw
    unfold szabo base
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint



end
end Conjectures.Erdos272
