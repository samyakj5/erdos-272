module

public import Conjectures.Erdos272.DescentNumbers
public import Conjectures.Erdos272.DescentRows
public import Conjectures.Erdos272.DescentIntervals

/-! The high-witness argument assuming the regular count on boards of 1,000 through 1,499 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint

variable {n : ℕ} {F : Family} {B : Block} {c : ℤ}

/-- The high-witness branch depends only on the stated weighted regular count. -/
theorem Witness.dominant1000 (wit : Witness F n c B) (hn : 1000 ≤ n) (hu : n ≤ 1499)
    (hr : 4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1664*n^2)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n := by
  have hf := wit.good
  have hb := wit.inside
  by_cases hl : 4*B.card < 3*n
  · by_contra! hbad
    obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have ht := wit.tiny_large (by omega)
    obtain ⟨hu',hv⟩ := estimates1000 lim hn wit.two
    have hh' : 0 < B.card-1 := by omega
    have hk : (n-1)/(B.card-1) ≤ 12 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
    have hw := ReserveGrid.weighted1000 hf hb wit.point hn hu hk
      (Dominant.limited hb wit.lower hh')
    have h0 (hs : 2*n ≤ 3*B.card) : ReserveGrid.Limited F c 0 := by
      intro I hi
      exact (hbad.not_ge (PairRay.large_interval hf hb wit.point (fun S hS => by
        have := wit.lower S hS
        omega) hi)).elim
    have ha := Dominant.numeric1000 hn hh hl hr hp hu' hv hw (fun hs =>
      ReserveGrid.weighted1000 hf hb wit.point hn hu (by decide) (h0 hs))
    unfold szabo base at hbad
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint
end
end Conjectures.Erdos272
