module

public import Conjectures.Erdos272.ReduceDominantWeighted
public import Conjectures.Erdos272.ReduceDominantNumbers
public import Conjectures.Erdos272.ReduceDominantRows
public import Conjectures.Erdos272.ReduceRegular
public import Conjectures.Erdos272.PairRayIntervals

/-! The sharp upper bound from a large witness on boards of size at least 2,200. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint

variable {n : ℕ} {F : Family} {B : Block} {c : ℤ}

theorem Witness.dominant (wit : Witness F n c B) (hn : 2200 ≤ n)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n := by
  have hf := wit.good
  have hb := wit.inside
  by_cases hl : 4*B.card < 3*n
  · obtain ⟨a,lim⟩ := wit.data
    have hr := regular2200 hf hb hn
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have ht := wit.tiny_large (by omega)
    obtain ⟨hu,hv⟩ := estimates2200 lim hn wit.two
    have hw := ReserveGrid.weighted2200 hf hb wit.point hn wit.lower hh
    have ha := Dominant.numeric2200 hn hh hl hr hp hu hv hw
    unfold szabo base
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint


end
end Conjectures.Erdos272
