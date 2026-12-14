module

public import Conjectures.Erdos272.DescentMissing

/-! The joint pair estimate, including the exterior credits. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

open ShortBound

theorem pair_lt (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hxy : x < y) (hx' : x ∈ board n) (hy' : y ∈ board n)
    (t : ℕ) :
    massSum G t ≤ W.card + total t (n-(y-x).natAbs) (y-x).natAbs := by
  have hi := Descent.private_domain hf hs hx hy
  have he := exterior hf hxy hx' hy' t
  have hm := balance hf hxy t (n-(y-x).natAbs)
  have hw := sum_le_sum (s:=G) (fun S hS => clipped_row (t:=t) hxy hS (hb hS) (hx hS) (hy hS))
  rw [sum_add_distrib,sum_add_distrib] at hw
  unfold massSum
  omega

def fee (n t : ℕ) (x y : ℤ) :=
  total t (n-(y-x).natAbs) (y-x).natAbs

theorem pair (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    massSum G t ≤ W.card + fee n t x y := by
  by_cases hg : G.Nonempty
  · obtain ⟨S,hS⟩ := hg
    have hx' := hb hS (hx hS)
    have hy' := hb hS (hy hS)
    rcases lt_or_gt_of_ne hne with h|h
    · exact pair_lt hf hb hs hx hy h hx' hy' t
    rw [fee,show (y-x).natAbs = (x-y).natAbs by omega]
    exact pair_lt hf hb hs hy hx h hy' hx' t
  simp [massSum,not_nonempty_iff_eq_empty.mp hg]

end PairRay.DescentArm
end
end Conjectures.Erdos272
