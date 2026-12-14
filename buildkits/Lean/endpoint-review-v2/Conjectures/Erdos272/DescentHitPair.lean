module

public import Conjectures.Erdos272.DescentHitSpine

/-! The elevated charge uses the same fee for two fixed points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint DescentArm
variable {n t d e : ℕ} {x y : ℤ} {G : Family} {D P Q S W : Block}

theorem raised_row (hxy : x < y) (hs : S ∈ G) (hb : S ⊆ board n) (hx : x ∈ S) (hy : y ∈ S)
    (hdD : x ∈ D ∨ y ∈ D) :
    raised D t S ≤ (privateSet S x y).card + DescentArm.outerCost G S x y n t +
      (if ∃ r, Hole S x y r then t else 0) := by
  split
  · unfold raised
    split
    · unfold clipped; omega
    · omega
  next hn =>
    obtain ⟨d,hd⟩ := leastJoin.exists_of_mem hx hy
    have hp : ∀ e, joins S x y e → d ∣ e :=
      fun e he => by_contra fun h => hn (hole_exists hxy hd he h)
    have hw := DescentArm.outer_payment (t:=t) hxy hs hb hd.1 hp
    have ht : (S \ reachable S x d).card ≤ (privateSet S x y).card +
        (reach S x y \ reachable S x d).card := by
      apply count_union
      intro z hz
      obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
      by_cases hr : z ∈ reach S x y
      · exact .inr (mem_sdiff.mpr ⟨hr,hu⟩)
      exact .inl (mem_sdiff.mpr ⟨hz,hr⟩)
    have hi := reachable_max (core_longest ⟨_,hx⟩) (join_pos hd.1) hx
    have hc := core_card S
    unfold raised
    split
    case isFalse h =>
      have : t ≤ (S \ reachable S x d).card := by
        by_contra! he
        exact h (.inl (hit_ray (by omega) hd.1 hdD he))
      omega
    rw [card_sdiff_of_subset (show reachable S x d ⊆ S from filter_subset ..)] at ht
    unfold clipped
    omega

theorem pair_lt (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hxy : x < y) (hx' : x ∈ board n) (hy' : y ∈ board n)
    (hdD : x ∈ D ∨ y ∈ D) (t : ℕ) :
    totalHit D G t ≤ W.card + total t (n-(y-x).natAbs) (y-x).natAbs := by
  have hi := Descent.private_domain hf hs hx hy
  have he := exterior hf hxy hx' hy' t
  have hm := balance hf hxy t (n-(y-x).natAbs)
  have hw := sum_le_sum (s:=G) (fun S hS => raised_row (t:=t) hxy hS (hb hS) (hx hS) (hy hS) hdD)
  rw [sum_add_distrib,sum_add_distrib] at hw
  unfold totalHit
  omega

theorem pair (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hne : x ≠ y) (hdD : x ∈ D ∨ y ∈ D) :
    totalHit D G t ≤ W.card + fee n t x y := by
  by_cases hg : G.Nonempty
  · obtain ⟨S,hS⟩ := hg
    have hx' := hb hS (hx hS)
    have hy' := hb hS (hy hS)
    rcases lt_or_gt_of_ne hne with h|h
    · exact pair_lt hf hb hs hx hy h hx' hy' hdD t
    rw [fee,show (y-x).natAbs = (x-y).natAbs by omega]
    exact pair_lt hf hb hs hy hx h hy' hx' hdD.symm t
  simp [totalHit,not_nonempty_iff_eq_empty.mp hg]

end PairRay.Hit

end
end Conjectures.Erdos272
