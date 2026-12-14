module

public import LeanNext.HeightBase
public import LeanNext.HeightDual
public import LeanNext.HeightSmallSplit

/-!
paper/tex/pairs.tex, Proposition pairs-pre, second assertion. The
avoidance-height conclusion holds without the numerical range in
the proposition and without a prior bound on the number of pairs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightConclusion
open Finset WorstPoint HeightBase
open scoped Classical

variable {F : Family} {H K B : Block} {n m : ℕ} {c : ℤ}

/-- If there is just one kind of boundary interval, its greatest
length suffices to pay the entire boundary list. -/
theorem one_end (w : High F n m c) (hH : H ∈ avoids F c) (hl : Line H 1) :
    (gaps F c).card + (available F c n).card + (H.card-m+1) ≤ n := by
  by_cases hs : 2 ≤ (available F c n).card
  · exact HeightSingle.single_bound w.good w.inside w.point w.big w.lower w.tall hH hl hs
  have h := w.single hH hl
  have := mem_board.mp w.point
  omega

/-- With both boundary lists and two or more common points, average
the length bound and the common-span bound for the lists. -/
theorem two_ends (w : High F n m c) (hf : (fronts F c).Nonempty)
    (hb : (backs F n c).Nonempty) : False := by
  obtain ⟨H,hH,hl,ha,hfront⟩ := w.front hf
  obtain ⟨K,hK,kl,kb,hback⟩ := w.back hb
  have budget := w.budget
  have hp := mem_board.mp w.point
  by_cases hs : 2 ≤ (available F c n).card
  · have hc := w.common hs hH hl
    have hU := HeightDual.dual w.good w.inside w.point w.big w.lower w.tall
      hH hl ha hK kl kb hs
    have h1 := (w.right hH hl).2.2
    have h2 := (w.right hK kl).2.2
    have h3 := w.lower H hH
    have h4 := w.lower K hK
    have h5 := w.tall
    omega
  have hU := HeightSmallSplit.dual w.good w.inside w.point w.lower w.tall hH hl ha hK kl kb
  omega

theorem no_high (w : High F n m c) : False := by
  have h := w.budget
  by_cases hf : (fronts F c).Nonempty
  · by_cases hb : (backs F n c).Nonempty
    · exact two_ends w hf hb
    rw [not_nonempty_iff_eq_empty.mp hb,card_empty] at h
    obtain ⟨H,hH,hl,_,hcard⟩ := w.front hf
    have := one_end w hH hl
    omega
  rw [not_nonempty_iff_eq_empty.mp hf,card_empty] at h
  by_cases hb : (backs F n c).Nonempty
  · obtain ⟨K,hK,kl,_,hcard⟩ := w.back hb
    have := one_end w hK kl
    omega
  rw [not_nonempty_iff_eq_empty.mp hb,card_empty] at h
  have := w.baseline
  omega

/-- A lower bound of floor(n/2)+2 for all rows avoiding any specified
board point forces the conjectured upper bound. -/
theorem bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m) :
    F.card ≤ szabo n := by
  by_contra! big
  by_cases left : 2*c ≤ (n:ℤ)+1
  · exact no_high (F := F) (n := n) (c := c) (m := m) ⟨hf,hb,hc,left,big,hm,ht⟩
  refine no_high (F := reflect n F) (n := n) (c := mirror n c) (m := m)
    ⟨hf.reverse n,hb.reverse,mirror_board.mpr hc,?_,?_,?_,ht⟩
  · unfold mirror
    omega
  · rwa [reflect_card]
  · intro S hs
    rw [avoids_reverse] at hs
    simpa only [reflected_card] using hm _ (mem_reflect.mp hs)

/-- Every board point has an avoiding row of size at most 1+floor(n/2)
in any counterexample. -/
theorem every_point (hf : Good F) (hb : Inside n F) (big : szabo n < F.card)
    (hc : c ∈ board n) : ∃ S ∈ avoids F c, S.card ≤ 1+n/2 := by
  by_contra! h
  apply big.not_ge
  exact bound hf hb hc (m := 2+n/2) (fun S hs => by have := h S hs; omega) (by omega)

/-- The actual first avoidance minimum in the worst-point reduction. -/
theorem height (w : Witness F n c B) (big : szabo n < F.card) : B.card ≤ 1+n/2 := by
  obtain ⟨S,hs,hsize⟩ := every_point w.good w.inside big w.point
  exact (w.lower S hs).trans hsize

end Conjectures.Erdos272.Middle.HeightConclusion
