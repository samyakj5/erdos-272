module

public import Lean272.GapBlocks
public import Lean272.GapCount
public import Lean272.TotientTail

/-! The denominator lemma of large.tex. Here grids X j counts progressions
of j gaps, and TriplePrice.privateSet X consists of the unordered triples
of X that no arithmetic progression inside X contains. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.Denominator
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids)
open scoped BigOperators Classical
noncomputable section

/-- The interval attains the balanced block count for every positive gap count. -/
theorem board_eq (m j : ℕ) (hj : 0 < j) :
    (grids (board m) j).card = A m j :=
  (GapBlocks.board_count m j hj).trans (GapCount.positive_step_sum m j)

/-- No placement of m distinct integers has more progressions of this length. -/
theorem count_le (X : Block) (j : ℕ) (hj : 0 < j) :
    (grids X j).card ≤ A X.card j :=
  GapBlocks.progression_bound X j hj

/-- All triples on the interval are spanned. -/
theorem interval_total (m : ℕ) :
    (∑ j ∈ Ico 2 m, j.totient * A m j) = m.choose 3 := by
  rw [← TotientTail.board_sum]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Ico.mp hj).1
  rw [board_eq m j (by omega)]

/-- For an arbitrary finite set of integers the deficit is exact. -/
theorem private_eq (X : Block) :
    (privateSet X).card =
      ∑ j ∈ Ico 2 X.card, j.totient * (A X.card j - (grids X j).card) := by
  apply TotientTail.deficit X (A X.card)
  · intro j hj
    have h := (mem_Ico.mp hj).1
    exact board_eq X.card j (by omega)
  · intro j hj
    have h := (mem_Ico.mp hj).1
    exact count_le X j (by omega)

/-- An upper bound on progression length suffices. No witness attaining
the bound is needed. Even for L below two the only possible tail is empty. -/
theorem tail_of_bound (X : Block) (L : ℕ)
    (hL : ∀ Q ⊆ X, AP Q → Q.card ≤ L) :
    (∑ j ∈ Ico L X.card, j.totient * A X.card j) ≤ (privateSet X).card := by
  have hsub : Ico L X.card ⊆ Ico 2 X.card := by
    intro j hj
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
    refine mem_Ico.mpr ⟨?_,hhi⟩
    by_contra! hsmall
    obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq (show j+1 ≤ X.card from hhi)
    have ha : AP Q := small_ap (card_pos.mp (by omega)) (by omega)
    have := hL Q hq ha
    omega
  rw [private_eq]
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro j hj
  have hzero : (grids X j).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro Q hq
    obtain ⟨hqx,hc,ha⟩ := TotientTail.mem_grids.mp hq
    have := hL Q hqx ha
    have := (mem_Ico.mp hj).1
    omega
  rw [hzero, Nat.sub_zero]

/-- Lemma lg:denominator with the original sole hypothesis that P is
a longest arithmetic progression in X. The three conclusions give the
pointwise cap, the exact deficit, and the lower bound from its tail. -/
theorem denominator {X P : Block} (hl : Longest X P) :
    (∀ j : ℕ, 0 < j → (grids X j).card ≤ A X.card j) ∧
    (privateSet X).card =
      (∑ j ∈ Ico 2 X.card, j.totient * (A X.card j - (grids X j).card)) ∧
    (∑ j ∈ Ico P.card X.card, j.totient * A X.card j) ≤ (privateSet X).card :=
  ⟨count_le X, private_eq X, tail_of_bound X P.card (fun _ hq ha => hl.longest hq ha)⟩

end
end Conjectures.Erdos272.Middle.Denominator
