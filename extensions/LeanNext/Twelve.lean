module

public import Lean272.Denominator

/-!
The twelve-term estimate in paper/guide/tex/charges.tex, Lemma charges:twelve.
This is the (m,L) = (12,8) refinement in paper/tex/large.tex,
Proposition lg:castle, paragraph “Members of size at least twelve”.

The counts and the private triples are the ones in the supplement's
denominator identity. The new packing bound applies whenever a maximal
progression would have at least two thirds of the available positions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.Twelve

open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical

variable {X P Q : Block} {j d e : ℕ}

/-- A subprogression occupying more than half the gaps in cardinality
has the same step. Any proper multiple would require too much width. -/
theorem step_of_dense (hp : Line P d) (hq : Line Q e) (hs : Q ⊆ P)
    (hdense : P.card + 1 < 2 * Q.card) : e = d := by
  have hd := hp.pos
  have he := hq.pos
  have hpos := card_pos.mpr hp.ne
  have hw := hp.width_ge (hs (lo_mem hq.ne)) (hs (hi_mem hq.ne))
  rw [hq.width] at hw
  have hlt : e < 2 * d := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_left
      (show (2 : ℤ) * d ≤ e by omega) (show 0 ≤ (Q.card : ℤ) - 1 by omega)
    have h₂ := mul_lt_mul_of_pos_right
      (show (P.card : ℤ) - 1 < 2 * ((Q.card : ℤ) - 1) by omega)
      (show (0 : ℤ) < d by omega)
    apply (not_lt_of_ge hw)
    calc
      _ < 2 * ((Q.card : ℤ) - 1) * d := h₂
      _ = ((Q.card : ℤ) - 1) * (2 * d) := by ring
      _ ≤ _ := h₁
  obtain ⟨k, hk⟩ := hp.dvd_of_subset hq hs (by omega)
  have hk₀ : k ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hk
    omega
  have hk₁ : k = 1 := by
    by_contra hn
    have := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
    omega
  rw [hk, hk₁, Nat.mul_one]

/-- Two different longest progressions cannot share strictly more than
half their gaps in cardinality. -/
theorem overlap (hP : Longest X P) (hQ : Longest X Q) (hne : P ≠ Q) :
    2 * (P ∩ Q).card ≤ P.card + 1 := by
  have heq : P.card = Q.card :=
    le_antisymm (hQ.longest hP.sub hP.ap) (hP.longest hQ.sub hQ.ap)
  by_contra! hdense
  have hne' : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have hi := (hP.ap.inter hQ.ap hne').line
  have hp := step_of_dense hP.ap.line hi inter_subset_left hdense
  have hq := step_of_dense hQ.ap.line hi inter_subset_right (by omega)
  have hstep : step Q = step P := hq.symm.trans hp
  have hline := hQ.ap.line
  rw [hstep] at hline
  obtain ⟨x, hx⟩ := hne'
  obtain ⟨hxp, hxq⟩ := mem_inter.mp hx
  have hsub := hP.no_extend hP.ap.line hline hQ.sub hxp hxq
  exact hne (eq_of_subset_of_card_le hsub heq.le).symm

/-- If two candidate complements shared a point, even the union of
the two progressions would miss it, forcing excessive overlap. -/
theorem disjoint_complements (hdense : 2 * X.card ≤ 3 * (j + 1))
    (hmax : ∀ R ⊆ X, AP R → R.card ≤ j + 1) :
    Set.PairwiseDisjoint (grids X j : Set Block) (fun P => X \ P) := by
  intro P hp Q hq hne
  obtain ⟨hpX, hpC, hpA⟩ := mem_grids.mp hp
  obtain ⟨hqX, hqC, hqA⟩ := mem_grids.mp hq
  have hP : Longest X P :=
    ⟨hpX, hpA, fun R hr ha => (hmax R hr ha).trans hpC.ge⟩
  have hQ : Longest X Q :=
    ⟨hqX, hqA, fun R hr ha => (hmax R hr ha).trans hqC.ge⟩
  have hslot := overlap hP hQ hne
  apply disjoint_left.mpr
  intro x hxp hxq
  have hs : P \ Q ⊆ (X \ Q).erase x := by
    intro y hy
    obtain ⟨hyp, hyq⟩ := mem_sdiff.mp hy
    have hne' : y ≠ x := fun h => (mem_sdiff.mp hxp).2 (h ▸ hyp)
    exact mem_erase.mpr ⟨hne', mem_sdiff.mpr ⟨hpX hyp, hyq⟩⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem hxq, card_sdiff_of_subset hqX] at hc
  have hpos := card_pos.mpr (show (X \ Q).Nonempty from ⟨x, hxq⟩)
  rw [card_sdiff_of_subset hqX] at hpos
  have hsum := card_sdiff_add_card_inter P Q
  omega

/-- The actual count of maximal grids times the number of omitted points
per grid is at most the number of points in the ambient block. -/
theorem grid_packing (hdense : 2 * X.card ≤ 3 * (j + 1))
    (hmax : ∀ R ⊆ X, AP R → R.card ≤ j + 1) :
    (grids X j).card * (X.card - (j + 1)) ≤ X.card := by
  have hd := disjoint_complements hdense hmax
  calc
    _ = ∑ _P ∈ grids X j, (X.card - (j + 1)) := by rw [sum_const, smul_eq_mul]
    _ = ∑ P ∈ grids X j, (X \ P).card := by
      apply sum_congr rfl
      intro P hp
      obtain ⟨hs, hc, _⟩ := mem_grids.mp hp
      rw [card_sdiff_of_subset hs, hc]
    _ = ((grids X j).biUnion (fun P => X \ P)).card := (card_biUnion hd).symm
    _ ≤ X.card := by
      apply card_le_card
      intro x hx
      obtain ⟨P, _, hxP⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp hxP).1

/-- No grid of eight gaps means every progression has at most eight
points. A longer one would supply a nine-point initial segment. -/
theorem length_bound (hfree : grids X 8 = ∅) (P : Block) (hs : P ⊆ X)
    (hp : AP P) : P.card ≤ 8 := by
  obtain ⟨a, d, k, hd, _, rfl⟩ := (ap_iff P).mp hp
  rw [seqAP_card _ hd]
  by_contra! h
  have hsub : seqAP a d 9 ⊆ X := by
    intro y hy
    obtain ⟨i, hi, he⟩ := mem_seqAP.mp hy
    exact hs (mem_seqAP.mpr ⟨i, by omega, he⟩)
  have hm : seqAP a d 9 ∈ grids X 8 :=
    mem_grids.mpr ⟨hsub, seqAP_card _ hd, (seqAP_line a hd (by decide)).ap⟩
  rw [hfree] at hm
  exact notMem_empty _ hm

theorem at_most_three (hc : X.card = 12) (hfree : grids X 8 = ∅) :
    (grids X 7).card ≤ 3 := by
  have h := grid_packing (X := X) (j := 7) (by omega) (length_bound hfree)
  rw [hc] at h
  change (grids X 7).card * 4 ≤ 12 at h
  omega

/-- The five retained layers have contributions 12, 16, 18, 8 and 10.
Only a fixed sum of five small natural numbers is evaluated here. -/
private theorem five_layers :
    64 = ∑ i ∈ Ico (7 : ℕ) 12, i.totient * (A 12 i - (if i = 7 then 3 else 0)) := by
  decide

/-- Lemma charges:twelve. The hypothesis excludes actual nine-term
progressions. No board-size bound or assumption on a surrounding family
is necessary. -/
theorem twelve (hc : X.card = 12) (hfree : grids X 8 = ∅) :
    64 ≤ (privateSet X).card := by
  rw [Denominator.private_eq, hc, five_layers]
  have hs : Ico (7 : ℕ) 12 ⊆ Ico 2 12 := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨by omega, hu⟩
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  apply sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  have bound : (grids X i).card ≤ if i = 7 then 3 else 0 := by
    split
    · subst i
      exact at_most_three hc hfree
    have hempty : grids X i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hp
      obtain ⟨hpX, hpC, hpA⟩ := mem_grids.mp hp
      have hlen := length_bound hfree P hpX hpA
      have hlo := (mem_Ico.mp hi).1
      omega
    rw [hempty, card_empty]
  exact Nat.sub_le_sub_left bound _

end Conjectures.Erdos272.Middle.Twelve
