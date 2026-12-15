module

public import LeanNext.LargeHeightLattice
public import LeanNext.HeightOnGrid
public import LeanNext.HeightOffGrid

/-!
Proposition lg:high in paper/tex/large.tex. For exactly two omissions
charge both labels separately against pairs in the longest core.
There is no need to pay for triples using both labels. At least three
omissions are handled by the two cuts of the denominator estimate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightTwo
open Finset TriplePrice
open LargeHeightLattice (piece rate)
open scoped Classical
noncomputable section

variable {X P : Block} {h : ℕ}

def marks (X P : Block) (y : ℤ) :=
  (privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P

theorem separate (hp : Longest X P) (two : X.card = P.card+2)
    (boardX : X ⊆ board 299) (size : 17 ≤ X.card) (top : X.card ≤ 49) :
    2*piece P.card ≤ (privateSet X).card := by
  have sm : 15 ≤ P.card := by omega
  have lp := hp.ap.line
  have one (y : ℤ) (hy : y ∈ X \ P) : piece P.card ≤ (marks X P y).card := by
    obtain ⟨inside,out⟩ := mem_sdiff.mp hy
    by_cases g : (step P : ℤ) ∣ y-lo P
    · obtain ⟨x,hx,pay⟩ := HeightOnGrid.lower hp lp boardX inside out g sm
      exact (LargeHeightLattice.lower sm (by omega) hx).trans pay
    have pay := HeightOffGrid.lower_raw hp lp two inside out g sm
    have ok := (LargeHeightLattice.checked size top).2.2
    rw [show X.card - 2 = P.card by omega] at ok
    unfold marks
    omega
  have diff : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨y,z,ne,eq⟩ := card_eq_two.mp diff
  have hy : y ∈ X \ P := by rw [eq]; simp
  have hz : z ∈ X \ P := by rw [eq]; simp
  have dis : Disjoint (marks X P y) (marks X P z) := by
    apply disjoint_left.mpr
    intro T ht hu
    have yin := (mem_filter.mp ht).2.1
    have sub := (mem_filter.mp hu).2.2
    exact (mem_sdiff.mp hy).2 ((mem_insert.mp (sub yin)).resolve_left ne)
  have sub : marks X P y ∪ marks X P z ⊆ privateSet X :=
    union_subset (filter_subset ..) (filter_subset ..)
  have both := card_le_card sub
  rw [card_union_of_disjoint dis] at both
  rw [two_mul]
  exact (Nat.add_le_add (one y hy) (one z hz)).trans both

theorem combined (hp : Longest X P) (gap : P.card+2 ≤ X.card)
    (boardX : X ⊆ board 299) (size : 17 ≤ X.card) :
    rate X.card ≤ (privateSet X).card := by
  have up := card_le_card boardX
  rw [card_board] at up
  by_cases big : 50 ≤ X.card
  · exact (min_le_left ..).trans (LargeHeightLattice.far hp gap big up)
  by_cases two : X.card = P.card+2
  · have ok := (LargeHeightLattice.checked size (by omega)).2.1
    rw [show X.card - 2 = P.card by omega] at ok
    exact ok.trans (separate hp two boardX size (by omega))
  exact LargeHeightLattice.three hp (by omega) size up

theorem beyond (hp : Longest X P) (gap : P.card+2 ≤ X.card)
    (boardX : X ⊆ board 299) (size : 18 ≤ X.card) : 144 ≤ (privateSet X).card :=
  (LargeHeightLattice.mono size).trans (combined hp gap boardX (by omega))

theorem at18 (hp : Longest X P) (two : X.card = P.card+2)
    (boardX : X ⊆ board 299) (size : 18 ≤ X.card) : 144 ≤ (privateSet X).card :=
  beyond hp two.ge boardX size

end
end Conjectures.Erdos272.Middle.LargeHeightTwo
