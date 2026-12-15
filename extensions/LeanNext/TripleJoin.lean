module

public import LeanNext.TripleContacts
public import LeanNext.TripleAntichain
public import LeanNext.TripleHoles
public import LeanNext.TripleDiscount
public import LeanNext.TripleCheap

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, Lemma lem:pairs-width
and eq:pairs-fee. Count the contact pairs lying in the central block.
Every such pair saves its initial price less four times the exterior
size. With zero or one such pair there is a compensating loss of
ordinary intervals in the block. The weighted nonordinary estimate
then completes all boards from 72 through 82. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleJoin
open Finset WorstPoint
open TripleHoles (core band lost)
open TripleContacts (Reduced mark load)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S : Block} {c u : ℤ} {n : ℕ}

def gain (F : Family) (n : ℕ) := n-6-4*lost F n

theorem reduced (w : Witness F n c W) (hu : n ≤ 82) :
    Reduced n F (TripleHoles.core n) (gain F n) := by
  intro pos x y hx hy ne G sub left right
  have dist : (y-x).natAbs ≤ 50 := by
    have x1 := mem_Icc.mp hx
    have y1 := mem_Icc.mp hy
    omega
  have inside : band F n ⊆ F := (filter_subset ..).trans (step_sub Subset.rfl 1)
  have through (Q : Block) (hQ : Q ∈ band F n) : Line Q 1 ∧ x ∈ Q ∧ y ∈ Q := by
    obtain ⟨ordinary,all⟩ := mem_filter.mp hQ
    exact ⟨byStep_line (F := F) Subset.rfl ordinary,all hx,all hy⟩
  have small : G.card ≤ 4*lost F n :=
    TripleAntichain.bound w.good w.inside sub left right ne dist inside through
  unfold gain at *
  omega

theorem combined (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 72 ≤ n) (hu : n ≤ 82) :
    TripleOrdinary.Combined n F := by
  have space : gain F n+6 ≤ n := by unfold gain; omega
  obtain ⟨P,hit,expense⟩ := TripleContacts.contacts_bound w r hh hk space (reduced w hu)
  let K := P.filter (mark (TripleHoles.core n))
  have central (S : Block) (hs : S ∈ ordinary F) (localS : S ⊆ TripleHoles.core n) :
      ∃ e ∈ K, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := by
    obtain ⟨e,edge,x,y,ne⟩ := hit S (step_sub Subset.rfl 1 hs)
    exact ⟨e,mem_filter.mpr ⟨edge,localS x,localS y,ne⟩,x,y,ne⟩
  unfold TripleOrdinary.Combined TripleOrdinary.budget
  change (crooked F).card + (tiny F).card + K.card*gain F n ≤ 7*n-25 at expense
  by_cases empty : K.card = 0
  · have miss (S : Block) (hs : S ∈ ordinary F) : ¬ S ⊆ TripleHoles.core n := by
      intro h
      obtain ⟨e,he,_⟩ := central S hs h
      exact (card_pos.mpr ⟨e,he⟩).ne' empty
    have holes := TripleHoles.none w hn hu miss
    omega
  by_cases only : K.card = 1
  · obtain ⟨e,he⟩ := card_eq_one.mp only
    have edge : e ∈ K := by rw [he]; exact mem_singleton_self e
    have ne : e.1 ≠ e.2 := (mem_filter.mp edge).2.2.2
    have forced (S : Block) (hs : S ∈ ordinary F) (h : S ⊆ TripleHoles.core n) : e.1 ∈ S ∧ e.2 ∈ S := by
      obtain ⟨p,hp,x,y,_⟩ := central S hs h
      rw [he,mem_singleton] at hp
      subst p
      exact ⟨x,y⟩
    have holes := TripleHoles.one w hn hu ne forced
    rw [only,one_mul,gain] at expense
    omega
  have repeated := Nat.mul_le_mul_right (gain F n) (show 2 ≤ K.card by omega)
  have holes := TripleHoles.many w hn hu
  have bound := (Nat.add_le_add_left repeated ((crooked F).card + (tiny F).card)).trans expense
  unfold gain at bound
  omega

theorem equal_three (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 72 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases high : 83 ≤ n
  · exact TripleCheap.equal_three w r hh hk high hu
  exact TripleDiscount.bound w r hh hk hn (by omega) (combined w r hh hk hn (by omega))

end
end Conjectures.Erdos272.Middle.TripleJoin
