module

public import LeanNext.TripleContacts
public import LeanNext.TripleAntichain
public import LeanNext.TripleInner
public import LeanNext.TripleInnerStep
public import LeanNext.TripleReserve

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal and eq:pairs-fee.
With one central pair both ends are compulsory in every wholly central
progression. Its distance gives a joint loss at steps one, two and three.
Otherwise retain the pair count for further deductions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleCases
open Finset WorstPoint
open TripleInner (band lost)
open TripleContacts (Reduced mark load)
open TripleReserve (Combined deficit loss)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S : Block} {c u : ℤ} {n a : ℕ}

def gain (F : Family) (n : ℕ) := n-6-3*lost F n

theorem reduced (w : Witness F n c W) (hu : n ≤ 71) :
    Reduced n F (TripleInner.core n) (gain F n) := by
  intro pos x y hx hy ne G sub left right
  have dist : (y-x).natAbs ≤ 50 := by
    have x1 := mem_Icc.mp hx
    have y1 := mem_Icc.mp hy
    omega
  have inside : band F n ⊆ F := (filter_subset ..).trans (step_sub Subset.rfl 1)
  have through (Q : Block) (hQ : Q ∈ band F n) : Line Q 1 ∧ x ∈ Q ∧ y ∈ Q := by
    obtain ⟨ordinary,all⟩ := mem_filter.mp hQ
    exact ⟨byStep_line (F := F) Subset.rfl ordinary,all hx,all hy⟩
  have small : G.card ≤ 3*lost F n :=
    TripleAntichain.bound_three w.good w.inside sub left right ne dist inside through
  unfold gain at *
  omega

def primary (n a : ℕ) := (n+1-24)^2/4 - (n+1-24-a)^2/4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem prices : ∀ i ∈ Icc 58 71, ∀ j ∈ Icc 1 (i-25),
    2*i+7+9 ≤ i+primary i j+TripleInnerStep.loss i j 2+TripleInnerStep.loss i j 3 := by
  decide +kernel

theorem three (n : ℕ) (F : Family) :
    deficit n F 3 = TripleEnd.stepCost (n-1) 1 - (ordinary F).card +
      loss n F 2 + loss n F 3 := by
  have same : longProgressions F 3 1 = ordinary F := by
    exact filter_true_of_mem (fun _ hs => (mem_regular.mp (mem_byStep.mp hs).1).2.2)
  rw [deficit,← TripleWeighted.total_eq]
  change 0 + loss n F 1 + loss n F 2 + loss n F 3 = _
  rw [zero_add]
  rw [show loss n F 1 = TripleEnd.stepCost (n-1) 1 - (ordinary F).card by rw [loss,same]]

structure Several (n : ℕ) (F : Family) (K : Finset (ℤ × ℤ)) : Prop where
  count : 2 ≤ K.card
  points : ∀ e ∈ K, mark (TripleInner.core n) e
  hits : ∀ S ∈ regular F, S ⊆ TripleInner.core n → TripleSteps.hits K S
  cost : (crooked F).card + (tiny F).card + K.card*gain F n ≤ 7*n-25

theorem release (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 58 ≤ n) (hu : n ≤ 71) :
    Combined n F 3 (2*n+7) ∨ ∃ K, Several n F K := by
  have space : gain F n+6 ≤ n := by unfold gain; omega
  obtain ⟨P,hit,expense⟩ := TripleContacts.contacts_bound w r hh hk space (reduced w hu)
  let K := P.filter (mark (TripleInner.core n))
  have central (S : Block) (hs : S ∈ regular F) (localS : S ⊆ TripleInner.core n) :
      TripleSteps.hits K S := by
    obtain ⟨e,edge,x,y,ne⟩ := hit S (regular_sub _ hs)
    exact ⟨e,mem_filter.mpr ⟨edge,localS x,localS y,ne⟩,x,y,ne⟩
  change (crooked F).card + (tiny F).card + K.card*gain F n ≤ 7*n-25 at expense
  by_cases several : 2 ≤ K.card
  · exact .inr ⟨K,several,fun _ he => (mem_filter.mp he).2,central,expense⟩
  left
  rw [Combined,three]
  by_cases empty : K.card = 0
  · have miss (S : Block) (hs : S ∈ ordinary F) : ¬ S ⊆ TripleInner.core n := by
      intro h
      obtain ⟨e,he,_⟩ := central S (mem_byStep.mp hs).1 h
      exact (card_pos.mpr ⟨e,he⟩).ne' empty
    have holes := TripleInner.none w hn hu miss
    omega
  have only : K.card = 1 := by omega
  obtain ⟨e,he⟩ := card_eq_one.mp only
  have edge : e ∈ K := by rw [he]; exact mem_singleton_self e
  obtain ⟨hx,hy,ne⟩ := (mem_filter.mp edge).2
  have forced (S : Block) (hs : S ∈ regular F) (h : S ⊆ TripleInner.core n) :
      e.1 ∈ S ∧ e.2 ∈ S := by
    obtain ⟨p,hp,x,y,_⟩ := central S hs h
    rw [he,mem_singleton] at hp
    subst p
    exact ⟨x,y⟩
  have holes := TripleInner.one w hn hu hx hy ne
    (fun S hs => forced S (mem_byStep.mp hs).1)
  have dist : (e.2-e.1).natAbs ∈ Icc 1 (n-25) := by
    have x := mem_Icc.mp hx
    have y := mem_Icc.mp hy
    exact mem_Icc.mpr (by omega)
  have pay := prices n (mem_Icc.mpr ⟨hn,hu⟩) _ dist
  have second := TripleInnerStep.price w hn hu (d := 2) (by decide) (by decide) hx hy ne forced
  have third := TripleInnerStep.price w hn hu (d := 3) (by decide) (by decide) hx hy ne forced
  unfold primary at pay
  unfold loss
  rw [only,one_mul,gain] at expense
  omega

theorem standard (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 58 ≤ n) (hu : n ≤ 71) :
    Combined n F 3 (2*n-15) := by
  rcases release w r hh hk hn hu with full|⟨K,several⟩
  · unfold Combined at full ⊢
    omega
  have repeated := Nat.mul_le_mul_right (gain F n) several.count
  have holes := TripleInner.many w hn hu
  have bound := (Nat.add_le_add_left repeated ((crooked F).card + (tiny F).card)).trans several.cost
  unfold gain at bound
  rw [Combined,three]
  omega

end
end Conjectures.Erdos272.Middle.TripleCases
