module

public import LeanNext.ADClip87
public import LeanNext.ADClipSlack

/-! Applying the discrepancy argument with the shorter exterior
length on a board of at most 87 points sharpens the low-height price. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipLow
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open ADClipSlack (slack controlled)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B : Block} {n k g q t m j z : ℕ} {c x y : ℤ}

def fee (g t q z u : ℕ) : ℕ :=
  max (ADSharp.missing u) (value g t q u - z*slack u)

def PassCost (t q z m : ℕ) :=
  ∀ g ∈ range 87, (∑ u ∈ g.divisors, fee g t q z u) ≤ m

instance (t q z m : ℕ) : Decidable (PassCost t q z m) := by
  unfold PassCost
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
private theorem seed : PassCost 0 87 3 9 := by decide +kernel
private theorem cut : PassCost 4 9 1 10 := by decide +kernel
private theorem base : PassCost 0 87 1 16 := by decide +kernel
private theorem stage : PassCost 3 12 1 13 := by decide +kernel
private theorem last : PassCost 6 9 1 10 := by decide +kernel
private theorem plain : Pass 87 9 6 10 := by decide +kernel
end

theorem gap_mem (data : ClassData G x y k) (lt : x < y)
    (inside : Inside 87 G) (ne : G.Nonempty) : (y-x).natAbs ∈ range 87 := by
  obtain ⟨S,hs⟩ := ne
  have := mem_board.mp (inside hs (data.left hs))
  have := mem_board.mp (inside hs (data.right hs))
  exact mem_range.mpr (by omega)

theorem combine_cost (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q z : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D, value g t q u) ≤
    (∑ u ∈ g.divisors, fee g t q z u) + z*(∑ u ∈ D, slack u) := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then value g t q u else 0) ≤
        fee g t q z u + (if u ∈ D then z*slack u else 0) := by
    unfold fee
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := fee g t q z),
    ← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,← mul_sum] at h
  exact h

theorem short_bound (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G) (ne : G.Nonempty) (pass : PassCost t q z m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + z*(∑ u ∈ orders G x y, slack u) := by
  have cap := pass _ (gap_mem data lt inside ne)
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (ADClip87.outer data lt inside sh ht hq false)
    (ADClip87.outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip87.capacity lt hx hy t q u)
  have h := combine_cost (g := (y-x).natAbs) (orders G x y) (filter_subset ..) t q z
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans h)
  omega

theorem check (k j : ℕ) (pair : k = 14 ∧ j = 7 ∨ k = 16 ∧ j = 9) :
    CoreCheck 87 k (k-j) := by
  intro H a b lt inside data sh three_rows _ volume _ tight
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have balance := controlled (G := H) lt
  by_contra! bad
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have beg := short_bound data lt inside sh ne seed (.inr rfl) size
    have mid := short_bound data lt inside sh ne cut (.inl (by omega)) (by omega)
    omega
  · have beg := short_bound data lt inside sh ne base (.inr rfl) size
    have mid := short_bound data lt inside sh ne stage (.inl (by omega)) (by omega)
    have low := short_bound data lt inside sh ne last (.inl (by omega)) (by omega)
    have skip : 87 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
      have := mem_range.mp (gap_mem data lt inside ne)
      omega
    have stop := ADClip87.bounded data lt inside sh ne skip plain (.inl (by omega)) (by omega)
    omega

theorem seven (w : Witness F n c B) (hn : 14 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-7) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 14 7 (.inl ⟨rfl,rfl⟩))
  rwa [show n-14+(14-7) = n-7 by omega] at p

theorem nine (w : Witness F n c B) (hn : 16 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-9) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 16 9 (.inr ⟨rfl,rfl⟩))
  rwa [show n-16+(16-9) = n-9 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipLow

