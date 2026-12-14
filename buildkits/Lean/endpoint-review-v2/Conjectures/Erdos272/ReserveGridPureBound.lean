module

public import Conjectures.Erdos272.ReserveGridPureTable

/-! Refilling exactly the missing primitive pairs, and allowing only regular intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid
open scoped Classical

variable {n d k l r w : ℕ} {U : Pool}


theorem grid_long (h : Grid U l r) : 2 ≤ l+r := by
  obtain ⟨e,he,-⟩ := h.left
  have := mem_box.mp (h.cells he)
  have := h.long e he
  omega

theorem pure_two_sided (h : Grid U l r) (hl : 0 < l) (hr : 0 < r) :
    U.card + (prim l r).card + 2 ≤ l*r + (l+r) + (bills U l r).card ∧
    U.card + 2 ≤ l*r + (l+r) := by
  let V := prim l r \ bills U l r
  let W : Pool := insert (0,0) (insert (-1,0) (insert (0,1) V))
  have sV : V ⊆ box l r \ U := fun _ he => mem_sdiff.mpr ⟨(h.absent he).1,(h.absent he).2.1⟩
  have hV (q : Pair) (hq : q ∈ V) : q.1 < 0 ∧ 0 < q.2 := (h.absent hq).2.2
  have hW : W.card = V.card + 3 := by
    have h0 : (0,1) ∉ V := fun e => absurd (hV _ e).1 (by decide)
    have h1 : (-1,0) ∉ V := fun e => absurd (hV _ e).2 (by decide)
    have h2 : (0,0) ∉ V := fun e => absurd (hV _ e).1 (by decide)
    simp [W,h0,h1,h2, -card_union_of_disjoint]
  have hb (q : Pair) (h1 : -(l:ℤ) ≤ q.1 ∧ q.1 ≤ 0) (h2 : 0 ≤ q.2 ∧ q.2 ≤ r)
      (h3 : q.2 < q.1+2) : q ∈ box l r \ U :=
    mem_sdiff.mpr ⟨mem_box.mpr ⟨h1,h2⟩,fun hh => h3.not_ge (h.long q hh)⟩
  have sW : W ⊆ box l r \ U := by
    refine insert_subset (hb _ ?_ ?_ ?_) (insert_subset (hb _ ?_ ?_ ?_)
      (insert_subset (hb _ ?_ ?_ ?_) sV)) <;> dsimp <;> omega
  have h0 : V.card + (bills U l r).card = (prim l r).card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have h1 := card_sdiff_add_card_eq_card h.cells
  rw [card_box] at h1
  have := card_le_card sW
  omega

theorem pure_edge (h : Grid U l r) (he : l = 0 ∨ r = 0) :
    21*U.card ≤ 20*(bills U l r).card + pureFee (l+r) := by
  have hs : U.card ≤ (Icc 2 (l+r)).card := by
    apply count_inj (fun p => (p.2-p.1).toNat)
    · intro p hp
      have := mem_box.mp (h.cells hp)
      have := h.long p hp
      rw [mem_Icc]
      omega
    · intro p hp q hq he'
      have := mem_box.mp (h.cells hp)
      have := h.long p hp
      have := mem_box.mp (h.cells hq)
      have := h.long q hq
      apply Prod.ext <;> omega
  rw [Nat.card_Icc] at hs
  have hn : ¬ Deficit U := by
    rintro ⟨⟨p,hp,hp'⟩,-⟩
    have := mem_box.mp (h.cells hp)
    unfold Wide at hp'
    omega
  have hp := h.pay.2 hn
  by_cases hw : l+r ≤ 8
  · unfold pureFee
    split_ifs <;> omega
  have ht := h.refill
  rw [card_box,show l*r = 0 by rcases he with rfl|rfl <;> simp] at ht
  have hd := prim_density l r
  have hm : 9*(l+r) ≤ (l+r)^2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem pure_medium (h : Grid U l r) (hl : 0 < l) (hr : 0 < r) (hw : l+r ≤ 30) :
    21*U.card ≤ 20*(bills U l r).card + pureFee (l+r) := by
  obtain ⟨hp,hu⟩ := pure_two_sided h hl hr
  by_cases he : l+r = 12
  · have hm := product_bound l r
    rw [he] at hm
    have := h.pay.1
    rw [he,show pureFee 12 = 66 by decide]
    omega
  have h1 := bad_cover l r
  have h2 : (∑ a ∈ sieve (l+r), (pairs (mults l r a)).card)
      ≤ ∑ a ∈ sieve (l+r), (l/a+r/a).choose 2 := by
    apply sum_le_sum
    intro a ha
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le (by have := sieve_lb ha; omega))
  have h3 := pure_small_table l (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))
    hl hr hw he
  omega

theorem pure_volume (h : Grid U l r) :
    21*U.card ≤ 20*(bills U l r).card + pureFee (l+r) := by
  by_cases he : l = 0 ∨ r = 0
  · exact pure_edge h he
  have hl : 0 < l := by omega
  have hr : 0 < r := by omega
  by_cases hw : l+r ≤ 30
  · exact pure_medium h hl hr hw
  obtain ⟨hp,hu⟩ := pure_two_sided h hl hr
  have hm := product_bound l r
  by_cases hs : 140 ≤ l+r
  · have hd := prim_density l r
    rw [sq] at hd
    have := Nat.mul_le_mul_right (l+r) hs
    omega
  have h1 := bad_cover l r
  have h2 : (∑ a ∈ sieve (l+r), (pairs (mults l r a)).card)
      ≤ ∑ a ∈ sieve (l+r), ((l+r)/a).choose 2 := by
    apply sum_le_sum
    intro a ha
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le' (by have := sieve_lb ha; omega))
  have h3 := pure_table (l+r) (mem_range.mpr (by omega)) (by omega)
  omega

end ReserveGrid

end
end Conjectures.Erdos272
