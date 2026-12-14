module

public import Conjectures.Erdos272.ReserveGridCost
public import Conjectures.Erdos272.ReserveGridZoneCost

/-! A quadratic count for every obstructed step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {F : Family} {B : Finset ℕ} {n t l r : ℕ} {c : ℤ}

open scoped Classical

theorem grid_bound (hg : Grid G l r) :
    4*G.card ≤ (l+r)^2 + 4*(l+r) := by
  have sub : G ⊆ (box l r).erase (0,0) := by
    intro e he
    refine mem_erase.mpr ⟨?_,hg.cells he⟩
    rintro rfl
    have := hg.long _ he
    simp at this
  have h := card_le_card sub
  rw [card_erase_of_mem (by simp),card_box] at h
  have h' := product_bound l r
  rw [sq]
  omega

theorem regular_bound (hf : Good F) (hb : Inside n F) (hd : d ∣ denom) :
    4*denom^2*(byStep (regular F) d).card ≤
      (n-1)^2*(unit d)^2 + 4*denom*(n-1)*unit d := by
  by_cases he : (byStep (regular F) d).Nonempty
  · obtain ⟨c,h⟩ := byStep_anchor hf Subset.rfl he
    obtain ⟨l,r,hg⟩ := h.grid he
    have hs := grid_bound hg
    rw [h.count] at hs
    have hw := (h.bounds (hb.sub (step_sub Subset.rfl d)) hg).2.2
    have h' := Nat.mul_le_mul_right (unit d) (show (l+r)*d ≤ n-1 by omega)
    rw [Nat.mul_assoc, Nat.mul_comm d,unit_mul hd] at h'
    have h1 := Nat.mul_le_mul_left (denom^2) hs
    have h2 := Nat.mul_le_mul h' h'
    have h3 := Nat.mul_le_mul_left (4*denom) h'
    linarith only [h1,h2,h3]
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
  exact Nat.zero_le _

theorem bill_zero (hf : Good F) (ht : t ≤ 12) (hA : Limited F c t)
    (hd : 12 < d) : bill F c d = 0 := by
  unfold bill
  split
  next h =>
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro he
    have hna : ¬ Aligned F c d := fun ha => aligned_not_blocked hf ha he h
    obtain ⟨S,hs⟩ := he
    obtain ⟨hr,hstep⟩ := mem_byStep.mp hs
    have hle := hA _ (mem_avoids.mpr ⟨hr,not_aligned hf hna hs⟩)
    omega
  rfl

theorem bill_cover (hf : Good F) (ht : t ≤ 12) (hn : 12 ≤ n) (hA : Limited F c t) :
    ∑ d ∈ Icc 1 n, bill F c d ≤
      ∑ i ∈ blocks F c, ∑ d ∈ multiples i, (byStep (regular F) d).card := by
  have he : ∑ d ∈ Icc 1 12, bill F c d = ∑ d ∈ Icc 1 n, bill F c d := by
    refine sum_subset (Icc_subset_Icc le_rfl hn) ?_
    intro d hd hn'
    apply bill_zero hf ht hA
    simp only [mem_Icc] at hd hn'
    omega
  rw [← he]
  simp only [multiples,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  unfold bill
  split
  next h =>
    obtain ⟨i,hi,hdiv⟩ := h
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hi)
    rw [ite_eq_left hdiv]
  exact Nat.zero_le _

theorem bill_mass (hf : Good F) (hb : Inside n F) (ht : t ≤ 12)
    (hn : 12 ≤ n) (hA : Limited F c t) :
    4*denom^2 * (∑ d ∈ Icc 1 n, bill F c d) ≤
      (n-1)^2 * regularMass (blocks F c) + 4*denom*(n-1) * gapMass (blocks F c) := by
  apply (Nat.mul_le_mul_left _ (bill_cover hf ht hn hA)).trans
  unfold regularMass gapMass
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun d hd =>
    regular_bound hf hb (small_factor d (mem_filter.mp hd).1)

end ReserveGrid

end
end Conjectures.Erdos272
