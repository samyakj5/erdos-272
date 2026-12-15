module

public import LeanNext.SevenBridgeColumns

/-!
Support for the small-step part of Proposition lg:seven. When at most
three core terms lie in the ordinary union, occurrences of a given fringe
label must consume disjoint charges from the exterior, across all residues.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset CloseRows ShortBound Holes
open scoped Classical BigOperators
noncomputable section

variable {n k d : ℕ} {A H : Family} {Z V : Block} {a : ℤ}

theorem exterior_fan (l : Atlas n A a) (h : Batch n k 2 d Z H)
    (small : ∀ S ∈ H, (core S ∩ region A).card ≤ 3) (x : ℤ) :
    (fans H x).card*(k-5) ≤ (exterior n A).card := by
  let W := Ico (0:ℤ) d
  let tag := fun y : ℤ => y % (d:ℤ)
  have hp : 0 < (d:ℤ) := by exact_mod_cast h.step_pos
  have win (y : ℤ) : tag y ∈ W :=
    mem_Ico.mpr ⟨Int.emod_nonneg y hp.ne',Int.emod_lt_of_pos y hp⟩
  have first : (fans H x).card =
      ∑ r ∈ W, ((fans H x).filter fun S => res d S = r).card :=
    card_eq_sum_card_fiberwise (f:=res d) (fun S _ => win (lo (core S)))
  have last : (exterior n A).card =
      ∑ r ∈ W, ((exterior n A).filter fun y => tag y = r).card :=
    card_eq_sum_card_fiberwise (f:=tag) (fun y _ => win y)
  rw [first,last,sum_mul]
  apply sum_le_sum
  intro r hr
  let R := (fans H x).filter fun S => res d S = r
  have sub : R ⊆ H := (filter_subset ..).trans (filter_subset ..)
  have all (S) (hs : S ∈ R) : core S ⊆ stripe n d r := by
    have eq : res d S = r := (mem_filter.mp hs).2
    have red : res d S = r % (d : ℤ) := by
      rw [← eq]
      simp only [res,Int.emod_emod]
    exact h.in_stripe (mem_column.mpr ⟨sub hs,Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp red)⟩)
  have gap (y : ℤ) (hy : y ∈ stripe n d r) (miss : y ∉ stripe n d r ∩ region A) :
      y ∈ (exterior n A).filter fun y => tag y = r := by
    obtain ⟨yb,dv⟩ := mem_stripe.mp hy
    have eq : tag y = r % (d:ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dv)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨yb,fun yes => miss (mem_inter.mpr
      ⟨mem_stripe.mpr ⟨yb,dv⟩,yes⟩)⟩,?_⟩
    exact eq.trans (Int.emod_eq_of_lt (mem_Ico.mp hr).1 (mem_Ico.mp hr).2)
  have fee := Spur.coverage h sub (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
    all (stripe_grid n d r) inter_subset_left gap
    (fun _ h₁ _ h₂ _ h₃ le ge => mem_inter.mpr ⟨h₃,l.between (mem_inter.mp h₁).2
      (mem_inter.mp h₂).2 le ge⟩)
    (fun _ hs => (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans
      (small _ (sub hs)))
  rwa [show length k 2 = k-5 by unfold length; omega] at fee

theorem hidden_hitting (l : Atlas n A a) (h : Batch n k 2 d Z H)
    (low : 8 ≤ k) (small : ∀ S ∈ H, (core S ∩ region A).card ≤ 3)
    (hit : ∀ S ∈ H, ∃ x ∈ V, x ∈ fringe S) :
    H.card ≤ V.card*((exterior n A).card/(k-5)) := by
  apply count_cover_le (fans H)
  · intro S hs
    obtain ⟨x,hx,sx⟩ := hit S hs
    exact ⟨x,hx,mem_filter.mpr ⟨hs,sx⟩⟩
  intro x _
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k-5)).mpr (exterior_fan l h small x)

end
end Conjectures.Erdos272.Middle.SevenBridge
