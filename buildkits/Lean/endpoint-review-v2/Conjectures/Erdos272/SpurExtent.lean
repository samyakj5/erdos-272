module

public import Conjectures.Erdos272.SpurSides

/-! Repeated fringe marks require successive strides of full cropped length. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Spur
open Holes CloseRows
open scoped Classical
variable {n d s k t j g N M H Δ lo' hi' u : ℕ} {x y z a : ℤ} {A F G W : Family} {S T Z V U R : Block}

def extent (k s j : ℕ) := k-2*s-3+j*(k-2*s-1)

theorem fan_area (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (x z : ℤ) :
    (fans (column F d x) z).card * length k s ≤ (stripe n d x ∩ away n A z).card := by
  let V := stripe n d x \ away n A z
  let W := fans (column F d x) z
  have hw : W ⊆ F := (filter_subset ..).trans (column_sub ..)
  have hx (S) (hs : S ∈ W) := h.in_stripe (mem_filter.mp hs).1
  refine coverage h hw (fun _ hs => (mem_filter.mp hs).2) hx (stripe_grid n d x)
    (V:=V) sdiff_subset ?_ ?_ ?_
  · intro y hy he
    exact mem_inter.mpr ⟨hy,Classical.byContradiction fun hv => he (mem_sdiff.mpr ⟨hy,hv⟩)⟩
  · intro u hu v hv y hy h₁ h₂
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hy,visible_solid l.atlas (mem_stripe.mp hu).1 (mem_stripe.mp hv).1
      hu' hv' h₁ h₂⟩
  intro S hs
  have hh : core S ∩ V ⊆ core S \ away n A z := by
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).1,(mem_sdiff.mp (mem_inter.mp hy).2).2⟩
  have hs' := hw hs
  have ht := hf hs'
  exact (card_le_card hh).trans ((outside_card l.good l.inside subset_union_right
    (fun _ hI => l.atlas.line hI) (mem_union_left A ht) (l.crooked ht)
    (core_longest (h.ne hs')) (h.line hs') (mem_filter.mp hs).2).trans
      (Nat.add_le_add_right (h.count hs') _))

theorem repeated (hs₀ : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hm : j < (fans (column F d x) z).card) :
    z ∈ Holes.allowed n A (extent k s j*d) := by
  let W := fans (column F d x) z
  let R := stripe n d x ∩ away n A z
  obtain ⟨S,hS⟩ := card_pos.mp (Nat.zero_lt_of_lt hm)
  have hz : z ∈ S := (mem_sdiff.mp (mem_filter.mp hS).2).1
  have hs := column_sub _ _ _ (mem_filter.mp hS).1
  refine mem_allowed.mpr ⟨h.inside hs hz,?_⟩
  have ht := (Nat.mul_le_mul_right (length k s) hm).trans (fan_area l h hf x z)
  have hl := h.long
  have h₂ : extent k s j+2 ≤ R.card ∨ extent k s j=0 := by
    change (j+1)*length k s ≤ R.card at ht
    rw [add_mul,one_mul] at ht
    unfold extent length at *
    omega
  have h₃ : R.card*d ≤ (away n A z).card+2*d :=
    uncovered_tails ((stripe_grid n d x).sub inter_subset_left) h.step_pos
      inter_subset_right (fun _ hi => l.atlas.line hi)
  rcases h₂ with h₂|h₂
  · have h₄ := Nat.mul_le_mul_right d h₂
    rw [add_mul] at h₄
    omega
  simp [h₂]

end ShortBound.Spur
end
end Conjectures.Erdos272
