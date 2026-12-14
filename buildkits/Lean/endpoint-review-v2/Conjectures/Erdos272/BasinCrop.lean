module

public import Conjectures.Erdos272.BasinSplit

/-! Count all but one core point in the invisible part of a shared label's column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def shift (d : ℕ) (z x : ℤ) := if x ≤ z then x-d else x

theorem shift_inj (d : ℕ) (z : ℤ) : Function.Injective (shift d z) := by
  intro x y h
  unfold shift at h
  split_ifs at h <;> omega

def remnant (d : ℕ) (z : ℤ) (S : Block) := (trim (core S) d 1).image (shift d z)

theorem size (h : Batch n k s d Z F) (hs : S ∈ F) :
    k-s-1 ≤ (remnant d z S).card := by
  rw [remnant,card_image_of_injective _ (shift_inj ..)]
  have := trim_size (h.line hs) 1
  have hf : (fringe S).card ≤ s := h.count hs
  have := h.size hs
  have := core_card S
  omega

theorem hidden_remnant (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hsafe : Safe n k s d A a)
    (hr : z ∈ region A) :
    remnant d z S ⊆ core S ∩ away n A z := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hx' := trim_start (h.line hs) hx
  obtain ⟨hx,hxx⟩ := mem_trim.mp hx
  simp only [Nat.cast_one,one_mul] at hxx hx'
  have hp := h.step_pos
  have hu := le_hi hx
  have hh := hidden l h hf hs hz
  rcases far l h hf hs hz hsafe hr with hz|hz
  · rw [shift,ite_eq_right (by omega)]
    exact mem_inter.mpr ⟨hx,hh.1 hz (mem_Icc.mpr ⟨hxx,hu⟩)⟩
  rw [shift,ite_eq_left (by omega)]
  exact mem_inter.mpr ⟨hx',hh.2 hz (mem_Icc.mpr ⟨by omega,by omega⟩)⟩

theorem is_fine (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hsafe : Safe n k s d A a)
    (hr : z ∈ region A) : fine d s z S = trim (core S) d 1 := by
  unfold fine
  refine ite_eq_right ?_
  intro hn
  have hh := hn.2
  unfold nearHead at hh
  rcases far l h hf hs hz hsafe hr with hv|hv
  · omega
  have hu := span h hs
  have := h.long
  have := mul_le_mul_of_nonneg_right (show (s:ℤ) ≤ ((k-s-1:ℕ):ℤ) by omega)
    (Int.natCast_nonneg d)
  omega

theorem area (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hsafe : Safe n k s d A a) (hr : z ∈ region A) (x : ℤ) :
    (fans (column F d x) z).card * (k-s-1) ≤ (stripe n d x ∩ away n A z).card := by
  have hsub : fans (column F d x) z ⊆ F := (filter_subset ..).trans (column_sub ..)
  apply count_pack (remnant d z)
  · intro S hs y hy
    have hh := hidden_remnant l h hf (hsub hs) (mem_filter.mp hs).2 hsafe hr hy
    exact mem_inter.mpr ⟨h.in_stripe (mem_filter.mp hs).1 (mem_inter.mp hh).1,(mem_inter.mp hh).2⟩
  · intro S hs T ht y hy hy'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,hvu⟩ := mem_image.mp hy'
    have := shift_inj d z hvu
    subst v
    have hz := (mem_filter.mp hs).2
    have hz' := (mem_filter.mp ht).2
    have hh : u ∈ fine d s z T := (is_fine l h hf (hsub ht) hz' hsafe hr).symm ▸ hv
    have hs' : u ∈ fine d s z S := (is_fine l h hf (hsub hs) hz hsafe hr).symm ▸ hu
    rcases le_total (lo (core S)) (lo (core T)) with he|he
    · exact preserve h (hsub hs) (hsub ht) hz hz' he (mem_trim.mp hu).1 hh
    exact (preserve h (hsub ht) (hsub hs) hz' hz he (mem_trim.mp hv).1 hs').symm
  exact fun _ hs => size h (hsub hs)

end ShortBound.Basin

end
end Conjectures.Erdos272
