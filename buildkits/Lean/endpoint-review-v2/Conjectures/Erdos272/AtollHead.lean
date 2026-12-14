module

public import Conjectures.Erdos272.AtollWindow

/-! Cut one term except at the unique possible change of spacing. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Atoll
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem starts (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (hg : (d:ℤ) ∣ lo (core T) - lo (core S))
    (hlo : lo (core S) ≤ lo (core T))
    (hh : lo (core T) < lo (core S)+((s:ℤ)+1)*d) : S = T := by
  have hp := h.step_pos
  have hd : 0 < (d:ℤ) := by omega
  have he : lo (core T) ≤ lo (core S)+(s:ℤ)*d := by
    obtain ⟨i,hi⟩ := hg
    have : i ≤ s := by
      by_contra! ht
      have := mul_le_mul_of_nonneg_right (show (s:ℤ)+1 ≤ i by omega) hd.le
      rw [mul_comm (d:ℤ)] at hi
      omega
    have := mul_le_mul_of_nonneg_right this hd.le
    rw [mul_comm (d:ℤ)] at hi
    omega
  have hw {S : Block} (hs : S ∈ G) :
      lo (core S) + (2*(s:ℤ)+1)*d ≤ hi (core S) := by
    have := h.core_size hs
    have hc := mul_le_mul_of_nonneg_right
      (show 2*(s:ℤ)+1 ≤ ((core S).card:ℤ)-1 by omega) hd.le
    rw [← (h.line hs).width] at hc
    omega
  let x := lo (core T)+((s:ℤ)+1)*d
  have ax : x-lo (core T) = ((s:ℤ)+1)*d := by unfold x; ring
  have hx₀ : lo (core T) ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have hx₁ : (d:ℤ) ∣ x-lo (core T) := ax.symm ▸ dvd_mul_left _ _
  have hx₂ : (d:ℤ) ∣ x-lo (core S) := across hg hx₁
  have hx : x ∈ core S := ((h.line hs).mem_iff (lo_mem (h.line hs).ne)).mpr
    ⟨hlo.trans hx₀,by nlinarith only [ax,hw hs,he],hx₂⟩
  have hx' : x ∈ core T := ((h.line ht).mem_iff (lo_mem (h.line ht).ne)).mpr
    ⟨hx₀,by nlinarith only [ax,hw ht,show 0 ≤ (s:ℤ)*d by positivity],hx₁⟩
  apply h.preserve hs ht hz hz' hlo hx
  refine mem_trim.mpr ⟨hx',?_⟩
  have := h.count ht
  have := mul_le_mul_of_nonneg_right (show ((f T+1:ℕ):ℤ) ≤ (s:ℤ)+1 by omega) hd.le
  omega

def fine (d s : ℕ) (z : ℤ) (S : Block) :=
  if refines s d = true ∧ nearHead d s z S then short d S else trim (core S) d 1

theorem fine_sub (d s : ℕ) (z : ℤ) (S : Block) : fine d s z S ⊆ core S := by
  unfold fine
  split
  · exact short_sub ..
  exact filter_subset ..

theorem preserve (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (hlo : lo (core S) ≤ lo (core T)) (hx : x ∈ core S)
    (hx' : x ∈ fine d s z T) : S = T := by
  unfold fine at hx'
  split at hx'
  · exact h.preserve hs ht hz hz' hlo hx hx'
  next hno =>
    by_contra hne
    obtain ⟨hxT,hxx⟩ := mem_trim.mp hx'
    simp only [Nat.cast_one,one_mul] at hxx
    have h₀ := lo_mem (h.line ht).ne
    have h₁ : lo (core T) ∈ core S := ((h.line hs).mem_iff hx).mpr
      ⟨hlo,by have := le_hi hx; omega,(h.line ht).divides hxT h₀⟩
    have hp := h.step_pos
    have h₂ := (h.line hs).next h₁ hx (by omega)
    have h₃ := (h.line ht).next h₀ hxT (by omega)
    exact hno (atHead h hs ht hne hz hz' h₁ h₂ h₃)

end ShortBound.Atoll

end
end Conjectures.Erdos272
