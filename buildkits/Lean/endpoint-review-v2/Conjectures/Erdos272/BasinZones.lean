module

public import Conjectures.Erdos272.BasinEnd

/-! An ordinary interval containing a fringe mark cannot see a long one-sided piece of the core. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem avoid_width (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hi : Q ∈ A) (hzI : z ∈ Q)
    (hx : x ∈ core S) (h₁ : x ∈ Q) (hy : y ∈ core S) (h₂ : y ∈ Q)
    (hxy : x+(s:ℤ)*d = y) (ho : z < x ∨ y < z) : False := by
  have hp := h.step_pos
  have hl := h.line hs
  have hb := l.atlas.line hi
  have ha (i : ℕ) (hi : i ≤ s) : x+(i:ℤ)*d ∈ core S ∩ Q := by
    have hu := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ s by omega) (Int.natCast_nonneg d)
    have hv : 0 ≤ (i:ℤ)*d := by positivity
    exact mem_inter.mpr ⟨hl.fills hx hy (by omega) (by omega) (by simp),
      segment hb h₁ h₂ (by omega) (by omega)⟩
  have hw : s ≤ ((fringe S).erase z).card := by
    rw [← card_range s]
    apply count_cert (fun (i : ℕ) (w : ℤ) => x+(i:ℤ)*d < w ∧ w < x+((i:ℤ)+1)*d)
    · intro i hi'
      have ht := mem_range.mp hi'
      obtain ⟨hx',h₁'⟩ := mem_inter.mp (ha i ht.le)
      have hu := ha (i+1) ht
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc] at hu
      obtain ⟨hy',h₂'⟩ := mem_inter.mp hu
      obtain ⟨w,hw,h₃,h₄⟩ := pay_gap l.good (mem_union_left A (hf hs))
        (l.crooked (hf hs)) (core_longest (h.ne hs)) hl hz hx' hy'
        (mem_union_right G hi) hb h₁' h₂' hzI
      have hl : 0 ≤ (i:ℤ)*d := by positivity
      have hr := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ s by omega) (Int.natCast_nonneg d)
      rw [add_mul,one_mul] at hr
      refine ⟨w,mem_erase.mpr ⟨by omega,hw⟩,h₃,?_⟩
      rw [add_mul,one_mul]
      omega
    intro i _ j _ w _ h₃ h₄
    rcases lt_trichotomy i j with e|e|e
    · have := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega) (Int.natCast_nonneg d)
      omega
    · exact e
    have := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ i by omega) (Int.natCast_nonneg d)
    omega
  have ht : (fringe S).card ≤ s := h.count hs
  have := card_erase_add_one hz
  omega

theorem slice (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hi : Q ∈ A) (hzI : z ∈ Q)
    (hx : x ∈ core S) (h₁ : x ∈ Q) (hy : y ∈ core S) (h₂ : y ∈ Q)
    (hxy : x+((s:ℤ)+1)*d = y) : False := by
  have h₀ : (core S \ away n A z).card ≤ s+1 :=
    (outside_card l.good l.inside subset_union_right (fun _ hI => l.atlas.line hI)
      (mem_union_left A (hf hs)) (l.crooked (hf hs)) (core_longest (h.ne hs))
      (h.line hs) hz).trans (Nat.add_le_add_right (h.count hs) _)
  have he : (range (s+2)).card ≤ (core S \ away n A z).card := by
    apply count_inj (fun i : ℕ => x+(i:ℤ)*d)
    · intro i hi'
      have ht := mem_range.mp hi'
      have hu := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ s+1 by omega) (Int.natCast_nonneg d)
      have hv : 0 ≤ (i:ℤ)*d := by positivity
      refine mem_sdiff.mpr ⟨(h.line hs).fills hx hy (by omega) (by omega) (by simp),?_⟩
      intro hno
      exact (mem_away.mp hno).2 Q hi hzI (segment (l.atlas.line hi) h₁ h₂ (by omega) (by omega))
    intro i _ j _ hi
    have := mul_right_cancel₀ (show (d:ℤ) ≠ 0 by have := h.step_pos; omega) (add_left_cancel hi)
    omega
  rw [card_range] at he
  omega

end ShortBound.Basin

end
end Conjectures.Erdos272
