module

public import Conjectures.Erdos272.TrestleProject

/-! Retain a sufficient number of points of each core in a common window. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Trestle
open Holes CloseRows Atoll
open scoped Classical
set_option maxHeartbeats 1200000
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a b c r : ℤ} {A F G : Family} {S T Z V U P Q : Block}

variable {I J K : Block} {g : ℕ}

theorem many (h : Line P d) (hx : x ∈ P) (hy : y ∈ P) (hu : a ≤ x) (hv : y ≤ b)
    (hc : x+(q:ℤ)*d ≤ y) : q+1 ≤ (P ∩ Icc a b).card := by
  rw [← card_range (q+1)]
  apply count_inj (fun i : ℕ => x+(i:ℤ)*d)
  · intro i hi
    have := mem_range.mp hi
    have h₁ : (i:ℤ)*d ≤ (q:ℤ)*d := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h₂ : 0 ≤ (i:ℤ)*d := by positivity
    exact mem_inter.mpr ⟨h.fills hx hy (by omega) (by omega) (by simp),mem_Icc.mpr ⟨by omega,by omega⟩⟩
  intro i _ j _ he
  have hd : (d:ℤ) ≠ 0 := by have := h.pos; omega
  exact Nat.cast_injective (R:=ℤ) (mul_right_cancel₀ hd (add_left_cancel he))

def middle (a b : ℤ) (q d : ℕ) : Block := Icc (a-(q:ℤ)*d) (b+(q:ℤ)*d)

theorem retain (h : Line P d) (hq : 0 < q) (hw : q+1 ≤ P.card) (hab : a ≤ b)
    (hr : a ≤ hi P) (hl : lo P ≤ b) :
    q+1 ≤ (P ∩ middle a b q d).card := by
  have h₁ : (d:ℤ) ≤ (q:ℤ)*d := by
    exact le_mul_of_one_le_left (by omega) (by omega)
  have hd := h.pos
  by_cases hn : lo P < a-(q:ℤ)*d
  · obtain ⟨x,hx,hx',hx''⟩ := before h (z:=a) (by omega) (by omega)
    have hy := h.next hx (hi_mem h.ne) (by omega)
    have hz : x+(d:ℤ)-(q:ℤ)*d ∈ P := by
      apply h.fills (lo_mem h.ne) hy (by omega) (by omega)
      rw [sub_right_comm]
      exact dvd_sub (h.divides (lo_mem h.ne) hy) (dvd_mul_left ..)
    exact many h hz hy (by omega) (by omega) (by omega)
  by_cases hm : b+(q:ℤ)*d < hi P
  · obtain ⟨y,hy,hy',hy''⟩ := after h (z:=b) (by omega) (by omega)
    have hx := h.prev (lo_mem h.ne) hy (by omega)
    have hz : y-(d:ℤ)+(q:ℤ)*d ∈ P :=
      h.fills hx (hi_mem h.ne) (by omega) (by omega) (by simp)
    exact many h hx hz (by omega) (by omega) le_rfl
  apply hw.trans
  apply card_le_card
  intro x hx
  have := lo_le hx
  have := le_hi hx
  exact mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨by omega,by omega⟩⟩

def slab (n d s k : ℕ) (I J K U : Block) : Block :=
  Icc 1 (lo I+((pen s d:ℤ)+1)*d-1) ∪ middle (lo J) (hi K) (k-s-1) d ∪
    Icc (hi U-((pen s d:ℤ)+1)*d+1) n

theorem use_slab (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (hs : S ∈ F)
    (hw : Gates n A I J K U g) : k-s ≤ (core S ∩ slab n d s k I J K U).card := by
  have hh := h.long
  have hc : k-s ≤ (core S).card := by
    have := h.size hs
    have hv : (fringe S).card ≤ s := h.count hs
    have := core_card S
    omega
  rcases force_left l h hf hs hw with he|he
  · refine hc.trans (card_le_card ?_)
    intro y hy
    have := le_hi hy
    have := (mem_board.mp (h.inside hs (core_sub S hy))).1
    exact mem_inter.mpr ⟨hy,mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨by omega,by omega⟩))⟩
  rcases force_right l h hf hs hw with he'|he'
  · refine hc.trans (card_le_card ?_)
    intro y hy
    have := lo_le hy
    have := (mem_board.mp (h.inside hs (core_sub S hy))).2
    exact mem_inter.mpr ⟨hy,mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩)⟩
  have hab := (lo_le (l.atlas.centre hw.memJ)).trans (le_hi (l.atlas.centre hw.memK))
  have hx := retain (q:=k-s-1) (h.line hs) (by omega) (by omega) hab he he'
  rw [show k-s-1+1=k-s by omega] at hx
  exact hx.trans (card_le_card (inter_subset_inter Subset.rfl
    (fun _ hw => mem_union_left _ (mem_union_right _ hw))))

end ShortBound.Trestle
end
end Conjectures.Erdos272
