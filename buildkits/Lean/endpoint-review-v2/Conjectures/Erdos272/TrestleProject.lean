module

public import Conjectures.Erdos272.TrestleScale

/-! Near cores either extend through a central interval or stay in one short end region. -/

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

theorem cut (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (hs : S ∈ F)
    (hz : z ∈ fringe S) (hi : I ∈ A) (hz' : z ∈ I) (hx : x ∈ core S) (hx' : x ∈ I)
    (hy : y ∈ core S) (hy' : y ∈ I) (he : x+((pen s d:ℤ)+1)*d=y) : False := by
  by_cases hr : refines s d = true
  · apply Atoll.slice l h hf hs hz hi hz' hx hx' hy hy'
    simpa [pen,hr] using he
  have hn : S ≠ I := fun he => l.crooked (hf hs) (he.symm ▸ (show AP I from ⟨1,l.atlas.line hi⟩))
  obtain ⟨e,hu⟩ := l.good (mem_union_left _ (hf hs)) (mem_union_right _ hi) hn
  have hh : x+(d:ℤ)=y := by simpa [pen,hr] using he
  have hxy : x+(d:ℤ) ∈ S ∩ I := hh.symm ▸ mem_inter.mpr ⟨core_sub S hy,hy'⟩
  exact hr (broken (core_longest (h.ne hs)) (h.line hs) hu inter_subset_left hx
    (mem_inter.mpr ⟨core_sub S hx,hx'⟩) hxy hz (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hz'⟩)
    (h.count hs)).1

theorem ends (h : Batch n k s d Z F) (hs : S ∈ F) :
    lo (core S)+((pen s d:ℤ)+1)*d ≤ hi (core S) := by
  have hw := (h.line hs).width
  have hl := h.long
  have he : pen s d ≤ s := by unfold pen; split <;> omega
  have ht : (fringe S).card ≤ s := h.count hs
  have hh := h.size hs
  have hp := core_card S
  have hv : (pen s d:ℤ)+1 ≤ ((core S).card:ℤ)-1 := by omega
  have := mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg d)
  omega

theorem force_left (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (hs : S ∈ F)
    (hw : Gates n A I J K U g) :
    hi (core S)<lo I+((pen s d:ℤ)+1)*d ∨ lo J ≤ hi (core S) := by
  by_contra! hm
  obtain ⟨z,hz,hzJ⟩ := l.good.hits (mem_union_left _ (hf hs)) (mem_union_right _ hw.memJ) (h.ne hs)
  have hg := lo_le hzJ
  have hu := le_hi hzJ
  have hlI := l.atlas.line hw.memI
  have he := hw.upper
  have hx := h.line hs
  have hj := hw.left
  have hn := ends h hs
  have hzF : z ∈ fringe S := mem_sdiff.mpr ⟨hz,fun h => by have := le_hi h; omega⟩
  have hp : 0 ≤ ((pen s d:ℤ)+1)*d := by positivity
  let x := hi (core S)-((pen s d:ℤ)+1)*d
  have hl : x ∈ core S := by
    apply hx.fills (lo_mem hx.ne) (hi_mem hx.ne) (by dsimp [x]; omega) (by dsimp [x]; omega)
    rw [show x-lo (core S)=hi (core S)-lo (core S)-((pen s d:ℤ)+1)*d by dsimp [x]; ring]
    exact dvd_sub (hx.divides (lo_mem hx.ne) (hi_mem hx.ne)) (dvd_mul_left ..)
  apply cut l h hf hs hzF hw.memI _ hl _ (hi_mem hx.ne) _ (sub_add_cancel ..)
  all_goals rw [hlI.interval]; apply mem_Icc.mpr; try dsimp [x]
  all_goals omega

theorem force_right (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (hs : S ∈ F)
    (hw : Gates n A I J K U g) :
    hi U < lo (core S)+((pen s d:ℤ)+1)*d ∨ lo (core S) ≤ hi K := by
  by_contra! hm
  obtain ⟨z,hz,hzK⟩ := l.good.hits (mem_union_left _ (hf hs)) (mem_union_right _ hw.memK) (h.ne hs)
  have hg := lo_le hzK
  have hu := le_hi hzK
  have hlI := l.atlas.line hw.memU
  have he := hw.lower
  have hx := h.line hs
  have hj := hw.right
  have hn := ends h hs
  have hzF : z ∈ fringe S := mem_sdiff.mpr ⟨hz,fun h => by have := lo_le h; omega⟩
  have hp : 0 ≤ ((pen s d:ℤ)+1)*d := by positivity
  have hl : lo (core S)+((pen s d:ℤ)+1)*d ∈ core S :=
    hx.fills (lo_mem hx.ne) (hi_mem hx.ne) (by omega) hn (by simp)
  apply cut l h hf hs hzF hw.memU _ (lo_mem hx.ne) _ hl _ rfl
  all_goals rw [hlI.interval]; apply mem_Icc.mpr; omega

end ShortBound.Trestle
end
end Conjectures.Erdos272
