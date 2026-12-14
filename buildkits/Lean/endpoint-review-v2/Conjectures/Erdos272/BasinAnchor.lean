module

public import Conjectures.Erdos272.BasinLimit

/-! Visibility from an interval crossing the anchor forces a long arm to point strictly outward. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


structure Wide (A : Family) (a : ℤ) (s d : ℕ) : Prop where
  grow : ∃ J ∈ A, lo J+((s:ℤ)+1)*d ≤ a ∧ a+((s:ℤ)+1)*d ≤ hi J

theorem Wide.of_gap {r : ℕ} (h : Atlas n A a) (hg : Pine.Gap A r)
    (hr : (s+1)*d ≤ r) : Wide A a s d := by
  obtain ⟨I,hi,J,hj,hl,hr'⟩ := hg
  have hs : ((s:ℤ)+1)*d ≤ r := by exact_mod_cast hr
  have := lo_le (h.centre hi)
  have := le_hi (h.centre hi)
  exact ⟨J,hj,by omega,by omega⟩

theorem reaches_right (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hw : Wide A a s d)
    (hr : z ∈ region A) (h₁ : lo (core S)-d < z)
    (h₂ : z+((s:ℤ)+1)*d ≤ hi (core S)) :
    a < z ∧ a ≤ lo (core S) ∧ hi (region A) < z+((s:ℤ)+1)*d := by
  obtain ⟨I,hI,hIz⟩ := mem_region.mp hr
  obtain ⟨J,hJ,hL,hR⟩ := hw.grow
  have hZI : hi I < z+((s:ℤ)+1)*d := stop_right l h hf hs hz h₁ h₂ hI hIz
  have hA := le_hi (l.atlas.centre hI)
  have hu := lo_le (l.atlas.centre hI)
  have hp := h.step_pos
  have hv : 0 ≤ (s:ℤ)*d := by positivity
  have hB : d ≤ ((s:ℤ)+1)*d := by rw [add_mul,one_mul]; omega
  have hZ : a < z := by
    by_contra! he
    have h' := segment (l.atlas.line hJ) (lo_mem (l.atlas.line hJ).ne)
      (hi_mem (l.atlas.line hJ).ne) (z:=z) (by omega) (by omega)
    have := stop_right l h hf hs hz h₁ h₂ hJ h'
    omega
  refine ⟨hZ,?_,?_⟩
  · by_contra! he
    have hZ' : z < a+((s:ℤ)+1)*d := by
      by_contra! hZ'
      have := stop_left l h hf hs hz (by omega) (by omega) hI hIz
      omega
    have hK := h.line hs
    have hP := l.atlas.line hJ
    have hzJ := segment hP (lo_mem hP.ne) (hi_mem hP.ne) (z:=z) (by omega) (by omega)
    obtain ⟨x,hx,hx',hx''⟩ := before hK (by omega) he
    have hy : x+((s:ℤ)+1)*d ∈ core S :=
      hK.fills hx (hi_mem hK.ne) (by omega) (by omega) (by simp)
    exact slice l h hf hs hz hJ hzJ hx
      (segment hP (lo_mem hP.ne) (hi_mem hP.ne) (by omega) (by omega)) hy
      (segment hP (lo_mem hP.ne) (hi_mem hP.ne) (by omega) (by omega)) rfl
  obtain ⟨U,hU,hu⟩ := mem_region.mp (hi_mem (show (region A).Nonempty from ⟨_,hr⟩))
  have hzU := segment (l.atlas.line hU) (l.atlas.centre hU) hu hZ.le (le_hi hr)
  exact (le_hi hu).trans_lt (stop_right l h hf hs hz h₁ h₂ hU hzU)

theorem reaches_left (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hw : Wide A a s d)
    (hr : z ∈ region A) (h₁ : z < hi (core S)+d)
    (h₂ : lo (core S)+((s:ℤ)+1)*d ≤ z) :
    z < a ∧ hi (core S) ≤ a ∧ z < lo (region A)+((s:ℤ)+1)*d := by
  obtain ⟨I,hI,hIz⟩ := mem_region.mp hr
  obtain ⟨J,hJ,hL,hR⟩ := hw.grow
  have hZI := stop_left l h hf hs hz h₁ h₂ hI hIz
  have hA := lo_le (l.atlas.centre hI)
  have hu := le_hi (l.atlas.centre hI)
  have hp := h.step_pos
  have hv : 0 ≤ (s:ℤ)*d := by positivity
  have hB : d ≤ ((s:ℤ)+1)*d := by rw [add_mul,one_mul]; omega
  have hZ : z < a := by
    by_contra! he
    have h' := segment (l.atlas.line hJ) (lo_mem (l.atlas.line hJ).ne)
      (hi_mem (l.atlas.line hJ).ne) (z:=z) (by omega) (by omega)
    have := stop_left l h hf hs hz h₁ h₂ hJ h'
    omega
  refine ⟨hZ,?_,?_⟩
  · by_contra! he
    have hZ' : a < z+((s:ℤ)+1)*d := by
      by_contra! hZ'
      have := stop_right l h hf hs hz (by omega) (by omega) hI hIz
      omega
    have hK := h.line hs
    have hP := l.atlas.line hJ
    have hzJ := segment hP (lo_mem hP.ne) (hi_mem hP.ne) (z:=z) (by omega) (by omega)
    obtain ⟨x,hx,hx',hx''⟩ := after hK (by omega) he
    have hy : x-((s:ℤ)+1)*d ∈ core S :=
      (hK.mem_iff hx).mpr ⟨by omega,by have := le_hi hx; omega,⟨-((s:ℤ)+1),by ring⟩⟩
    exact slice l h hf hs hz hJ hzJ hy
      (segment hP (lo_mem hP.ne) (hi_mem hP.ne) (by omega) (by omega)) hx
      (segment hP (lo_mem hP.ne) (hi_mem hP.ne) (by omega) (by omega)) (by omega)
  obtain ⟨U,hU,hu⟩ := mem_region.mp (lo_mem (show (region A).Nonempty from ⟨_,hr⟩))
  have hzU := segment (l.atlas.line hU) hu (l.atlas.centre hU) (lo_le hr) hZ.le
  have := stop_left l h hf hs hz h₁ h₂ hU hzU
  have := lo_le hu
  omega

end ShortBound.Basin

end
end Conjectures.Erdos272
