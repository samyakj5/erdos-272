module

public import Conjectures.Erdos272.AtollZones

/-! Keep an ordinary interval containing a near-core mark away from any long arm. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Atoll
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem after (hp : Line P d) (h₁ : lo P-d < z) (h₂ : z < hi P) :
    ∃ x ∈ P, z < x ∧ x ≤ z+d := by
  rcases lt_or_ge z (lo P) with hl|hl
  · exact ⟨_,lo_mem hp.ne,hl,by omega⟩
  obtain ⟨x,_,he,ht,hm,_⟩ := hp.crossing (lo_mem hp.ne) (hi_mem hp.ne) hl h₂
  exact ⟨_,hm,ht,by omega⟩

theorem before (hp : Line P d) (h₁ : z < hi P+d) (h₂ : lo P < z) :
    ∃ x ∈ P, x < z ∧ z ≤ x+d := by
  rcases lt_or_ge (hi P) z with hl|hl
  · exact ⟨_,hi_mem hp.ne,hl,by omega⟩
  obtain ⟨x,hx,he,ht,_⟩ := hp.crossing (lo_mem hp.ne) (hi_mem hp.ne)
    (show lo P ≤ z-1 by omega) (by omega)
  exact ⟨_,hx,by omega,by omega⟩

theorem stop_right (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (h₁ : lo (core S)-d < z)
    (h₂ : z+((s:ℤ)+1)*d ≤ hi (core S)) (hI : Q ∈ A) (hzI : z ∈ Q) :
    hi Q < z+((s:ℤ)+1)*d := by
  by_contra! hq
  rw [add_mul,one_mul] at h₂ hq
  have hp := h.step_pos
  have hu : 0 ≤ (s:ℤ)*d := by positivity
  have P := h.line hs
  have I := l.atlas.line hI
  obtain ⟨x,hx,hx',hx''⟩ := after P h₁ (by omega)
  have hy : x+(s:ℤ)*d ∈ core S :=
    P.fills hx (hi_mem P.ne) (by omega) (by omega) (by simp)
  exact avoid_width l h hf hs hz hI hzI hx
    (segment I hzI (hi_mem I.ne) hx'.le (by omega)) hy
    (segment I hzI (hi_mem I.ne) (by omega) (by omega)) rfl (.inl hx')

theorem stop_left (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (h₁ : z < hi (core S)+d)
    (h₂ : lo (core S)+((s:ℤ)+1)*d ≤ z) (hI : Q ∈ A) (hzI : z ∈ Q) :
    z < lo Q+((s:ℤ)+1)*d := by
  by_contra! hq
  rw [add_mul,one_mul] at h₂ hq
  have hp := h.step_pos
  have hu : 0 ≤ (s:ℤ)*d := by positivity
  have P := h.line hs
  have I := l.atlas.line hI
  obtain ⟨x,hx,hx',hx''⟩ := before P h₁ (by omega)
  have hy : x-(s:ℤ)*d ∈ core S :=
    ((P.mem_iff hx).mpr ⟨by omega,by have := le_hi hx; omega,⟨-(s:ℤ),by ring⟩⟩)
  exact avoid_width l h hf hs hz hI hzI hy
    (segment I (lo_mem I.ne) hzI (by omega) (by omega)) hx
    (segment I (lo_mem I.ne) hzI (by omega) hx'.le) (by omega) (.inr hx')

end ShortBound.Atoll

end
end Conjectures.Erdos272
