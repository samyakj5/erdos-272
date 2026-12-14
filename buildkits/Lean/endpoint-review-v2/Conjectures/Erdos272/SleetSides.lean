module

public import Conjectures.Erdos272.AtollSecure

/-! Once the exterior is short, each visible fringe point fixes the side occupied by its core. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Atoll

theorem reach (h : Batch n k s d Z F) (hs : S ∈ F) : lo (core S)+2*d ≤ hi (core S) := by
  have he := h.long
  have hs' : 0 < s := lt_of_lt_of_le (h.positive hs) (h.count hs)
  have hv := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ ((k-s-1:ℕ):ℤ) by omega) (Int.natCast_nonneg d)
  have := span h hs
  omega

theorem below (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hw : Atoll.Safe n k s d A a)
    (hr : z ∈ region A) (ha : a ≤ z) : hi (core S)<a+d := by
  obtain ⟨I,hI,hzI⟩ := mem_region.mp hr
  have ha' : a ∈ region A := mem_region.mpr ⟨I,hI,l.atlas.centre hI⟩
  rcases Atoll.far l h hf hs hz hw hr with he|he
  · have hv : (k-2*s-2)*d ≤ (rightPart n A a).card := by
      apply side_cost l h hf hs hz (right_solid l.atlas ha')
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      obtain ⟨hb,hno⟩ := mem_away.mp hy'
      have hl := lo_le hy
      have hp := h.step_pos
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,?_⟩,by omega⟩
      intro hi
      obtain ⟨J,hJ,hyJ⟩ := mem_region.mp hi
      exact hno J hJ (segment (l.atlas.line hJ) (l.atlas.centre hJ) hyJ ha (by omega)) hyJ
    have := sides n A a
    have := hw.2.2
    omega
  have hh := (Atoll.hidden l h hf hs hz).2 he
  by_contra! hn
  have he' := reach h hs
  have ht := hh (mem_Icc.mpr ⟨show lo (core S) ≤ hi (core S)-d by omega,le_rfl⟩)
  exact (mem_away.mp ht).2 I hI hzI
    (segment (l.atlas.line hI) (l.atlas.centre hI) hzI (by omega) (by omega))

theorem above (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hw : Atoll.Safe n k s d A a)
    (hr : z ∈ region A) (ha : z ≤ a) : a < lo (core S)+d := by
  obtain ⟨I,hI,hzI⟩ := mem_region.mp hr
  have ha' : a ∈ region A := mem_region.mpr ⟨I,hI,l.atlas.centre hI⟩
  rcases Atoll.far l h hf hs hz hw hr with he|he
  · have hh := (Atoll.hidden l h hf hs hz).1 he
    by_contra! hn
    have he' := reach h hs
    have ht := hh (mem_Icc.mpr ⟨le_rfl,show lo (core S)+d ≤ hi (core S) by omega⟩)
    exact (mem_away.mp ht).2 I hI hzI
      (segment (l.atlas.line hI) hzI (l.atlas.centre hI) (by omega) (by omega))
  have hv : (k-2*s-2)*d ≤ (leftPart n A a).card := by
    apply side_cost l h hf hs hz (left_solid l.atlas ha')
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨hb,hno⟩ := mem_away.mp hy'
    have hl := le_hi hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,?_⟩,by omega⟩
    intro hi
    obtain ⟨J,hJ,hyJ⟩ := mem_region.mp hi
    exact hno J hJ (segment (l.atlas.line hJ) hyJ (l.atlas.centre hJ) (by omega) ha) hyJ
  have := sides n A a
  have := hw.2.2
  omega

end ShortBound.Sleet

end
end Conjectures.Erdos272
