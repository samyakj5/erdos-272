module

public import Conjectures.Erdos272.BasinAnchor

/-! Every exception to the larger visibility threshold points into a single long exterior interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def rightPart (n : ℕ) (A : Family) (a : ℤ) := (exterior n A).filter (fun y => ¬y ≤ a)
def leftPart (n : ℕ) (A : Family) (a : ℤ) := (exterior n A).filter (· ≤ a)

theorem sides (n : ℕ) (A : Family) (a : ℤ) :
    (leftPart n A a).card + (rightPart n A a).card = (exterior n A).card :=
  card_filter_add_card_filter_not ..

theorem right_solid (ha : Atlas n A a) (hr : a ∈ region A) : Solid (rightPart n A a) := by
  intro y w z hy hw h₁ h₂
  obtain ⟨hy,hya⟩ := mem_filter.mp hy
  obtain ⟨hy,hY⟩ := mem_sdiff.mp hy
  have hb := (mem_sdiff.mp (mem_filter.mp hw).1).1
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨solid_board n hy hb h₁ h₂,
    fun hz => hY (ha.between hr hz (by omega) h₁)⟩,by omega⟩

theorem left_solid (ha : Atlas n A a) (hr : a ∈ region A) : Solid (leftPart n A a) := by
  intro y w z hy hw h₁ h₂
  obtain ⟨hw,hwa⟩ := mem_filter.mp hw
  obtain ⟨hw,hW⟩ := mem_sdiff.mp hw
  have hb := (mem_sdiff.mp (mem_filter.mp hy).1).1
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨solid_board n hb hw h₁ h₂,
    fun hz => hW (ha.between hz hr h₂ hwa)⟩,by omega⟩

theorem side_cost (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hc : Solid V)
    (hu : core S ∩ away n A z ⊆ V) :
    (k-2*s-2)*d ≤ V.card := by
  have h₀ : (core S \ away n A z).card ≤ s+1 :=
    (outside_card l.good l.inside subset_union_right (fun _ hI => l.atlas.line hI)
      (mem_union_left A (hf hs)) (l.crooked (hf hs)) (core_longest (h.ne hs))
      (h.line hs) hz).trans (Nat.add_le_add_right (h.count hs) _)
  have hi := card_sdiff_add_card_inter (core S) (away n A z)
  have hg : SameGrid (core S) d := fun _ _ => (h.line hs).divides
  have hw := count_residue hc (hg.sub inter_subset_left) hu h.step_pos
  have hf' : (fringe S).card ≤ s := h.count hs
  have hk := h.size hs
  have hq := core_card S
  have hl := h.long
  have hv := (Nat.mul_le_mul_right d
    (show k-2*s-2+1 ≤ (core S ∩ away n A z).card by omega)).trans hw
  rw [add_mul,one_mul] at hv
  omega

theorem orientation (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hw : Wide A a s d)
    (hk : 3*s+3 ≤ k) (hr : z ∈ region A) (h₁ : lo (core S)-d < z) (h₂ : z < hi (core S)+d) :
    ((k-2*s-2)*d ≤ (rightPart n A a).card ∧
      z ∈ Ioc (hi (region A)-((s:ℤ)+1)*d) (hi (region A))) ∨
    ((k-2*s-2)*d ≤ (leftPart n A a).card ∧
      z ∈ Ico (lo (region A)) (lo (region A)+((s:ℤ)+1)*d)) := by
  obtain ⟨I,hI,hzI⟩ := mem_region.mp hr
  have ha : a ∈ region A := mem_region.mpr ⟨I,hI,l.atlas.centre hI⟩
  have hspan := span h hs
  have hv := mul_le_mul_of_nonneg_right (show 2*((s:ℤ)+1) ≤ ((k-s-1:ℕ):ℤ) by omega)
    (Int.natCast_nonneg d)
  rw [mul_assoc] at hv
  by_cases hy : z+((s:ℤ)+1)*d ≤ hi (core S)
  · obtain ⟨hz',hp,hq⟩ := reaches_right l h hf hs hz hw hr h₁ hy
    left
    refine ⟨side_cost l h hf hs hz (right_solid l.atlas ha) ?_,mem_Ioc.mpr ⟨by omega,le_hi hr⟩⟩
    intro y hy
    obtain ⟨hy,hb⟩ := mem_inter.mp hy
    obtain ⟨hb,hh⟩ := mem_away.mp hb
    have hya := hp.trans (lo_le hy)
    have hzy : z < y := by
      by_contra! h'
      exact hh I hI hzI (segment (l.atlas.line hI) (l.atlas.centre hI) hzI hya h')
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,?_⟩,by omega⟩
    intro he
    obtain ⟨J,hJ,hyJ⟩ := mem_region.mp he
    exact hh J hJ (segment (l.atlas.line hJ) (l.atlas.centre hJ) hyJ hz'.le hzy.le) hyJ
  obtain ⟨hz',hp,hq⟩ := reaches_left l h hf hs hz hw hr h₂ (by omega)
  right
  refine ⟨side_cost l h hf hs hz (left_solid l.atlas ha) ?_,mem_Ico.mpr ⟨lo_le hr,hq⟩⟩
  intro y hy
  obtain ⟨hy,hb⟩ := mem_inter.mp hy
  obtain ⟨hb,hh⟩ := mem_away.mp hb
  have hya := (le_hi hy).trans hp
  have hyz : y < z := by
    by_contra! h'
    exact hh I hI hzI (segment (l.atlas.line hI) hzI (l.atlas.centre hI) h' hya)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,?_⟩,by omega⟩
  intro he
  obtain ⟨J,hJ,hyJ⟩ := mem_region.mp he
  exact hh J hJ (segment (l.atlas.line hJ) hyJ (l.atlas.centre hJ) hyz.le hz'.le) hyJ


theorem outside (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hw : Wide A a s d)
    (hk : 3*s+3 ≤ k) (hn : (away n A z).card < (k-s-2)*d) :
    ((k-2*s-2)*d ≤ (rightPart n A a).card ∧
      z ∈ Ioc (hi (region A)-((s:ℤ)+1)*d) (hi (region A))) ∨
    ((k-2*s-2)*d ≤ (leftPart n A a).card ∧
      z ∈ Ico (lo (region A)) (lo (region A)+((s:ℤ)+1)*d)) := by
  have hr : z ∈ region A := by
    by_contra hz'
    have ht : board n ⊆ away n A z :=
      fun _ hy => mem_away.mpr ⟨hy,fun I hI hzI _ => hz' (mem_region.mpr ⟨I,hI,hzI⟩)⟩
    have he := card_le_card ht
    rw [card_board] at he
    have hv := ((h.line hs).bounds ((core_sub S).trans (h.inside hs))).2.2
    have hf' : (fringe S).card ≤ s := h.count hs
    have := h.size hs
    have := core_card S
    have := Nat.mul_le_mul_right d (show k-s-2 ≤ (core S).card-1 by omega)
    omega
  obtain ⟨h₁,h₂⟩ := local_mark l h hf hs hz hn
  exact orientation l h hf hs hz hw hk hr h₁ h₂

end ShortBound.Basin

end
end Conjectures.Erdos272
