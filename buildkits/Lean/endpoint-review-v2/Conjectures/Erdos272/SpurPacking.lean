module

public import Conjectures.Erdos272.Crest

/-! Pack cropped cores around a single visible segment. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Spur
open Holes CloseRows
open scoped Classical
variable {n d s k t j g N M H Δ lo' hi' u : ℕ} {x y z a : ℤ} {A F G W : Family} {S T Z V U R : Block}

theorem visible_solid (h : Atlas n A a) (hu : x ∈ board n) (hv : y ∈ board n)
    (hx : x ∉ away n A z) (hy : y ∉ away n A z)
    {w : ℤ} (hw : x ≤ w) (hw' : w ≤ y) : w ∉ away n A z := by
  intro hp
  have hs := (mem_away.mp hp).2
  rcases le_total w z with he|he
  · exact hx (mem_away.mpr ⟨hu,fun I hI hz hx' => hs I hI hz (segment (h.line hI) hx' hz hw he)⟩)
  exact hy (mem_away.mpr ⟨hv,fun I hI hz hy' => hs I hI hz (segment (h.line hI) hz hy' he hw')⟩)

theorem claim (h : Batch n k s d Z F) (hf : W ⊆ F)
    (hz : ∀ S ∈ W, z ∈ fringe S) (hc : V.card ≤ s+1)
    (hu : ∀ S ∈ W, core S ⊆ R ∪ V) :
    W.card * length k s ≤ R.card := by
  by_cases he : W.Nonempty
  · have hw : fans W z = W := filter_true_of_mem (fun _ hs => hz _ hs)
    have hwe : (fans W z).Nonempty := hw.symm ▸ he
    have ht := (h.full_fan hu hf hwe).trans (card_union_le ..)
    rw [hw] at ht
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

theorem fill (h : Batch n k s d Z F) (hs : S ∈ F)
    (hS : core S ⊆ U) (hg : SameGrid U d)
    (hx : x ∈ U) (h₁ : lo (core S) ≤ x) (h₂ : x ≤ hi (core S)) : x ∈ core S :=
  (h.line hs).fills (lo_mem (h.line hs).ne) (hi_mem (h.line hs).ne) h₁ h₂
    (hg (hS (lo_mem (h.line hs).ne)) hx)

theorem fit (h : Batch n k s d Z F) (hs : S ∈ F)
    (hS : core S ⊆ U) (hg : SameGrid U d)
    (hV : V ⊆ U) (hn : s+1 < V.card)
    (hZ : (core S ∩ V).card ≤ s+1) :
    hi (core S) < hi V ∨ lo V < lo (core S) := by
  by_contra! he
  have hv : V ⊆ core S :=
    fun _ hx => fill h hs hS hg (hV hx) (he.2.trans (lo_le hx)) ((le_hi hx).trans he.1)
  rw [inter_eq_right.mpr hv] at hZ
  omega

end ShortBound.Spur
end
end Conjectures.Erdos272
