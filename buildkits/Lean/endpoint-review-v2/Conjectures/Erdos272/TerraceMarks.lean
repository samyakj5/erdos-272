module

public import Conjectures.Erdos272.TerraceRate

/-! Extract the new palette for one or both core steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Terrace
open Holes CloseRows
open scoped Classical
set_option maxHeartbeats 1500000
variable {n d e s k t p q i j N M Δ H u α β r x y z w : ℕ} {a : ℤ}
    {A F G : Family} {I J K S T Z V U P Q : Block}
    {f g : Block → ℕ} {b c : ℕ → ℕ}

theorem palette (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hh : Frame n A ((s+1)*d) u) :
    ∃ V ⊆ Z, V.card*unit ≤ u*n ∧ ∀ S ∈ F, ∃ z ∈ V, z ∈ fringe S := by
  obtain ⟨I,hI,W,hw,he,hx⟩ := hh
  refine ⟨Z ∩ W,inter_subset_left,(Nat.mul_le_mul_right unit (card_le_card inter_subset_right)).trans hw,?_⟩
  intro S hs
  obtain ⟨x,hm,hn⟩ := l.good.hits (mem_union_left A (hf hs)) (mem_union_right G hI) (h.ne hs)
  by_cases hxc : x ∈ core S
  case neg =>
    have hz : x ∈ fringe S := mem_sdiff.mpr ⟨hm,hxc⟩
    exact ⟨x,mem_inter.mpr ⟨h.labels hs hz,he hn⟩,hz⟩
  obtain ⟨z,hz⟩ := card_pos.mp (h.positive hs)
  refine ⟨z,mem_inter.mpr ⟨h.labels hs hz,?_⟩,hz⟩
  by_contra hy
  obtain ⟨J,hJ,hzJ,hl,hr⟩ := hx z (h.inside hs (mem_sdiff.mp hz).1) hy
  push_cast at hl hr
  exact Pine.carries l h hf hs hJ hxc (hl.trans (lo_le hn))
    ((add_le_add_left (le_hi hn) _).trans hr) hz hzJ

open Ledge in
theorem pair_palette (l : Data n k A G a) (h : Run n k s d F) (hf : F ⊆ G)
    (hl : 3*s+2 ≤ k) (hh : Frame n A ((s+1)*(2*d)) u) :
    ∃ V : Block, V.card*unit ≤ u*n ∧ ∀ S ∈ F, ∃ z ∈ V, z ∈ fringe S := by
  obtain ⟨I,hI,W,hw,he,hx⟩ := hh
  refine ⟨W,hw,?_⟩
  intro S hs
  obtain ⟨x,hm,hn⟩ := l.good.hits (mem_union_left A (hf hs)) (mem_union_right G hI) (h.ne hs)
  by_cases hxc : x ∈ core S
  case neg => exact ⟨x,he hn,mem_sdiff.mpr ⟨hm,hxc⟩⟩
  obtain ⟨z,hz⟩ := card_pos.mp (h.low hs)
  refine ⟨z,?_,hz⟩
  by_contra hy
  obtain ⟨J,hJ,hzJ,hu,hr⟩ := hx z (h.inside hs (mem_sdiff.mp hz).1) hy
  have hh : ((s:ℤ)+1)*pitch S ≤ (((s+1)*(2*d):ℕ):ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left (s+1) (by have := h.tracks hs; omega : pitch S ≤ 2*d)
  have hb := h.side_batch hl (h.line hs).pos
  exact Pine.carries l hb ((filter_subset ..).trans hf) (mem_filter.mpr ⟨hs,rfl⟩) hJ hxc
    (by have := lo_le hn; omega) (by have := le_hi hn; omega) hz hzJ
end ShortBound.Terrace
end
end Conjectures.Erdos272
