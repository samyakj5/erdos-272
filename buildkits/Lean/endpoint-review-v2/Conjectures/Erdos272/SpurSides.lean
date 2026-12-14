module

public import Conjectures.Erdos272.SpurPacking

/-! When the visible segment is long, the cores split into two disjoint tails. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Spur
open Holes CloseRows
open scoped Classical
variable {n d s k t j g N M H Δ lo' hi' u : ℕ} {x y z a : ℤ} {A F G W : Family} {S T Z V U R : Block}

set_option maxHeartbeats 1400000
theorem coverage (h : Batch n k s d Z F) (hf : W ⊆ F) (hz : ∀ S ∈ W, z ∈ fringe S)
    (hF : ∀ S ∈ W, core S ⊆ U) (hg : SameGrid U d)
    (hV : V ⊆ U) (hR : ∀ y ∈ U, y ∉ V → y ∈ R)
    (hc : ∀ x ∈ V, ∀ y ∈ V, ∀ w ∈ U, x ≤ w → w ≤ y → w ∈ V)
    (hZ : ∀ S ∈ W, (core S ∩ V).card ≤ s+1) :
    W.card * length k s ≤ R.card := by
  by_cases hm : V.card ≤ s+1
  · refine claim h hf hz hm ?_
    intro S hs y hy
    exact mem_union.mpr (or_iff_not_imp_right.mpr (hR _ (hF _ hs hy)))
  have hv : V.Nonempty := card_pos.mp (by omega)
  let l := lo V
  let u := hi V
  have hcut (S : Block) (hs : S ∈ W) :
      hi (core S) < u ∨ l < lo (core S) :=
    fit h (hf hs) (hF _ hs) hg hV (by omega) (hZ _ hs)
  let L := W.filter fun S => hi (core S) < u
  let H := W.filter fun S => ¬hi (core S) < u
  have hl : L.card * length k s ≤ (R.filter (· ≤ u)).card := by
    by_cases he : L.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨T,hT,hmax⟩ := exists_max_image L (fun S => hi (core S)) he
    obtain ⟨hT,ht⟩ := mem_filter.mp hT
    have ht' : lo (core T) ≤ l := by
      by_contra! he
      have htv : core T ⊆ V :=
        fun y hy => hc _ (lo_mem hv) _ (hi_mem hv) y (hF _ hT hy)
          (he.le.trans (lo_le hy)) ((le_hi hy).trans ht.le)
      have := hZ _ hT
      rw [inter_eq_left.mpr htv] at this
      have := h.core_size (hf hT)
      omega
    have hL : L ⊆ W := filter_subset ..
    refine claim h (hL.trans hf) (fun S hs => hz S (hL hs)) (hZ _ hT) ?_
    intro S hs y hy
    by_cases he : y ∈ V
    · have hy' := fill h (hf hT) (hF _ hT) hg (hV he)
        (ht'.trans (lo_le he)) ((le_hi hy).trans (hmax _ hs))
      exact mem_union_right _ (mem_inter.mpr ⟨hy',he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hR y (hF _ (hL hs) hy) he,
      (le_hi hy).trans (mem_filter.mp hs).2.le⟩)
  have hr : H.card * length k s ≤ (R.filter fun y => ¬ y ≤ u).card := by
    by_cases he : H.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨T,hT,hmin⟩ := exists_min_image H (fun S => lo (core S)) he
    obtain ⟨hT,ht⟩ := mem_filter.mp hT
    have hH : H ⊆ W := filter_subset ..
    refine claim h (hH.trans hf) (fun S hs => hz S (hH hs)) (hZ _ hT) ?_
    intro S hs y hy
    by_cases he : y ∈ V
    · have hy' := fill h (hf hT) (hF _ hT) hg (hV he)
        ((hmin _ hs).trans (lo_le hy)) ((le_hi he).trans (le_of_not_gt ht))
      exact mem_union_right _ (mem_inter.mpr ⟨hy',he⟩)
    have hy' : l ≤ y := ((hcut S (hH hs)).resolve_left (mem_filter.mp hs).2).le.trans (lo_le hy)
    have hyu := hF _ (hH hs) hy
    exact mem_union_left _ (mem_filter.mpr ⟨hR _ hyu he,fun hh =>
      he (hc _ (lo_mem hv) _ (hi_mem hv) y hyu hy' hh)⟩)
  have hh : L.card + H.card = W.card := card_filter_add_card_filter_not ..
  rw [← hh,add_mul]
  exact (Nat.add_le_add hl hr).trans_eq (card_filter_add_card_filter_not ..)

end ShortBound.Spur
end
end Conjectures.Erdos272
