module

public import Conjectures.Erdos272.ProbeFan
public import Conjectures.Erdos272.ReachLabel

/-! Repeated occurrences of one fringe point require longer uncovered tails. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Reach

open Holes CloseRows
variable {a : ℤ} {j Q i Δ v : ℕ} {Z : Block}

/-- An index j denotes at least j+1 appearances of a label in one column. -/
def extent (k s j : ℕ) := k-2*s-3+j*(k-3*s-2)

theorem repeated (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hm : j < (fans (column F d x) z).card) :
    z ∈ Holes.allowed n A (extent k s j*d) := by
  let W := fans (column F d x) z
  let R := stripe n d x ∩ away n A z
  let P := fun S => core S \ away n A z
  have hw : W.Nonempty := card_pos.mp (by exact Nat.zero_lt_of_lt hm)
  have hsub (S : Block) (hS : S ∈ W) : core S ⊆ R ∪ W.biUnion P := by
    intro y hy
    by_cases hh : y ∈ away n A z
    · exact mem_union_left _ (mem_inter.mpr ⟨h.in_stripe (mem_filter.mp hS).1 hy,hh⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨S,hS,mem_sdiff.mpr ⟨hy,hh⟩⟩)
  have hws : W ⊆ F := (filter_subset ..).trans (column_sub ..)
  have hw' : (fans W z).Nonempty := by
    obtain ⟨S,hs⟩ := hw
    exact ⟨S,mem_filter.mpr ⟨hs,(mem_filter.mp hs).2⟩⟩
  have hw₀ : fans W z = W := filter_true_of_mem (fun _ hs => (mem_filter.mp hs).2)
  have hh := h.full_fan hsub hws hw'
  rw [hw₀] at hh
  have hp (S : Block) (hs : S ∈ W) : (P S).card ≤ s+1 := by
    have hs' := hws hs
    have ht := hf hs'
    exact (outside_card l.good l.inside subset_union_right (fun _ hI => l.atlas.line hI)
      (mem_union_left A ht) (l.crooked ht) (core_longest (h.ne hs')) (h.line hs')
      (mem_filter.mp hs).2).trans (Nat.add_le_add_right (h.count hs') _)
  have hP : (W.biUnion P).card ≤ W.card*(s+1) := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using sum_le_sum hp
  have ht := hh.trans ((card_union_le ..).trans (Nat.add_le_add_left hP _))
  have hl := h.long
  have he : length k s = (s+1) + (k-3*s-2) := by unfold length; omega
  rw [he,mul_add] at ht
  have hm' : j+1 ≤ W.card := hm
  have h₁ := Nat.mul_le_mul_right (k-3*s-2) hm'
  rw [add_mul,one_mul] at h₁
  unfold length at he
  have h₂ : extent k s j ≤ R.card-2 ∨ extent k s j = 0 := by unfold extent; omega
  have h₃ : R.card*d ≤ (away n A z).card+2*d :=
    uncovered_tails ((stripe_grid n d x).sub inter_subset_left) h.step_pos
      inter_subset_right (fun _ hi => l.atlas.line hi)
  obtain ⟨S,hS⟩ := hw
  have hz : z ∈ S := (mem_sdiff.mp (mem_filter.mp hS).2).1
  refine mem_allowed.mpr ⟨h.inside (hws hS) hz,?_⟩
  rcases h₂ with h₂|h₂
  · have h₄ := Nat.mul_le_mul_right d h₂
    rw [Nat.sub_mul] at h₄
    omega
  simp [h₂]

end ShortBound.Reach
end
end Conjectures.Erdos272

