module

public import Conjectures.Erdos272.LedgeFan

/-! A single palette of fringe labels for both core steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


variable {r : ℕ}
open Pine (Gap carries)
theorem sub (G : Family) (s d : ℕ) : duo G s d ⊆ G :=
  union_subset ((filter_subset ..).trans (filter_subset ..)) ((filter_subset ..).trans (filter_subset ..))

theorem build (l : Data n k A G a) (hs : 0 < s) (hl : 3*s+2 ≤ k) (hd : Lane d) :
    Run n k s d (duo G s d) := by
  have hp : 0 < d := by rcases hd with h|h <;> omega
  have hi : duo G s d ⊆ G ∪ A := (sub G s d).trans subset_union_left
  have he {S} (hS : S ∈ duo G s d) : pitch S=d ∨ pitch S=2*d := by
    rcases mem_union.mp hS with h|h
    · exact .inl (mem_filter.mp h).2
    exact .inr (mem_filter.mp h).2
  have hb {S} (hS : S ∈ duo G s d) :
      Batch n k s (pitch S) (Atoll.zone n k s (pitch S) A a) (atStep G s (pitch S)) :=
    Atoll.make l hl (by have := he hS; omega)
  have hm {S} (hS : S ∈ duo G s d) : S ∈ atStep G s (pitch S) := by
    rcases mem_union.mp hS with h|h <;> exact mem_filter.mpr ⟨(mem_filter.mp h).1,rfl⟩
  refine ⟨hd,l.good.sub hi,fun _ h => (hb h).ne (hm h),fun _ h => (hb h).line (hm h),
    fun _ h => he h,?_,fun _ h => l.big (sub G s d h),l.inside.sub hi,
    fun _ h => (hb h).positive (hm h),fun _ h => (hb h).count (hm h),
    fun _ h => (hb h).cropped (hm h)⟩
  exact fun _ h => (by omega : 4 ≤ 2*s+2).trans ((hb h).core_size (hm h))

theorem palette (l : Data n k A G a) (h : Run n k s d F) (hf : F ⊆ G)
    (hl : 3*s+2 ≤ k) (hh : Gap A r) (hr : (s+1)*(2*d) ≤ r) :
    ∃ V : Block, V.card + 2*r ≤ n ∧ ∀ S ∈ F, ∃ z ∈ V, z ∈ fringe S := by
  obtain ⟨I,hI,J,hJ,hlo,hhi⟩ := hh
  have hw₁ := (l.atlas.line hI).width
  have hw₂ := (l.atlas.line hJ).width
  refine ⟨I ∪ (board n \ J),?_,?_⟩
  · have h₀ := card_union_le I (board n \ J)
    have hh := card_sdiff_add_card_eq_card (l.atlas.inside hJ)
    rw [card_board] at hh
    omega
  intro S hs
  obtain ⟨x,hx,hx'⟩ := l.good.hits (mem_union_left A (hf hs)) (mem_union_right G hI) (h.ne hs)
  by_cases hxc : x ∈ core S
  case neg => exact ⟨x,mem_union_left _ hx',mem_sdiff.mpr ⟨hx,hxc⟩⟩
  obtain ⟨z,hz⟩ := card_pos.mp (h.low hs)
  have hh : ((s:ℤ)+1)*pitch S ≤ r := by
    exact_mod_cast (Nat.mul_le_mul_left (s+1) (by have := h.tracks hs; omega : pitch S ≤ 2*d)).trans hr
  have hb := h.side_batch hl (h.line hs).pos
  have hu := carries l hb ((filter_subset ..).trans hf) (mem_filter.mpr ⟨hs,rfl⟩) hJ hxc
    (by have := lo_le hx'; omega) (by have := le_hi hx'; omega) hz
  have hzb := h.inside hs (mem_sdiff.mp hz).1
  exact ⟨z,mem_union_right _ (mem_sdiff.mpr ⟨hzb,hu⟩),hz⟩

def volume (G : Family) (t d : ℕ) :=
  running (fun j => (atStep G j d).card) t

theorem sum_eq (G : Family) (t : ℕ) (hd : 0 < d) :
    running (fun j => (duo G j d).card) t = volume G t d + volume G t (2*d) := by
  unfold volume
  rw [running_eq,running_eq,running_eq,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro S hS ht
  have := (mem_filter.mp hS).2
  have := (mem_filter.mp ht).2
  omega

end ShortBound.Ledge

end
end Conjectures.Erdos272
