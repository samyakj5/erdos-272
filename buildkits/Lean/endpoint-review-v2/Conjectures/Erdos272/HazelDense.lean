module

public import Conjectures.Erdos272.HazelList

/-! When off-centre rows occupy at least two thirds, all pair intersections
there have step at most two. Two fixed points give a close fixed pair. -/
@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped Classical
namespace WorstPoint
variable {n : ℕ} {F : Family} {c : ℤ} {B : Block}

set_option maxHeartbeats 3200000 in
theorem Witness.dense_tiny (h : Witness F n c B) (hl : 2 < B.card)
    (hsz : 2*n ≤ 3*B.card) (hbad : szabo n < F.card)
    (ht : 1 < (tiny F).card) : (tiny F).card + (gaps F c).card ≤ n + 1 := by
  have hs : tiny F ⊆ tiny (through F c) := by
    intro S hS
    obtain ⟨hS,ht⟩ := mem_tiny.mp hS
    have hc : c ∈ S := by
      by_contra h'
      exact hl.not_ge ((h.lower _ (mem_avoids.mpr ⟨hS,h'⟩)).trans ht)
    exact mem_tiny.mpr ⟨mem_through.mpr ⟨hS,hc⟩,ht⟩
  have hh := (card_le_card hs).trans (tiny_count h.good h.inside (through_sub F c)
    (star_through F c))
  have hv : available F c n ⊆ board n := filter_subset ..
  obtain ⟨u,hu,v,hv',hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le ht hh)
  obtain ⟨x,hx,y,hy,hlt⟩ : ∃ x ∈ available F c n, ∃ y ∈ available F c n, x < y := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨u,hu,v,hv',h⟩
    exact ⟨v,hv',u,hu,h⟩
  have hg : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have hu {a : ℤ} (ha : a ∈ available F c n) : Star (gaps F c) a :=
    fun _ hs => (mem_available.mp ha).2 _ (mem_crooked.mp hs).1
  have hb : ∀ T ∈ gaps F c, ∀ z ∈ T, z ∈ board n \ available F c n ∨ Star (gaps F c) z := by
    intro T ht z hz
    by_cases ha : z ∈ available F c n
    · exact Or.inr (hu ha)
    · exact Or.inl (mem_sdiff.mpr ⟨h.inside (hg ht) hz,ha⟩)
  have hstar : ∃ z : ℤ, Star (gaps F c) z ∧ x < z ∧ z ≤ x+2 := by
    by_cases hle : y ≤ x+2
    · exact ⟨y,hu hy,hlt,hle⟩
    refine ⟨x+2,?_,by omega,le_rfl⟩
    intro S hs
    have hs' := (mem_crooked.mp hs).1
    have hx' := (mem_available.mp hx).2 S hs'
    have hy' := (mem_available.mp hy).2 S hs'
    obtain ⟨T,ht,hne⟩ := exists_mem_ne
      (show 2 ≤ (avoids F c).card by have := gap_many h.good h.inside h.point hbad; omega) S
    have hm := h.lower S hs'
    have hm' := h.lower T ht
    obtain ⟨hsf,hsc⟩ := mem_avoids.mp hs'
    obtain ⟨htf,htc⟩ := mem_avoids.mp ht
    have hv : S ∪ T ⊆ (board n).erase c := by
      intro a ha
      refine mem_erase.mpr ⟨?_,union_subset (h.inside hsf) (h.inside htf) ha⟩
      rintro rfl
      exact (mem_union.mp ha).elim hsc htc
    have hv' := card_le_card hv
    rw [card_erase_of_mem h.point,card_board] at hv'
    have he := card_union_add_card_inter S T
    obtain ⟨d,hd⟩ := h.good hsf htf hne.symm
    have h1 := hd.bounds (inter_subset_left.trans (h.inside hsf))
    have hp := hd.pos
    have hd2 : d ≤ 2 := by
      by_contra! hd'
      have := Nat.mul_le_mul_left ((S ∩ T).card-1) hd'
      have := mem_board.mp h.point
      omega
    have hu' := mem_inter.mpr (show x ∈ S ∧ x ∈ T from
      ⟨hx',(mem_available.mp hx).2 T ht⟩)
    have hv'' := mem_inter.mpr (show y ∈ S ∧ y ∈ T from
      ⟨hy',(mem_available.mp hy).2 T ht⟩)
    have ha := hd.next hu' hv'' hlt
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl
    · have ha' := hd.next ha hv'' (by omega)
      exact (mem_inter.mp (show x+2 ∈ S ∩ T by convert ha' using 1; omega)).1
    exact (mem_inter.mp (show x+2 ∈ S ∩ T by simpa using ha)).1
  obtain ⟨z,hz,hlz,hle⟩ := hstar
  have hi := PairRay.near_count (h.good.sub hg) (fun _ hs => (mem_crooked.mp hs).2)
    (hu hx) hz hlz hle hb
  rw [card_sdiff_of_subset hv,card_board] at hi
  have := (card_le_card hv).trans_eq (card_board n)
  omega

end WorstPoint
end
end Conjectures.Erdos272

