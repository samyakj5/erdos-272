module

public import Conjectures.Erdos272.PairRayIntervals
public import Conjectures.Erdos272.Pay

/-! A regular avoider at the two-thirds threshold forces all avoider intersections to be intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay

variable {n : ℕ} {c : ℤ} {I : Block} {F : Family}

theorem large_interval (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hmin : ∀ S ∈ avoids F c, 2*n ≤ 3*S.card)
    (hi : I ∈ avoids (regular F) c) : F.card ≤ szabo n := by
  obtain ⟨hir,hic⟩ := mem_avoids.mp hi
  obtain ⟨hif,⟨e,he⟩,hicard⟩ := mem_regular.mp hir
  have hi' : I ∈ avoids F c := mem_avoids.mpr ⟨hif,hic⟩
  have his := hmin I hi'
  have ei : e = 1 := by
    have := he.bounds (hb hif)
    have := he.pos
    by_contra h
    have := Nat.mul_le_mul_left (I.card-1) (show 2 ≤ e by omega)
    omega
  subst e
  have cap : ∀ S ∈ avoids F c, S.card + I.card + 1 ≤ n + (S ∩ I).card := by
    intro S hs
    obtain ⟨hs,hsc⟩ := mem_avoids.mp hs
    have hu : S ∪ I ⊆ (board n).erase c := by
      intro x hx
      refine mem_erase.mpr ⟨?_,union_subset (hb hs) (hb hif) hx⟩
      rintro rfl
      exact (mem_union.mp hx).elim hsc hic
    have hv := card_le_card hu
    rw [card_erase_of_mem hc,card_board] at hv
    have := mem_board.mp hc
    have := card_union_add_card_inter S I
    omega
  have trace : ∀ S ∈ avoids F c, Line (S ∩ I) 1 := by
    intro S hs
    by_cases h : S = I
    · simpa [h] using he
    obtain ⟨d,L⟩ := hf (avoids_sub F c hs) hif h
    have hc' := cap S hs
    have hs' := hmin S hs
    have hw := he.width_ge ((mem_inter.mp (lo_mem L.ne)).2) ((mem_inter.mp (hi_mem L.ne)).2)
    rw [L.width] at hw
    simp only [Nat.cast_one,mul_one] at hw
    have hd : d = 1 := by
      have := L.pos
      by_contra h'
      have := Int.mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ d by omega)
        (show 0 ≤ ((S ∩ I).card : ℤ) - 1 by omega)
      omega
    exact hd ▸ L
  have overlap : ∀ S ∈ avoids F c, ∀ T ∈ avoids F c, 2 ≤ ((S ∩ I) ∩ (T ∩ I)).card := by
    intro S hs T ht
    have hv := card_le_card (show (S ∩ I) ∪ (T ∩ I) ⊆ I from
      union_subset inter_subset_right inter_subset_right)
    have := card_union_add_card_inter (S ∩ I) (T ∩ I)
    have := cap S hs
    have := cap T ht
    have := hmin S hs
    have := hmin T ht
    omega
  obtain ⟨S,hs,hgreat⟩ :=
    exists_max_image (avoids F c) (fun T => lo (T ∩ I)) ⟨I,hi'⟩
  apply interval_avoiders (p := lo (S ∩ I)) hf hb hc
  · intro T ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((S ∩ I) ∩ (T ∩ I)).card from
      Nat.lt_of_lt_of_le (by decide) (overlap S hs T ht))
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    apply inter_subset_left (s₂ := I)
    rw [(trace T ht).interval]
    exact mem_Icc.mpr ⟨hgreat T ht,(lo_le xa).trans (le_hi xb)⟩
  · intro A ha B hb' hne
    obtain ⟨d,L⟩ := hf (avoids_sub F c ha) (avoids_sub F c hb') hne
    have hm := overlap A ha B hb'
    have L' : Line ((A ∩ I) ∩ (B ∩ I)) 1 :=
      (trace A ha).inter (trace B hb') (card_pos.mp (by omega))
    have hd : d = 1 := Nat.eq_one_of_dvd_one (L.dvd_of_subset L' (by
      intro x hx
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_inter.mp xa).1,(mem_inter.mp xb).1⟩) hm)
    exact hd ▸ L

end PairRay
end
end Conjectures.Erdos272
