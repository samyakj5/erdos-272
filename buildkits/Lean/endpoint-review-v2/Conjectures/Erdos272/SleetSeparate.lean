module

public import Conjectures.Erdos272.SleetJoint

/-! A large core degree forces every other column to mark its residue. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}

open Atoll (apart split split_sum)
variable {b g v : ℕ}

theorem force (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (here G core x) z).card ≤ v)
    (hw : ∀ x y, (touch (here G core x) (Z ∩ stripe n d y)).card ≤ b)
    (hs : S ∈ G) (ho : S ∉ column G d x) (hc : b+s*v < (here G core x).card) :
    ∃ z ∈ Z ∩ stripe n d x, z ∈ fringe S := by
  by_contra hq
  let E := (Z ∩ core S) ∪ fringe S
  have he : (touch (here G core x) E).card ≤ b+s*v := by
    let H := here G core x
    have ht : touch H E ⊆ touch H (Z ∩ stripe n d (lo (core S))) ∪ touch H (fringe S) := by
      intro T ht
      obtain ⟨ht,y,hy,hi⟩ := mem_filter.mp ht
      rcases mem_union.mp hy with hy|hy
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,y,mem_inter.mpr ⟨(mem_inter.mp hy).1,h.in_stripe (mem_column.mpr ⟨hs,by simp⟩) (mem_inter.mp hy).2⟩,hi⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,y,hy,hi⟩)
    exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add (hw _ _)
      ((touch_card (hv x) _).trans (Nat.mul_le_mul_right _ (h.count hs)))))
  have hh : here G core x ⊆ touch (here G core x) E := by
    intro T ht
    have ht' := (mem_filter.mp ht).1
    have htc := h.entry ht' (mem_filter.mp ht).2
    obtain ⟨y,hy,hy'⟩ := h.good.hits hs ht' (h.ne hs)
    refine mem_filter.mpr ⟨ht,y,?_⟩
    have hv' : y ∈ fringe T := by
      apply mem_sdiff.mpr
      refine ⟨hy',fun hc' => ?_⟩
      by_cases hi : y ∈ core S
      · exact ho (h.core_inter hs htc hi hc')
      have ha : y ∈ fringe S := mem_sdiff.mpr ⟨hy,hi⟩
      exact hq ⟨y,mem_inter.mpr ⟨h.labels hs ha,h.in_stripe htc hc'⟩,ha⟩
    refine ⟨?_,hv'⟩
    by_cases hi : y ∈ core S
    · exact mem_union_left _ (mem_inter.mpr ⟨h.labels ht' hv',hi⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hi⟩)
  exact hc.not_ge ((card_le_card hh).trans he)

theorem divide (h : Batch n k s d Z (atStep G s d))
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g)
    (hv : ∀ x z, (fans (here (atStep G s d) core x) z).card ≤ v)
    (hw : ∀ x y, (touch (here (atStep G s d) core x) (Z ∩ stripe n d y)).card ≤ b) :
    8*running (fun i => (atStep G i d).card) (s+1) ≤
      (2*s+4)^2*(b+s*v)+2*(s+1)^2*g ∨
    ∃ x, 8*running (fun i => (atStep (apart G d x) i d).card) (s+1) ≤
      (2*s+2)^2*b+2*(s+1)^2*g := by
  by_cases hc : ∀ x, (here (atStep G s d) core x).card ≤ b+s*v
  · left
    simpa using simultaneous (V:=∅) (j:=0) h hg hc
      (by simp [f]) (by simp) (by decide)
  right
  push Not at hc
  obtain ⟨x,hx⟩ := hc
  let H := atStep (apart G d x) s d
  have hs : H ⊆ atStep G s d := by rw [show H = _ from split G s d x]; exact sdiff_subset
  have hg' (z : ℤ) : (fans H z).card ≤ g :=
    (card_le_card (filter_subset_filter _ hs)).trans (hg z)
  have hn (S : Block) (hS : S ∈ H) : S ∉ column (atStep G s d) d x := by
    rw [show H = _ from split G s d x] at hS
    exact (mem_sdiff.mp hS).2
  have hc' (y : ℤ) : (here H core y).card ≤ b := by
    apply le_trans _ (hw y x)
    apply card_le_card
    intro S hS
    have hh := (mem_filter.mp hS).1
    obtain ⟨z,hz,hz'⟩ := force h hv hw (hs hh) (hn S hh) hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hh,(mem_filter.mp hS).2⟩,z,hz,hz'⟩
  have hj (S : Block) (hS : S ∈ H) :
      (fringe S \ stripe n d x).card + 1 ≤ f S := by
    obtain ⟨z,hz,hz'⟩ := force h hv hw (hs hS) (hn S hS) hx
    have ht : fringe S \ stripe n d x ⊆ (fringe S).erase z := by
      intro y hy
      obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun he => hno (he.symm ▸ (mem_inter.mp hz).2),hy⟩
    exact (Nat.add_le_add_right (card_le_card ht) 1).trans_eq (card_erase_add_one hz')
  have hno (S : Block) (hS : S ∈ H) (y : ℤ) (hy : y ∈ core S) : y ∉ stripe n d x := by
    intro hy'
    exact hn S hS (mem_column.mpr ⟨hs hS,across (mem_stripe.mp hy').2
      (mem_column.mp (h.entry (hs hS) hy)).2⟩)
  refine ⟨x,?_⟩
  have he := simultaneous (h.sub hs) hg' hc' hj hno (by decide)
  rw [show 2*s+4-2*1 = 2*s+2 by omega] at he
  exact he


end ShortBound.Sleet

end
end Conjectures.Erdos272
