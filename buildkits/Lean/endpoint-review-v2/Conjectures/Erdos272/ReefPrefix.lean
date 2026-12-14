module

public import Conjectures.Erdos272.LedgePair

/-! Select a prefix of the ordered core starts that absorbs its own intersections. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Reef
open Holes CloseRows Ledge
open scoped Classical
variable {n d e s k t q i j g b N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem select_prefix (h : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (hb : (V.card+toll d)*unit ≤ b) (hp : 0 < b) (hm : 2*b ≤ G.card*unit) :
    ∃ E ⊆ G, 2*b ≤ E.card*unit ∧ E.card*unit ≤ 3*b ∧
      ∀ S ∈ E, ∀ T ∈ G, lo (core T) ≤ lo (core S) → T ∈ E := by
  let f := fun S : Block => lo (core S)
  let C := fun S : Block => G.filter (fun T => f T ≤ f S)
  let D := G.filter fun S => 2*b ≤ (C S).card*unit
  have hn : D.Nonempty := by
    obtain ⟨S,hs,hmx⟩ := exists_max_image G f (card_pos.mp (by
      by_contra! hh; rw [show G.card=0 by omega,zero_mul] at hm; omega))
    have he : C S = G := filter_true_of_mem hmx
    exact ⟨S,mem_filter.mpr ⟨hs,by rwa [he]⟩⟩
  obtain ⟨S,hs,hmn⟩ := exists_min_image D f hn
  refine ⟨C S,filter_subset ..,(mem_filter.mp hs).2,?_,?_⟩
  · let L := G.filter (fun T => f T < f S)
    have hL : L.card*unit < 2*b := by
      by_contra! hbig
      obtain ⟨T,ht,htm⟩ := exists_max_image L f (card_pos.mp (by
        by_contra! hh; rw [show L.card=0 by omega,zero_mul] at hbig; omega))
      have hsub : L ⊆ C T := fun R hr => mem_filter.mpr ⟨(mem_filter.mp hr).1,htm _ hr⟩
      exact (mem_filter.mp ht).2.not_ge
        (hmn T (mem_filter.mpr ⟨(mem_filter.mp ht).1,hbig.trans
          (Nat.mul_le_mul_right unit (card_le_card hsub))⟩))
    let x := f S+2*d
    have ht : C S ⊆ L ∪ touchAt G d x := by
      intro T ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      rcases he.lt_or_eq with h₀|h₀
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,h₀⟩)
      have he : supports d (f T+2*d) T := h.front ht
      rw [h₀] at he
      exact mem_union_right _ (mem_filter.mpr ⟨ht,he⟩)
    have h₁ := Nat.mul_le_mul_right unit ((card_le_card ht).trans (card_union_le ..))
    have h₂ := (Nat.mul_le_mul_right unit (h.at_support hl hv x)).trans hb
    rw [add_mul] at h₁
    omega
  intro T ht W hw he
  exact mem_filter.mpr ⟨hw,he.trans (mem_filter.mp ht).2⟩

end ShortBound.Reef
end
end Conjectures.Erdos272
