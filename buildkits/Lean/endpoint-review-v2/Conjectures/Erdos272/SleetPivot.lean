module

public import Conjectures.Erdos272.SleetSides
public import Conjectures.Erdos272.DescentHitFan

/-! Count all isolated fringes with one extremal core endpoint. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


variable {g : ℕ}

theorem pivot (h : Batch n k s d Z F) (hg : ∀ z, (fans F z).card ≤ g)
    (hp : ∀ S ∈ F, ∃ z ∈ V, z ∈ fringe S)
    (hm : ∀ S ∈ F, ∀ T ∈ F, ∀ y ∈ fringe S, y ∉ core T) :
    F.card ≤ V.card*2+s*g := by
  by_cases hn : F.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨S,hS,hmx⟩ := exists_max_image F (fun S => lo (core S)) hn
  let c := lo (core S)
  have hh : (here F core c).card ≤ V.card*2 := by
    have hu : here F core c ⊆ touch (here F core c) V := by
      intro T hT
      obtain ⟨z,hz,hz'⟩ := hp T (mem_filter.mp hT).1
      exact mem_filter.mpr ⟨hT,z,hz,hz'⟩
    refine (card_le_card hu).trans (touch_card (fun z => ?_) _)
    refine le_trans ?_ (Hit.pair_fan h c z)
    apply card_le_card
    intro T ht
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1,hz⟩,(mem_filter.mp ht).2⟩
  apply le_trans _ (Nat.add_le_add hh ((touch_card hg (fringe S)).trans
    (Nat.mul_le_mul_right _ (h.count hS))))
  apply count_union
  intro T ht
  obtain ⟨y,hy,hy'⟩ := h.good.hits hS ht (h.ne hS)
  by_cases hs : y ∈ core S
  · have hu : y ∈ core T := by
      by_contra he
      exact hm T ht S hS y (mem_sdiff.mpr ⟨hy',he⟩) hs
    exact .inl (mem_filter.mpr ⟨ht,h.first ht hS hu hs (hmx T ht)⟩)
  have hz : y ∈ fringe S := mem_sdiff.mpr ⟨hy,hs⟩
  exact .inr (mem_filter.mpr ⟨ht,y,hz,mem_sdiff.mpr ⟨hy',hm S hS T ht y hz⟩⟩)

end ShortBound.Sleet

end
end Conjectures.Erdos272
