module

public import Conjectures.Erdos272.ThinLabels

/-! Two nested rectangles of missing interval endpoints. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace Holes
variable {a : ℤ} {L : ℕ}

private theorem Atlas.west (h : Atlas n A a) (hs : S ⊆ region A)
    (ha : ∀ x ∈ S, x ≤ a) (ht : ∀ x ∈ S, t ≤ (degreeSet A x).card) :
    ∃ T : Block, T.card ≤ t ∧ S.card*T.card = S.card*t ∧ S ×ˢ T ⊆ holes A := by
  by_cases hne : S.Nonempty
  case neg =>
    refine ⟨∅,?_,?_,?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp hne]
  let u := S.max' hne
  have hu : u ∈ S := S.max'_mem hne
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq (ht u hu)
  refine ⟨T,he.le,by rw [he],?_⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hy,hb⟩ := mem_filter.mp (hT hy)
  have hxu : x ≤ u := le_max' S x hx 
  have hxy : x ≤ y := by
    by_contra! hh
    have hv := h.straddle ((mem_holes (p:=(y,u))).mpr ⟨hy,hs hu,hh.le.trans hxu,hb.swap⟩)
    exact hv.2.not_ge (ha u hu)
  exact mem_holes.mpr ⟨hs hx,hy,hxy,fun I hi hX =>
    hb I hi (segment (h.line hi) hX (h.centre hi) hxu (ha u hu))⟩

private theorem Atlas.east (h : Atlas n A a) (hs : S ⊆ region A)
    (ha : ∀ x ∈ S, a ≤ x) (ht : ∀ x ∈ S, t ≤ (degreeSet A x).card) :
    ∃ T : Block, T.card ≤ t ∧ T.card*S.card = t*S.card ∧ T ×ˢ S ⊆ holes A := by
  by_cases hne : S.Nonempty
  case neg =>
    refine ⟨∅,?_,?_,?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp hne]
  let u := S.min' hne
  have hu : u ∈ S := S.min'_mem hne
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq (ht u hu)
  refine ⟨T,he.le,by rw [he],?_⟩
  rintro ⟨y,x⟩ hp
  obtain ⟨hy,hx⟩ := mem_product.mp hp
  obtain ⟨hy,hb⟩ := mem_filter.mp (hT hy)
  have hux : u ≤ x := min'_le S x hx
  have hyx : y ≤ x := by
    by_contra! hh
    have hv := h.straddle ((mem_holes (p:=(u,y))).mpr ⟨hs hu,hy,hux.trans hh.le,hb⟩)
    exact hv.1.not_ge (ha u hu)
  exact mem_holes.mpr ⟨hy,hs hx,hyx,fun I hi hY hX =>
    hb I hi (segment (h.line hi) (h.centre hi) hX (ha u hu) hux) hY⟩

theorem Atlas.rectangles (h : Atlas n A a) (hs : S ⊆ region A)
    (ht : ∀ x ∈ S, t ≤ (degreeSet A x).card) :
    S.card*t ≤ (holes A).card+t^2 ∧ 4*S.card*t ≤ 4*(holes A).card+S.card^2 := by
  let U := S.filter (· ≤ a)
  let V := S.filter (fun x => ¬x ≤ a)
  have hu : U ⊆ S := filter_subset ..
  have hv : V ⊆ S := filter_subset ..
  have he : U.card + V.card = S.card := card_filter_add_card_filter_not _
  obtain ⟨P,hp,ep,sp⟩ := h.west (hu.trans hs) (fun _ hx => (mem_filter.mp hx).2)
    (fun x hx => ht x (hu hx))
  obtain ⟨Q,hq,eq,sq'⟩ := h.east (hv.trans hs) (fun _ hx =>
    (lt_of_not_ge (mem_filter.mp hx).2).le) (fun x hx => ht x (hv hx))
  have hz := card_union_add_card_inter (U ×ˢ P) (Q ×ˢ V)
  have hw := card_le_card (union_subset sp sq')
  rw [product_inter_product,card_product,card_product,card_product,ep,eq] at hz
  have ht₁ : (U ∩ Q).card*(P ∩ V).card ≤ t*t :=
    Nat.mul_le_mul ((card_le_card inter_subset_right).trans hq)
      ((card_le_card inter_subset_left).trans hp)
  have ht₂ : (U ∩ Q).card*(P ∩ V).card ≤ U.card*V.card :=
    Nat.mul_le_mul (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have ht₃ : 4*U.card*V.card ≤ S.card^2 := by
    rw [← he]
    zify
    nlinarith only [sq_nonneg ((U.card : ℤ)-V.card)]
  constructor
  · nlinarith only [hz,hw,ht₁,congrArg (fun x => x*t) he]
  nlinarith only [hz,hw,ht₂,ht₃,congrArg (fun x => x*t) he]

end Holes

end
end Conjectures.Erdos272
