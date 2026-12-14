module

public import Conjectures.Erdos272.CedarProbe

/-! After excluding the core residue, only two copies per label survive. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.Cedar
open CloseRows Holes Reach
variable {n d k s v Q i Δ : ℕ} {Z V : Block} {F G A : Family} {x z a : ℤ}

theorem fans_sub (hc : F ⊆ G) (z : ℤ) : fans F z ⊆ fans G z := by
  intro S hs
  exact mem_filter.mpr ⟨hc (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩

theorem discard (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v) (x : ℤ) :
    ∃ U ⊆ column G d x, (∀ z, (fans U z).card ≤ 2) ∧
      (column G d x).card ≤ (touch (column G d x) (Z ∩ stripe n d x)).card +
        (touch U (Z \ (Z ∩ stripe n d x))).card + s*v := by
  let H := column G d x
  let E := Z ∩ stripe n d x
  let V := H \ touch H E
  have hp : V ⊆ H := sdiff_subset
  have hs : V ⊆ G := hp.trans (column_sub ..)

  have hh : V.card + (touch H E).card = H.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have aux (U : Family) (hf : U ⊆ V) : U ⊆ touch U (Z \ E) := by
    intro T ht
    have hu := hs (hf ht)
    obtain ⟨z,hz⟩ := card_pos.mp (h.positive hu)
    refine mem_filter.mpr ⟨ht,z,mem_sdiff.mpr ⟨h.labels hu hz,?_⟩,hz⟩
    exact fun he => (mem_sdiff.mp (hf ht)).2 (mem_filter.mpr ⟨hp (hf ht),z,he,hz⟩)
  by_cases hn : V.Nonempty
  · obtain ⟨S,hu,hu'⟩ := exists_max_image V (fun S => lo (core S)) hn
    let W := fringe S
    have hw : W.card ≤ s := h.count (hs hu)
    have h₀ : (touch H W).card ≤ s*v :=
      (touch_card (hv x) W).trans (Nat.mul_le_mul_right v hw)
    let B := V \ touch H W
    have hb : B ⊆ V := sdiff_subset
    refine ⟨B,hb.trans hp,?_,?_⟩
    · intro z
      apply le_trans _ (Hit.pair_fan h (lo (core S)) z)
      apply card_le_card
      intro U ht
      obtain ⟨ht,hz⟩ := mem_filter.mp ht
      obtain ⟨hU,hq⟩ := mem_sdiff.mp ht
      have meet (P : Block) (hP : P ∈ V) (hr : fringe P ⊆ W) :
          ∃ y ∈ core P, y ∈ core U := by
        obtain ⟨y,hy,hy'⟩ := h.good.hits (hs hP) (hs hU) (h.ne (hs hP))
        have hyU : y ∈ core U := by
          by_contra he
          have hz : y ∈ fringe U := mem_sdiff.mpr ⟨hy',he⟩
          by_cases hP' : y ∈ core P
          · exact (mem_sdiff.mp hU).2 (mem_filter.mpr ⟨hp hU,y,mem_inter.mpr
              ⟨h.labels (hs hU) hz,h.in_stripe (hp hP) hP'⟩,hz⟩)
          exact hq (mem_filter.mpr ⟨hp hU,y,hr (mem_sdiff.mpr ⟨hy,hP'⟩),hz⟩)
        refine ⟨y,?_,hyU⟩
        by_contra he
        have hz : y ∈ fringe P := mem_sdiff.mpr ⟨hy,he⟩
        exact (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨hp hP,y,mem_inter.mpr
          ⟨h.labels (hs hP) hz,h.in_stripe (hp hU) hyU⟩,hz⟩)
      obtain ⟨y,hy,hy'⟩ := meet S hu Subset.rfl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hU,hz⟩,h.first (hs hU) (hs hu) hy' hy (hu' U hU)⟩
    have h₁ : V.card ≤ B.card+(touch H W).card := by
      apply count_union
      intro U hU
      exact (em (U ∈ touch H W)).symm.imp_left (fun hi => mem_sdiff.mpr ⟨hU,hi⟩)
    change H.card ≤ (touch H E).card+(touch B (Z \ E)).card + _
    have h₂ := card_le_card (aux B hb)
    omega
  refine ⟨V,hp,?_,?_⟩
  · intro z
    exact (card_le_card (show fans V z ⊆ V from filter_subset ..)).trans
      (by rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; omega)
  change H.card ≤ (touch H E).card + _ + _
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hh
  omega

theorem combine (h : F ⊆ G) (he : V ⊆ Z) (j : ℕ) :
    (multiplicity G V j).card + (multiplicity F (Z \ V) j).card ≤
    (multiplicity G Z j).card := by
  have hd : Disjoint (multiplicity G V j) (multiplicity F (Z \ V) j) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (mem_sdiff.mp (mem_filter.mp hz').1).2 (mem_filter.mp hz).1
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h₁|h₂
  · exact mem_filter.mpr ⟨he (mem_filter.mp h₁).1,(mem_filter.mp h₁).2⟩
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h₂).1).1,
    lt_of_lt_of_le (mem_filter.mp h₂).2 (card_le_card (fans_sub h z))⟩

end ShortBound.Cedar

end
end Conjectures.Erdos272
