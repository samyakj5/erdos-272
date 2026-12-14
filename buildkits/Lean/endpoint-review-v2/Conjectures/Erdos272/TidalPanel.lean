module

public import Conjectures.Erdos272.TidalParity

/-! Account for triples obstructed on both grids. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


theorem project_inj (hx : keep b x) (hy : keep b y) (he : project b x = project b y) :
    x = y := hx.symm.trans ((congrArg (stretch b) he).trans hy)

theorem View.partial (v : View n H K b c) (hx : keep b x) (A : Family) :
    (slice n (A ∪ H) b x).card ≤ (exposed (half n) K (project b x)).card := by
  apply count_inj (fun p => (project b p.1,project b p.2))
  · intro p hp
    obtain ⟨he,hh⟩ := mem_inter.mp hp
    obtain ⟨hy,hz⟩ := mem_product.mp hh
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨project_mem v.flag hy hy',project_mem v.flag hz hz'⟩,?_⟩
    intro I hi hu hv hw
    exact (mem_filter.mp he).2 _ (mem_union_right A (v.lift I hi))
      (mem_image.mpr ⟨_,hu,hx⟩) (mem_image.mpr ⟨_,hv,hy'⟩) (mem_image.mpr ⟨_,hw,hz'⟩)
  intro p hp q hq he
  obtain ⟨hy,hz⟩ := mem_product.mp (mem_inter.mp hp).2
  obtain ⟨hy',hz'⟩ := mem_product.mp (mem_inter.mp hq).2
  exact Prod.ext (project_inj (mem_filter.mp hy).2 (mem_filter.mp hy').2 (congrArg Prod.fst he))
    (project_inj (mem_filter.mp hz).2 (mem_filter.mp hz').2 (congrArg Prod.snd he))

theorem View.fill (v : View n H K b c) (h : Atlas n A a) (hx : keep b x) :
    4*(exposed n (A ∪ H) x).card ≤
      3*(exposed n A x).card+4*(exposed (half n) K (project b x)).card+4*n := by
  let D := exposed n A x \ slice n A b x
  have hv : (exposed n (A ∪ H) x).card ≤ (slice n (A ∪ H) b x).card + D.card := by
    apply count_union
    intro p hp
    by_cases hh : p ∈ panel n b ×ˢ panel n b
    · exact .inl (mem_inter.mpr ⟨hp,hh⟩)
    obtain ⟨he,hu⟩ := mem_filter.mp hp
    exact .inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,fun _ hi => hu _ (mem_union_left H hi)⟩,
      fun hm => hh (mem_inter.mp hm).2⟩)
  have hc : D.card + (slice n A b x).card = (exposed n A x).card :=
    card_sdiff_add_card_eq_card inter_subset_left
  have := slice_cost h b x
  have := v.partial hx A
  omega

theorem View.sum_projection (v : View n H K b c) (h : D ⊆ panel n b) (f : ℤ → ℕ) :
    ∑ x ∈ D, f (project b x) ≤ ∑ x ∈ board (half n), f x := by
  have hh : Set.InjOn (project b) D := fun _ hx _ hy he =>
    project_inj (mem_filter.mp (h hx)).2 (mem_filter.mp (h hy)).2 he
  rw [← sum_image hh]
  apply sum_le_sum_of_subset
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact project_mem v.flag (mem_filter.mp (h hx)).1 (mem_filter.mp (h hx)).2

theorem panel_sum (h : Atlas n A a) (b : ℤ) (f : ℤ → ℕ) (hv : ∀ x ∈ region A, f x ≤ L)
    (hm : ∀ x, f x ≤ f (roundOut a b x)) :
    (∑ x ∈ region A, f x) ≤ 2*(∑ x ∈ region A ∩ panel n b, f x)+2*L := by
  let U := region A ∩ panel n b
  let D := region A \ U
  let V := D.filter (fun x => roundOut a b x ∈ region A)
  have hu : ∀ x ∈ D, ¬ keep b x := by
    intro x hx he
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact hh (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨h.sub hx,he⟩⟩)
  have hs : V.image (roundOut a b) ⊆ U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have he := (mem_filter.mp hy).2
    exact mem_inter.mpr ⟨he,mem_filter.mpr ⟨h.sub he,round_keep ..⟩⟩
  have hc : ∑ x ∈ V, f x ≤ ∑ x ∈ U, f x := by
    have hi : Set.InjOn (roundOut a b) V := fun x hx y hy he =>
      round_eq (hu x (mem_filter.mp hx).1) (hu y (mem_filter.mp hy).1) he
    refine (sum_le_sum (s:=V) (fun x _ => hm x)).trans ?_
    rw [← sum_image hi]
    exact sum_le_sum_of_subset hs
  have hj : (D \ V) ⊆ ({lo (region A),hi (region A)} : Block) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    have hx' := (mem_sdiff.mp hx).1
    have hne : (region A).Nonempty := ⟨x,hx'⟩
    simp only [mem_insert,mem_singleton]
    by_contra! hh
    apply he
    have := lo_le hx'
    have := le_hi hx'
    refine mem_filter.mpr ⟨hx,h.between (lo_mem hne) (hi_mem hne) ?_ ?_⟩ <;>
      unfold roundOut <;> split_ifs <;> omega
  have he := sum_le_sum (s:=D \ V) (fun x hx => hv x (mem_sdiff.mp (mem_sdiff.mp hx).1).1)
  rw [sum_const,smul_eq_mul] at he
  have he' : (D \ V).card ≤ 2 := (card_le_card hj).trans ((card_insert_le ..).trans (by simp))
  have he'' := he.trans (Nat.mul_le_mul_right L he')
  have h₁ : (∑ x ∈ D \ V, f x) + (∑ x ∈ V, f x) = ∑ x ∈ D, f x := sum_sdiff (filter_subset ..)
  have h₂ : (∑ x ∈ D, f x) + (∑ x ∈ U, f x) = ∑ x ∈ region A, f x := sum_sdiff inter_subset_left
  change (∑ x ∈ region A, f x) ≤ 2*(∑ x ∈ U, f x)+2*L
  omega

end Tidal


end
end Conjectures.Erdos272
