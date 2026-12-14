module

public import Conjectures.Erdos272.Triples

/-! The progression neighbourhoods that are themselves progressions form disjoint classes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

def neighbours (S : Block) (x y : ℤ) : Block := S.filter (Spans S x y)
def regularAt (S : Block) (x : ℤ) : Block :=
  (S.erase x).filter fun y => AP (neighbours S x y)
def exceptionalAt (S : Block) (x : ℤ) : Block :=
  (S.erase x).filter fun y => ¬ AP (neighbours S x y)
def sameClass (S : Block) (x y : ℤ) : Block := regularAt S x ∩ neighbours S x y

theorem regularAt_card (hx : x ∈ S) :
    (regularAt S x).card + (exceptionalAt S x).card + 1 = S.card := by
  unfold regularAt exceptionalAt
  rw [card_filter_add_card_filter_not,card_erase_add_one hx]

theorem regularAt_sub : regularAt S x ⊆ S :=
  (filter_subset ..).trans (erase_subset ..)

theorem regularAt_ap (hy : y ∈ regularAt S x) : AP (neighbours S x y) :=
  (mem_filter.mp hy).2

theorem mem_neighbours : z ∈ neighbours S x y ↔ z ∈ S ∧ Spans S x y z := mem_filter

theorem neighbours_closed (hy : y ∈ regularAt S x) (hz : z ∈ neighbours S x y) :
    neighbours S x y ⊆ neighbours S x z := by
  intro w hw
  obtain ⟨_,T,ht,hap,hx,hy',_⟩ := mem_neighbours.mp hz
  exact mem_neighbours.mpr ⟨(mem_neighbours.mp hw).1,neighbours S x y,filter_subset ..,
    regularAt_ap hy,mem_neighbours.mpr ⟨ht hx,T,ht,hap,hx,hy',hx⟩,
    hz,hw⟩

theorem neighbours_eq (hy : y ∈ regularAt S x) (hz : z ∈ sameClass S x y) :
    neighbours S x z = neighbours S x y := by
  obtain ⟨hg,hz'⟩ := mem_inter.mp hz
  apply Subset.antisymm _ (neighbours_closed hy hz')
  exact neighbours_closed hg (mem_neighbours.mpr
    ⟨regularAt_sub hy,(mem_neighbours.mp hz').2.flip⟩)

theorem sameClass_sub : sameClass S x y ⊆ regularAt S x := inter_subset_left

theorem row_count (ha : B ⊆ S) (hd : ∀ y ∈ B,
    b ≤ (S \ neighbours S x y).card) :
    B.card * b ≤ (rowTriples S x).card := by
  apply count_pack (fun y => (S \ neighbours S x y).image (Prod.mk y))
  · intro y hy p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hz,he⟩ := mem_sdiff.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hy,hz⟩,fun h => he (mem_neighbours.mpr ⟨hz,h⟩)⟩
  · intro a _ b _ p h h'
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    obtain ⟨w,_,hw⟩ := mem_image.mp h'
    exact (congrArg Prod.fst hw).symm
  · intro y hy
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact hd y hy

theorem outside_neighbours (hx : x ∈ S) (hy : y ∈ regularAt S x) :
    (fringe S).card ≤ (S \ neighbours S x y).card := by
  have hn : neighbours S x y ⊆ S := filter_subset ..
  have hm := (core_longest ⟨_,hx⟩).longest hn (regularAt_ap hy)
  have := core_card S
  rw [card_sdiff_of_subset hn]
  omega

theorem row_cross (hs : B ⊆ S) (hd : ∀ y ∈ B, ∀ z ∈ C, ¬ Spans S x y z)
    (hd' : C ⊆ S) (hbc : Disjoint B C) :
    2 * B.card * C.card ≤ (rowTriples S x).card := by
  have du : Disjoint (B ×ˢ C) (C ×ˢ B) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp hbc (mem_product.mp hp).1 (mem_product.mp hq).1
  have h : (B ×ˢ C) ∪ (C ×ˢ B) ⊆ rowTriples S x := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨a,b⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs a,hd' b⟩,hd _ a _ b⟩
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hd' a,hs b⟩,fun H => hd _ b _ a H.flip⟩
  apply le_trans _ (card_le_card h)
  rw [card_union_of_disjoint du,card_product,card_product]
  exact le_of_eq (by ring)

theorem class_gives (hy : y ∈ regularAt S x) :
    2 * (sameClass S x y).card * (S \ neighbours S x y).card ≤ (rowTriples S x).card := by
  apply row_cross (sameClass_sub.trans regularAt_sub) _ sdiff_subset
  · exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 (mem_inter.mp hp).2
  intro z hz w hw h
  apply (mem_sdiff.mp hw).2
  rw [← neighbours_eq hy hz]
  exact mem_neighbours.mpr ⟨(mem_sdiff.mp hw).1,h⟩

theorem elsewhere :
    (regularAt S x).card ≤ (sameClass S x y).card + (S \ neighbours S x y).card := by
  apply count_union
  intro z hz
  by_cases h : z ∈ neighbours S x y
  · exact .inl (mem_inter.mpr ⟨hz,h⟩)
  exact .inr (mem_sdiff.mpr ⟨regularAt_sub hz,h⟩)

theorem classes_bound (hx : x ∈ S) (hb : b ≤ (fringe S).card) :
    2 * b * (regularAt S x).card ≤ (rowTriples S x).card + 2 * b^2 := by
  let g := (regularAt S x).card
  by_cases hg : g ≤ 2*b
  · have he := row_count (B := regularAt S x) regularAt_sub
      (fun _ hy => hb.trans (outside_neighbours hx hy))
    nlinarith only [he,Nat.mul_le_mul_left b hg]
  by_cases hl : ∃ y ∈ regularAt S x, b ≤ (sameClass S x y).card
  · obtain ⟨y,hy,hl⟩ := hl
    have hu := hb.trans (outside_neighbours hx hy)
    have hc := class_gives hy
    have h := elsewhere (S:=S) (x:=x) (y:=y)
    have hp : (b:ℤ) ≤ (sameClass S x y).card := by exact_mod_cast hl
    have hq : (b:ℤ) ≤ (S \ neighbours S x y).card := by exact_mod_cast hu
    zify at h hc ⊢
    nlinarith only [hc,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg b),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  push Not at hl
  have he := row_count (B := regularAt S x) (b := g-b) (x:=x) regularAt_sub
    (fun y hy => by
      have h := elsewhere (S:=S) (x:=x) (y:=y)
      have := hl y hy
      dsimp [g]
      omega)
  change 2*b*g ≤ _
  change g * _ ≤ _ at he
  have hm := Nat.mul_le_mul_right (g-b) (le_of_not_ge hg)
  have hs : g-b+b=g := by omega
  nlinarith only [he,hm,congrArg (fun x : ℕ => x * b) hs]

theorem row_weight (hx : x ∈ S) (hk : k ≤ S.card) (hb : b ≤ (fringe S).card)
    (ht : b ≤ t) :
    2 * b * k ≤ (rowTriples S x).card + 2 * b * (b+1) + 2 * t * (exceptionalAt S x).card := by
  have h := regularAt_card hx
  have he := classes_bound hx hb
  nlinarith only [he,Nat.mul_le_mul_left b (hk.trans h.ge),Nat.mul_le_mul_right
    (exceptionalAt S x).card ht]

end
end Conjectures.Erdos272
