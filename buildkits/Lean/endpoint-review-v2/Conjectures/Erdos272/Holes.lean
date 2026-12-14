module

public import Conjectures.Erdos272.PairBudget
public import Conjectures.Erdos272.Regular

/-! The missing endpoint cells of a family of intersecting ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace Holes

variable {a : ℤ} {J : Block}

/-- The actual intervals, with their common pivot. An empty collection is allowed. -/
structure Atlas (n : ℕ) (A : Family) (a : ℤ) : Prop where
  inside : Inside n A
  line : ∀ ⦃I⦄, I ∈ A → Line I 1
  centre : Star A a

theorem atlas_of (hf : Good F) (hb : Inside n F) (hs : A ⊆ F)
    (hl : ∀ I ∈ A, Line I 1) : ∃ a, Atlas n A a := by
  by_cases he : A.Nonempty
  · obtain ⟨a,ha⟩ := (hf.sub hs).anchor he hl
    exact ⟨a,hb.sub hs,fun _ => hl _,ha⟩
  exact ⟨0,hb.sub hs,fun _ => hl _,fun _ hi => (he ⟨_,hi⟩).elim⟩

def region (A : Family) : Block := A.biUnion id

@[simp] theorem mem_region : x ∈ region A ↔ ∃ I ∈ A, x ∈ I := mem_biUnion

theorem Atlas.sub (h : Atlas n A a) : region A ⊆ board n := by
  intro x hx
  obtain ⟨I,hi,hx⟩ := mem_region.mp hx
  exact h.inside hi hx

theorem segment (h : Line S 1) (hx : x ∈ S) (hy : y ∈ S)
    (hl : x ≤ z) (hr : z ≤ y) : z ∈ S := by
  rw [h.interval]
  exact mem_Icc.mpr ⟨(lo_le hx).trans hl,hr.trans (le_hi hy)⟩

theorem Atlas.between (h : Atlas n A a) (hx : x ∈ region A) (hy : y ∈ region A)
    (hl : x ≤ z) (hr : z ≤ y) : z ∈ region A := by
  obtain ⟨I,hi,hx⟩ := mem_region.mp hx
  obtain ⟨J,hj,hy⟩ := mem_region.mp hy
  rcases le_total z a with hz|hz
  · exact mem_region.mpr ⟨I,hi,segment (h.line hi) hx (h.centre hi) hl hz⟩
  exact mem_region.mpr ⟨J,hj,segment (h.line hj) (h.centre hj) hy hz hr⟩

def Blank (A : Family) (x y : ℤ) : Prop := ∀ I ∈ A, x ∈ I → y ∉ I

theorem Blank.swap (h : Blank A x y) : Blank A y x := fun I hi hy hx => h I hi hx hy

def holes (A : Family) : Pool :=
  (region A ×ˢ region A).filter fun p => p.1 ≤ p.2 ∧ Blank A p.1 p.2

theorem mem_holes : p ∈ holes A ↔ p.1 ∈ region A ∧ p.2 ∈ region A ∧
    p.1 ≤ p.2 ∧ Blank A p.1 p.2 := by
  simp only [holes,mem_filter,mem_product,and_assoc]

theorem Atlas.straddle (h : Atlas n A a) (hp : p ∈ holes A) : p.1 < a ∧ a < p.2 := by
  obtain ⟨hx,hy,hle,hb⟩ := mem_holes.mp hp
  obtain ⟨I,hi,hx⟩ := mem_region.mp hx
  obtain ⟨J,hj,hy⟩ := mem_region.mp hy
  exact ⟨lt_of_not_ge fun hh => hb J hj (segment (h.line hj) (h.centre hj) hy hh hle) hy,
    lt_of_not_ge fun hh => hb I hi hx (segment (h.line hi) hx (h.centre hi) hle hh)⟩

def pieces (J : Block) (a : ℤ) := (J.filter (· ≤ a)) ×ˢ (J.filter (a ≤ ·))

theorem pieces_size (J : Block) (a : ℤ) : 4*(pieces J a).card ≤ (J.card+1)^2 := by
  let L := J.filter (· ≤ a)
  let R := J.filter (a ≤ ·)
  have hu : L ∪ R ⊆ J := union_subset (filter_subset ..) (filter_subset ..)
  have hi : L ∩ R ⊆ {a} := by
    intro b hb
    obtain ⟨hl,hr⟩ := mem_inter.mp hb
    exact mem_singleton.mpr (le_antisymm (mem_filter.mp hl).2 (mem_filter.mp hr).2)
  have hi' := card_le_card hi
  rw [card_singleton] at hi'
  have hs : L.card + R.card ≤ J.card+1 := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hu) hi'
  rw [pieces,card_product]
  apply le_trans _ (Nat.pow_le_pow_left hs 2)
  change 4*(L.card*R.card) ≤ _
  zify
  nlinarith only [sq_nonneg ((L.card:ℤ)-R.card)]

theorem Atlas.cells (h : Atlas n A a) :
    4*(A.card + (holes A).card) ≤ ((region A).card + 1)^2 := by
  let f := fun I : Block => (lo I,hi I)
  have hc : (A.image f).card = A.card := by
    apply card_image_of_injOn
    intro S hs T ht he
    exact (h.line hs).ext (h.line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hd : Disjoint (A.image f) (holes A) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hp
    exact (mem_holes.mp hq).2.2.2 I hi (lo_mem (h.line hi).ne) (hi_mem (h.line hi).ne)
  have hs : (A.image f) ∪ holes A ⊆ pieces (region A) a := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨I,hi,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_region.mpr ⟨I,hi,lo_mem (h.line hi).ne⟩,
        lo_le (h.centre hi)⟩,mem_filter.mpr ⟨mem_region.mpr ⟨I,hi,hi_mem (h.line hi).ne⟩,
        le_hi (h.centre hi)⟩⟩
    obtain ⟨hx,hy,_⟩ := mem_holes.mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,(h.straddle hp).1.le⟩,
      mem_filter.mpr ⟨hy,(h.straddle hp).2.le⟩⟩
  rw [← hc,← card_union_of_disjoint hd]
  exact (Nat.mul_le_mul_left 4 (card_le_card hs)).trans (pieces_size ..)

def deficit (n : ℕ) (A : Family) := (n+1)^2 - 4*A.card

theorem Atlas.size (h : Atlas n A a) : (region A).card ≤ n :=
  (card_le_card h.sub).trans_eq (card_board n)

theorem Atlas.eq (h : Atlas n A a) : deficit n A + 4*A.card = (n+1)^2 := by
  have hi := h.cells.trans (Nat.pow_le_pow_left (Nat.add_le_add_right h.size 1) 2)
  unfold deficit
  omega

end Holes

end
end Conjectures.Erdos272
