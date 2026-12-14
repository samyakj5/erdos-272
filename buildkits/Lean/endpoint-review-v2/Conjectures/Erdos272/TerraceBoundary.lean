module

public import Conjectures.Erdos272.TrestlePack

/-! The complementary steps of the boundary of a downward closed array. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Terrace
open Holes CloseRows
open scoped Classical
set_option maxHeartbeats 1500000
variable {n d e s k t p q i j N M Δ H u α β r x y z w : ℕ} {a : ℤ}
    {A F G : Family} {I J K S T Z V U P Q : Block}
    {f g : Block → ℕ} {b c : ℕ → ℕ}

def high (A : Family) (f g : Block → ℕ) (r x : ℕ) :=
  (A.filter (fun I => x+r ≤ f I)).sup fun I => g I+1-r

def miss (A : Family) (f g : Block → ℕ) (q r x : ℕ) := q-high A f g r x

theorem corner (hg : ∀ I ∈ A, g I < q+r) :
    miss A f g q r x+y < q ↔ ∃ I ∈ A, x+r ≤ f I ∧ y+r ≤ g I := by
  unfold miss
  have hq : high A f g r x ≤ q := by
    apply Finset.sup_le
    intro I hi
    have := hg I (mem_filter.mp hi).1
    omega
  have hm : q-high A f g r x+y < q ↔ y < high A f g r x := by omega
  rw [hm]
  constructor
  · intro hy
    by_contra! he
    apply (not_le.mpr hy)
    apply Finset.sup_le
    intro I hi
    have := he I (mem_filter.mp hi).1 (mem_filter.mp hi).2
    omega
  rintro ⟨I,hi,he,h₁⟩
  apply lt_of_lt_of_le _ (le_sup (f:=fun I => g I+1-r) (mem_filter.mpr ⟨hi,he⟩))
  omega

theorem miss_mono (A : Family) (f g : Block → ℕ) (q r : ℕ) :
    Monotone (miss A f g q r) := by
  intro x y h
  apply Nat.sub_le_sub_left
  apply Finset.sup_le
  intro I hi
  obtain ⟨hi,hI⟩ := mem_filter.mp hi
  exact le_sup (f:=fun I => g I+1-r) (mem_filter.mpr ⟨hi,by omega⟩)

structure Border (p q : ℕ) (b c : ℕ → ℕ) : Prop where
  left : Monotone b
  right : Monotone c
  lb : ∀ x, b x ≤ q
  rb : ∀ y, c y ≤ p
  link : ∀ x y, b x+y < q ↔ c y+x < p

theorem border (hf : ∀ I ∈ A, f I < p+r) (hg : ∀ I ∈ A, g I < q+r) :
    Border p q (miss A f g q r) (miss A g f p r) := by
  refine ⟨miss_mono ..,miss_mono ..,fun _ => Nat.sub_le ..,fun _ => Nat.sub_le ..,?_⟩
  intro x y
  rw [corner hg,corner hf]
  simp only [and_comm]

theorem Border.separate (h : Border p q b c) (x y : ℕ) :
    x+b x+y+c y+1 ≠ p+q := by
  have := h.link x y
  omega

theorem Border.step (h : Border p q b c) (hj : j < p+q) :
    (∃ y < q, y+c y=j) ∨ ∃ x < p, x+b x+j+1=p+q := by
  let X := fun x => p+q-1-(x+b x)
  let Y := fun y => y+c y
  let D := (range p).image X
  let E := (range q).image Y
  have hx : ∀ x < p, X x + x + b x + 1=p+q := by
    intro x h₁
    have := h.lb x
    unfold X
    omega
  have hd : D.card=p := by
    have ht : Set.InjOn X ↑(range p) := by
      intro x hm y hn he
      have := hx x (mem_range.mp hm)
      have := hx y (mem_range.mp hn)
      rcases le_total x y with h₁|h₁ <;> have := h.left h₁ <;> omega
    rw [show D=(range p).image X from rfl,card_image_of_injOn ht,card_range]
  have he : E.card=q := by
    have ht : Function.Injective Y := by
      intro x y he
      unfold Y at he
      rcases le_total x y with h₁|h₁ <;> have := h.right h₁ <;> omega
    rw [show E=(range q).image Y from rfl,card_image_of_injective _ ht,card_range]
  have hdis : Disjoint D E := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨x,h₁,h₂⟩ := mem_image.mp ht
    obtain ⟨y,h₃,h₄⟩ := mem_image.mp ht'
    have := hx x (mem_range.mp h₁)
    have := h.separate x y
    unfold Y at h₄
    omega
  have hs : D ∪ E ⊆ range (p+q) := by
    intro t ht
    apply mem_range.mpr
    rcases mem_union.mp ht with hu|hu
    · obtain ⟨x,h₁,h₂⟩ := mem_image.mp hu
      have := hx x (mem_range.mp h₁)
      omega
    obtain ⟨y,h₁,h₂⟩ := mem_image.mp hu
    have := h.rb y
    have := mem_range.mp h₁
    unfold Y at h₂
    omega
  have h' := eq_of_subset_of_card_le hs (by rw [card_union_of_disjoint hdis,hd,he,card_range])
  rcases mem_union.mp (h'.symm ▸ mem_range.mpr hj : j ∈ D ∪ E) with hi|hi
  · obtain ⟨x,h₁,h₂⟩ := mem_image.mp hi
    have := hx x (mem_range.mp h₁)
    exact .inr ⟨x,mem_range.mp h₁,by omega⟩
  obtain ⟨y,h₁,h₂⟩ := mem_image.mp hi
  exact .inl ⟨y,mem_range.mp h₁,h₂⟩
end ShortBound.Terrace
end
end Conjectures.Erdos272
