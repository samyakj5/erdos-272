module

public import Conjectures.Erdos272.ReduceSecond

/-! The first step of Lemma lg:plane-price. The union of sufficiently
many pairwise singly intersecting lines is a full pencil. The two
pencil counts also apply before the degree reaches the line size. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PlaneUnion
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {r : ℕ} {L : Finset α} {p : α}

/-- Lines through a point. -/
def pencil (F : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  F.filter (fun T => p ∈ T)

/-- The part of the pencil off its center. -/
def spokes (F : Finset (Finset α)) (p : α) : Finset α :=
  (pencil F p).biUnion (fun T => T.erase p)

/-- Count intersections with a test set either by points or by lines. -/
theorem incidence_sum (F : Finset (Finset α)) (L : Finset α) :
    (∑ x ∈ L, (pencil F x).card) = ∑ T ∈ F, (L ∩ T).card := by
  calc
    _ = ∑ x ∈ L, ∑ T ∈ F, if x ∈ T then (1 : ℕ) else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun T _ => ?_)
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]

/-- The diagonal contributes the whole line, all other terms contribute one. -/
theorem line_degree_sum (hL : L ∈ F) (hr : 0 < r)
    (hsize : ∀ T ∈ F, T.card = r)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1) :
    (∑ x ∈ L, (pencil F x).card) = F.card + (r - 1) := by
  have hrest : (∑ T ∈ F.erase L, (L ∩ T).card) = (F.erase L).card := by
    calc
      _ = ∑ _T ∈ F.erase L, (1 : ℕ) := by
        refine sum_congr rfl (fun T hT => ?_)
        obtain ⟨hne, ht⟩ := mem_erase.mp hT
        exact hmeet L hL T ht hne.symm
      _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  rw [incidence_sum, ← sum_erase_add F _ hL, hrest, card_erase_of_mem hL,
    inter_self, hsize L hL]
  have hpos : 0 < F.card := card_pos.mpr ⟨L, hL⟩
  omega

/-- A large family forces a point of full degree on each of its lines. -/
theorem saturated_on_line (hL : L ∈ F) (hr : 0 < r)
    (hsize : ∀ T ∈ F, T.card = r)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1)
    (hdeg : ∀ x ∈ F.biUnion id, (pencil F x).card ≤ r)
    (hm : r * (r - 1) < F.card + (r - 1)) :
    ∃ x ∈ L, (pencil F x).card = r := by
  by_contra h
  have low (x : α) (hx : x ∈ L) : (pencil F x).card ≤ r - 1 := by
    have hb := hdeg x (mem_biUnion.mpr ⟨L, hL, hx⟩)
    have hn : (pencil F x).card ≠ r := fun he => h ⟨x, hx, he⟩
    omega
  have hsum := sum_le_sum low
  rw [line_degree_sum hL hr hsize hmeet, sum_const, smul_eq_mul, hsize L hL] at hsum
  exact (not_le_of_gt hm) hsum

/-- Removing the center leaves pairwise disjoint sets of size r−1. -/
theorem spokes_card (F : Finset (Finset α)) (p : α)
    (hsize : ∀ T ∈ F, T.card = r)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1) :
    (spokes F p).card = (pencil F p).card * (r - 1) := by
  calc
    _ = ∑ T ∈ pencil F p, (T.erase p).card := by
      unfold spokes
      apply card_biUnion
      intro S hS T hT hne
      obtain ⟨hs, hps⟩ := mem_filter.mp (show S ∈ pencil F p from hS)
      obtain ⟨ht, hpt⟩ := mem_filter.mp (show T ∈ pencil F p from hT)
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hn, hxs⟩ := mem_erase.mp hx
      exact hn (card_le_one.mp (hmeet S hs T ht hne).le x
        (mem_inter.mpr ⟨hxs, (mem_erase.mp hy).2⟩) p (mem_inter.mpr ⟨hps, hpt⟩))
    _ = ∑ _T ∈ pencil F p, (r - 1) := by
      refine sum_congr rfl (fun T hT => ?_)
      obtain ⟨ht, hp⟩ := mem_filter.mp hT
      rw [card_erase_of_mem hp, hsize T ht]
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- A line missing the center has one distinct point on each spoke. -/
theorem inter_spokes_card (hL : L ∈ F) (hp : p ∉ L)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1) :
    (L ∩ spokes F p).card = (pencil F p).card := by
  have he : L ∩ spokes F p = (pencil F p).biUnion (fun T => L ∩ T) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hl, hu⟩ := mem_inter.mp hx
      obtain ⟨T, ht, he⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨T, ht, mem_inter.mpr ⟨hl, (mem_erase.mp he).2⟩⟩
    · intro hx
      obtain ⟨T, ht, hi⟩ := mem_biUnion.mp hx
      obtain ⟨hl, hxt⟩ := mem_inter.mp hi
      have hn : x ≠ p := fun h => hp (h ▸ hl)
      exact mem_inter.mpr ⟨hl, mem_biUnion.mpr ⟨T, ht, mem_erase.mpr ⟨hn, hxt⟩⟩⟩
  rw [he]
  calc
    _ = ∑ T ∈ pencil F p, (L ∩ T).card := by
      apply card_biUnion
      intro S hS T hT hne
      obtain ⟨hs, hps⟩ := mem_filter.mp (show S ∈ pencil F p from hS)
      obtain ⟨ht, hpt⟩ := mem_filter.mp (show T ∈ pencil F p from hT)
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hl, hxs⟩ := mem_inter.mp hx
      have heq := card_le_one.mp (hmeet S hs T ht hne).le x
        (mem_inter.mpr ⟨hxs, (mem_inter.mp hy).2⟩) p (mem_inter.mpr ⟨hps, hpt⟩)
      exact hp (heq ▸ hl)
    _ = ∑ _T ∈ pencil F p, (1 : ℕ) := by
      refine sum_congr rfl (fun T hT => ?_)
      obtain ⟨ht, hpt⟩ := mem_filter.mp hT
      exact hmeet L hL T ht (fun h => hp (h.symm ▸ hpt))
    _ = _ := by rw [sum_const, smul_eq_mul, mul_one]

/-- A full pencil exhausts the union of the family. -/
theorem union_eq_pencil (hp : p ∈ F.biUnion id)
    (hsize : ∀ T ∈ F, T.card = r)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1)
    (hfull : (pencil F p).card = r) :
    F.biUnion id = insert p (spokes F p) := by
  ext x
  constructor
  · intro hx
    obtain ⟨T, ht, hxt⟩ := mem_biUnion.mp hx
    by_cases he : x = p
    · exact mem_insert.mpr (Or.inl he)
    apply mem_insert_of_mem
    by_cases hpt : p ∈ T
    · exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨ht, hpt⟩, mem_erase.mpr ⟨he, hxt⟩⟩
    have hc : (T ∩ spokes F p).card = T.card :=
      (inter_spokes_card ht hpt hmeet).trans (hfull.trans (hsize T ht).symm)
    have hsub : T ∩ spokes F p = T := eq_of_subset_of_card_le inter_subset_left hc.ge
    have hi : x ∈ T ∩ spokes F p := by rw [hsub]; exact hxt
    exact (mem_inter.mp hi).2
  · intro hx
    rcases mem_insert.mp hx with rfl | hu
    · exact hp
    obtain ⟨T, ht, hxT⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨T, (mem_filter.mp ht).1, (mem_erase.mp hxT).2⟩

/-- Uniform version of the union formula, with the point degree bounded
only on the actual union. -/
theorem card_union_of_many (hr : 0 < r)
    (hsize : ∀ T ∈ F, T.card = r)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1)
    (hdeg : ∀ x ∈ F.biUnion id, (pencil F x).card ≤ r)
    (hm : r * (r - 1) < F.card + (r - 1)) :
    (F.biUnion id).card = r * (r - 1) + 1 := by
  have hmul : r - 1 ≤ r * (r - 1) := by
    have h := Nat.mul_le_mul_right (r - 1) (show 1 ≤ r from hr)
    rw [one_mul] at h
    exact h
  obtain ⟨L, hL⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨x, hx, hf⟩ := saturated_on_line hL hr hsize hmeet hdeg hm
  have hu : x ∈ F.biUnion id := mem_biUnion.mpr ⟨L, hL, hx⟩
  have hn : x ∉ spokes F x := by
    intro h
    obtain ⟨T, _, he⟩ := mem_biUnion.mp h
    exact (mem_erase.mp he).1 rfl
  rw [union_eq_pencil hu hsize hmeet hf, card_insert_of_notMem hn,
    spokes_card F x hsize hmeet, hf]

/-- The union assertion of lg:plane-price, before any completion. -/
theorem card_union_eq_31 (hsize : ∀ T ∈ F, T.card = 6)
    (hmeet : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card = 1)
    (hdeg : ∀ x ∈ F.biUnion id, (F.filter (fun T => x ∈ T)).card ≤ 6)
    (hm : 26 ≤ F.card) :
    (F.biUnion id).card = 31 := by
  exact card_union_of_many (r := 6) (by decide) hsize hmeet hdeg (by omega)

end Conjectures.Erdos272.Middle.PlaneUnion
