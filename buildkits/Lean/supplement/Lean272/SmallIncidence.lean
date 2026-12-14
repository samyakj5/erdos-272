module

public import Conjectures.Erdos272.ReduceSecond

/-! The singleton-intersection alternative of Lemma lg:witness when h > k.
The packing and avoider estimates also work on a subfamily, without any
assumption about smaller members outside it. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallIncidence
open Finset WorstPoint
open scoped Classical BigOperators

variable {n k : ℕ} {F G : Family} {c u : ℤ} {B Y D : Block}

/-- Deleting a common point leaves disjoint tails if no two rows share
more than one point. -/
theorem tails_disjoint (hc : Star G c)
    (hi : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → (S ∩ T).card ≤ 1) :
    Set.PairwiseDisjoint (G : Set Block) (fun S => S.erase c) := by
  intro S hs T ht hst
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hne, hxs⟩ := mem_erase.mp hx
  have hxt := (mem_erase.mp hy).2
  exact hne (card_le_one.mp (hi S hs T ht hst) x (mem_inter.mpr ⟨hxs, hxt⟩)
    c (mem_inter.mpr ⟨hc hs, hc ht⟩))

/-- Every avoider meets all the disjoint tails. -/
theorem card_le_avoider (w : Witness F n c B) (hsub : G ⊆ F)
    (hd : Set.PairwiseDisjoint (G : Set Block) (fun S => S.erase c))
    (hD : D ∈ avoids F c) : G.card ≤ D.card := by
  obtain ⟨hdf, hdc⟩ := mem_avoids.mp hD
  let hits : Block → Block := fun S => S.erase c ∩ D
  have hp : Set.PairwiseDisjoint (G : Set Block) hits := by
    intro S hs T ht hst
    exact (hd hs ht hst).mono inter_subset_left inter_subset_left
  have hhit (S : Block) (hs : S ∈ G) : 1 ≤ (hits S).card := by
    obtain ⟨x, hx, hxs⟩ := w.good.hits hdf (hsub hs) (w.good.ne w.many hdf)
    have hxc : x ≠ c := by
      intro h
      exact hdc (h ▸ hx)
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxc, hxs⟩, hx⟩⟩
  have hcover : G.biUnion hits ⊆ D := by
    intro x hx
    obtain ⟨S, _, hxS⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hxS).2
  calc
    G.card = ∑ _S ∈ G, 1 := by simp
    _ ≤ ∑ S ∈ G, (hits S).card := sum_le_sum hhit
    _ = (G.biUnion hits).card := (card_biUnion hp).symm
    _ ≤ D.card := card_le_card hcover

/-- Count the same tails on the board with the central point deleted. -/
theorem tail_packing (w : Witness F n c B) (hsub : G ⊆ F) (hc : Star G c)
    (hd : Set.PairwiseDisjoint (G : Set Block) (fun S => S.erase c))
    (hk : ∀ S ∈ G, k ≤ S.card) : G.card * (k - 1) ≤ n - 1 := by
  have hcover : G.biUnion (fun S => S.erase c) ⊆ (board n).erase c := by
    intro x hx
    obtain ⟨S, hs, hxS⟩ := mem_biUnion.mp hx
    obtain ⟨hne, hxs⟩ := mem_erase.mp hxS
    exact mem_erase.mpr ⟨hne, w.inside (hsub hs) hxs⟩
  have h := card_le_card hcover
  rw [card_biUnion hd, card_erase_of_mem w.point, card_board] at h
  calc
    G.card * (k - 1) = ∑ _S ∈ G, (k - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ S ∈ G, (S.erase c).card := by
      apply sum_le_sum
      intro S hs
      rw [card_erase_of_mem (hc hs)]
      exact Nat.sub_le_sub_right (hk S hs) 1
    _ ≤ n - 1 := h

/-- The strict inequality between the two genuine avoider minima forces
all rows of size k through c. The size-k row Y itself meets the avoider
B off c, so the denominator k-1 is positive. -/
theorem strict_second (w : Witness F n c B) (r : Second F c u Y)
    (hstrict : Y.card < B.card)
    (hi : ∀ S ∈ F.filter (fun E => E.card = Y.card),
      ∀ T ∈ F.filter (fun E => E.card = Y.card), S ≠ T → (S ∩ T).card = 1) :
    let L := F.filter (fun E => E.card = Y.card)
    Star L c ∧ Set.PairwiseDisjoint (L : Set Block) (fun S => S.erase c) ∧
      L.card ≤ min B.card ((n - 1) / (Y.card - 1)) := by
  let L := F.filter (fun E => E.card = Y.card)
  have hsub : L ⊆ F := filter_subset ..
  have hc : Star L c := by
    intro S hs
    by_contra h
    exact hstrict.not_ge ((w.lower S (mem_avoids.mpr ⟨hsub hs, h⟩)).trans
      (mem_filter.mp hs).2.le)
  have hd := tails_disjoint hc (fun S hs T ht hst => (hi S hs T ht hst).le)
  have hY := (mem_avoids.mp r.misses).1
  have hYL : Y ∈ L := mem_filter.mpr ⟨hY, rfl⟩
  obtain ⟨hB, hBc⟩ := mem_avoids.mp w.misses
  obtain ⟨x, hx, hxy⟩ := w.good.hits hB hY (w.good.ne w.many hB)
  have hxc : x ≠ c := fun e => hBc (e ▸ hx)
  have hpos : 0 < Y.card - 1 := by
    rw [← card_erase_of_mem (hc hYL)]
    exact card_pos.mpr ⟨x, mem_erase.mpr ⟨hxc, hxy⟩⟩
  exact ⟨hc, hd, le_min (card_le_avoider w hsub hd w.misses)
    ((Nat.le_div_iff_mul_le hpos).mpr
      (tail_packing w hsub hc hd (fun _ hs => (mem_filter.mp hs).2.ge)))⟩

end Conjectures.Erdos272.Middle.SmallIncidence
