module

public import LeanNext.PrimePowerTrace

/-! Within each colour the divisors of a gap form a divisibility chain.
For a given exterior point only one crooked member can use any one chain.
Three colours suffice through gap 50, with special chains for 30 and 42. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleAntichain
open Finset PrimePowerTrace
open scoped Classical BigOperators
noncomputable section

variable {n g d e : ℕ} {F G O : Family} {x y : ℤ}

private def colour (g d : ℕ) : ℕ :=
  if g = 30 ∨ g = 42 then
    if d = 1 ∨ d = 2 ∨ d = 6 ∨ d = g then 0 else if 3 ∣ d then 1 else 2
  else if 2 ∣ g then
    if d ∣ 32 then 0 else if 9 ∣ d ∨ 25 ∣ d then 2 else 1
  else
    if 9 ∣ d then 2 else if 3 ∣ d ∨ (g = 35 ∧ d = 5) then 1 else 0

private theorem colour_lt (g d : ℕ) : colour g d < 3 := by
  unfold colour
  split_ifs <;> decide

private def row (g d : ℕ) : Bool :=
  if d ∣ g then
    (List.range 51).all fun e =>
      decide (e ∣ g → colour g d = colour g e → d ∣ e ∨ e ∣ d)
  else true

private def layer (g : ℕ) : Bool :=
  if g = 0 then true else (List.range 51).all (row g)

set_option maxHeartbeats 3000000 in
private theorem checked : (List.range 51).all layer = true := by decide +kernel

private theorem chain (hg : 0 < g) (small : g ≤ 50) (hd : d ∣ g) (he : e ∣ g)
    (eq : colour g d = colour g e) : d ∣ e ∨ e ∣ d := by
  have a := List.all_eq_true.mp checked g (List.mem_range.mpr (by omega))
  rw [layer, ite_eq_right hg.ne'] at a
  have ld := Nat.le_of_dvd hg hd
  have le := Nat.le_of_dvd hg he
  have b := List.all_eq_true.mp a d (List.mem_range.mpr (by omega))
  rw [row, ite_eq_left hd] at b
  have c := List.all_eq_true.mp b e (List.mem_range.mpr (by omega))
  exact of_decide_eq_true c he eq

private theorem oriented (hf : Good F) (hb : Inside n F) (hg : G ⊆ crooked F)
    (hx : Star G x) (hy : Star G y) (hxy : x < y) (small : (y-x).natAbs ≤ 50)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) :
    G.card ≤ 3 * (n - (O.biUnion id).card) := by
  have sub : O.biUnion id ⊆ board n := by
    intro z hz
    obtain ⟨Q, hq, zq⟩ := mem_biUnion.mp hz
    exact hb (ho hq) zq
  have incl : G ⊆ F := fun _ hs => (mem_crooked.mp (hg hs)).1
  let box := (board n \ O.biUnion id) ×ˢ range 3
  let picks (S : Block) : Finset (ℤ × ℕ) := box.filter fun v =>
    v.1 ∈ S ∧ ∃ d, leastJoin S x y d ∧ ¬ joins S x v.1 d ∧ colour (y-x).natAbs d = v.2
  have bound : G.card * 1 ≤ box.card := by
    refine count_pack picks (fun _ _ => filter_subset _ _) ?_ 1 ?_
    · intro S hs T ht v hS hT
      obtain ⟨zs, d, hd, ns, cd⟩ := (mem_filter.mp hS).2
      obtain ⟨zt, e, he, nt, ce⟩ := (mem_filter.mp hT).2
      have pos : 0 < (y-x).natAbs := by omega
      by_contra ne
      rcases chain pos small hd.1.dvd he.1.dvd (cd.trans ce.symm) with h | h
      · have l := intersection_step hxy he hd.1 h (hf (incl ht) (incl hs) (Ne.symm ne))
        exact nt ⟨T ∩ S, inter_subset_left, l, mem_inter.mpr ⟨hx ht, hx hs⟩,
          mem_inter.mpr ⟨zt, zs⟩⟩
      have l := intersection_step hxy hd he.1 h (hf (incl hs) (incl ht) ne)
      exact ns ⟨S ∩ T, inter_subset_left, l, mem_inter.mpr ⟨hx hs, hx ht⟩,
        mem_inter.mpr ⟨zs, zt⟩⟩
    intro S hs
    obtain ⟨z, hz⟩ := has_exterior (hx hs) (hy hs) (mem_crooked.mp (hg hs)).2
    have out := exterior_avoids hf (incl hs) hxy ho intervals hz
    obtain ⟨zs, d, hd, ns⟩ := mem_filter.mp hz
    have off : z ∉ O.biUnion id :=
      fun h => out (mem_insert.mpr (.inr (mem_insert.mpr (.inr h))))
    exact card_pos.mpr ⟨(z, colour (y-x).natAbs d), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hb (incl hs) zs, off⟩, mem_range.mpr (colour_lt _ _)⟩,
        zs, d, hd, ns, rfl⟩⟩
  simpa [box, card_sdiff_of_subset sub, card_board, Nat.mul_comm] using bound

theorem bound_three (hf : Good F) (hb : Inside n F) (hg : G ⊆ crooked F)
    (hx : Star G x) (hy : Star G y) (ne : x ≠ y) (small : (y-x).natAbs ≤ 50)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) :
    G.card ≤ 3 * (n - (O.biUnion id).card) := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact oriented hf hb hg hx hy h small ho intervals
  exact oriented hf hb hg hy hx h (by rw [← Int.natAbs_neg, neg_sub]; exact small)
    ho (fun Q hq => ⟨(intervals Q hq).1, (intervals Q hq).2.2, (intervals Q hq).2.1⟩)

theorem bound (hf : Good F) (hb : Inside n F) (hg : G ⊆ crooked F)
    (hx : Star G x) (hy : Star G y) (ne : x ≠ y) (small : (y-x).natAbs ≤ 50)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) :
    G.card ≤ 4 * (n - (O.biUnion id).card) :=
  (bound_three hf hb hg hx hy ne small ho intervals).trans
    (Nat.mul_le_mul_right _ (by decide))

end
end Conjectures.Erdos272.Middle.TripleAntichain
