module

public import Conjectures.Erdos272.ReserveGridZone

/-! Scaled lower and upper estimates on the blocked pool and its overlaps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {n i j k : ℕ} {c : ℤ}

theorem pair_low {P X : ℕ} (L : P*S.card ≤ X) (H : X ≤ P*(S.card+2)) :
    X^2 ≤ 2*P^2*(pairs S).card + 5*P*X := by
  have h1 := Nat.mul_le_mul_left X H
  have h2 := Nat.mul_le_mul_left (P*S.card) H
  have h3 := Nat.mul_le_mul_left P L
  have h4 := congrArg (fun z : ℕ => P^2*z) (pairs_card S)
  linarith only [h1,h2,h3,h4]

theorem pair_high {P X : ℕ} (L : P*S.card ≤ X) :
    2*P^2*(pairs S).card ≤ X^2 := by
  have h := Nat.mul_le_mul L L
  have h' := Nat.mul_le_mul_left (P^2)
    ((Nat.le_add_right (2*(pairs S).card) S.card).trans (pairs_card S).le)
  linarith only [h,h']

theorem zone_sum (ha : Allowed B) (hc : c ∈ board n) :
    (n-1)^2 * (∑ i ∈ B, (unit i)^2) ≤
      2*denom^2 * (∑ i ∈ B, (pairs (zone n c i)).card) +
      5*denom*(n-1) * (∑ i ∈ B, unit i) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨L,H⟩ := zone_bounds hc (choice_factor _ (ha.small hi))
  have h := pair_low L H
  rw [mul_pow,mul_comm ((unit i)^2)] at h
  rwa [mul_assoc (5*denom), mul_comm (n-1) (unit i)]

def double (n : ℕ) (c : ℤ) (B : Finset ℕ) : ℕ :=
  ∑ j ∈ B, ∑ i ∈ before B j, (pairs (leg n c i j)).card

theorem double_sum (ha : Allowed B) (hc : c ∈ board n) :
    2*denom^2 * double n c B ≤ (n-1)^2 * overlapMass B := by
  unfold double overlapMass
  simp only [mul_sum]
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  obtain ⟨hi,ij⟩ := mem_filter.mp hi
  have h := pair_high (ha.leg_bound hc hi hj (ne_of_lt ij))
  rwa [mul_pow, mul_comm ((unit (i*j))^2)] at h

theorem quota_sum (ha : Allowed B) (hc : c ∈ board n) :
    denom^2 * quota n c B ≤ (n-1)^2 * tripleMass B := by
  unfold quota tripleMass
  simp only [mul_sum]
  refine sum_le_sum fun k hk => sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  obtain ⟨hi,ij⟩ := mem_filter.mp hi
  obtain ⟨hj,jk⟩ := mem_filter.mp hj
  have h := Nat.mul_le_mul (ha.leg_bound hc hi hk (ne_of_lt (ij.trans jk)))
    (ha.leg_bound hc hj hk (ne_of_lt jk))
  linarith only [h]

theorem leg_pairs (n : ℕ) (c : ℤ) (i j : ℕ) :
    pairs (leg n c i j) = pairs (zone n c i) ∩ pairs (zone n c j) := by
  ext e
  simp only [mem_inter,mem_pairs,leg,zone,mem_filter]
  tauto

open scoped Classical

theorem zone_pool (hi : i ∈ B) :
    pairs (zone n c i) ⊆ blockPool n c B := by
  intro e he
  obtain ⟨hx,hy,lt⟩ := mem_pairs.mp he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hx,hy,lt⟩,
    blocked_iff.mpr ⟨i,hi,hx',hy'⟩⟩

theorem bonferroni (n : ℕ) (c : ℤ) (B : Finset ℕ) :
    ∑ i ∈ B, (pairs (zone n c i)).card ≤ (blockPool n c B).card + double n c B := by
  let A (j : ℕ) := (before B j).biUnion fun i => pairs (leg n c i j)
  let H (j : ℕ) := pairs (zone n c j) \ A j
  have sub : ∀ i ∈ B, H i ⊆ blockPool n c B := fun _ hi =>
    sdiff_subset.trans (zone_pool hi)
  have sep : ∀ i ∈ B, ∀ j, ∀ e ∈ H i, e ∈ H j → ¬ i < j := by
    intro i hi j e hi' hj' ij
    apply (mem_sdiff.mp hj').2
    apply mem_biUnion.mpr
    refine ⟨i,mem_filter.mpr ⟨hi,ij⟩,?_⟩
    rw [leg_pairs]
    exact mem_inter.mpr ⟨(mem_sdiff.mp hi').1,(mem_sdiff.mp hj').1⟩
  have hs : ∑ i ∈ B, (H i).card ≤ (blockPool n c B).card :=
    count_disjoint H sub (fun i hi j hj e hi' hj' =>
      le_antisymm (le_of_not_gt (sep j hj i e hj' hi')) (le_of_not_gt (sep i hi j e hi' hj')))
  apply le_trans _ (Nat.add_le_add_right hs _)
  unfold double
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  exact (card_le_card_sdiff_add_card (t := A j)).trans
    (Nat.add_le_add_left card_biUnion_le _)

end ReserveGrid

end
end Conjectures.Erdos272
