module

public import Conjectures.Erdos272.ReduceMomentHidden

/-! Control the squared degree term after subtracting hidden pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

theorem deg_inside (A : Family) (x : ℤ) : deg A x ≤ (region A).card :=
  card_filter_le ..

theorem degree_inside (A : Family) :
    ∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2 ≤
       (region A).card^3*(graph A).card + (region A).card*(graph A).card^2 := by
  let f (p : Pair) := degreeCost (region A).card (deg A p.1)
  have ht (p : Pair) (_ : p ∈ graph A) :
      f p + f p.swap ≤ 2*(region A).card^3 + 2*(region A).card*(deg A p.1*deg A p.2) :=
    edge_bound (deg_inside A _) (deg_inside A _)
  have hh := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,graph_flip A f,sum_const,
    smul_eq_mul,← mul_sum] at hh
  have hw : ∑ p ∈ graph A, f p = ∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2 := by
    rw [graph_sum]
    apply sum_congr rfl
    intro x _
    simp only [f,sum_const,smul_eq_mul,degreeCost,deg]
    ring
  rw [hw] at hh
  linarith only [hh,Nat.mul_le_mul_left (2*(region A).card) (graph_product A)]

theorem degree_coarse (A : Family) :
    ∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2 ≤
      4*(region A).card^2*∑ x ∈ region A, (deg A x)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have ht := Nat.pow_le_pow_left
    (Nat.mul_le_mul_left (deg A x) (Nat.sub_le (2*(region A).card) (deg A x))) 2
  linarith only [ht]

theorem degree_corrected (A : Family) {b : ℕ} (hb : (graph A).card ≤ b) :
    2*(∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2) +
      (region A).card*(graph A).card^2 ≤
      2*(region A).card^3*(graph A).card +
      12*b*(∑ x ∈ region A, (deg A x)^2) := by
  let r := (region A).card
  let m := (graph A).card
  let Q := ∑ x ∈ region A, (deg A x)^2
  have hh := Nat.mul_le_mul_right Q hb
  unfold Q at hh
  by_cases h : r*m ≤ 4*Q
  · have ht := Nat.mul_le_mul_right m h
    unfold r m Q at ht
    linarith only [ht,hh,degree_inside A]
  have hc : m^2 ≤ r*Q := by
    have he := sum_mul_sq_le_sq_mul_sq (region A) (fun _ => (1:ℕ)) (deg A)
    simpa only [r,m,Q,one_mul,deg_sum,one_pow,sum_const,smul_eq_mul,mul_one] using he
  have hm : 3*m ≤ 2*r^2 := by
    by_cases he : m = 0
    · omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    linarith only [hc,Nat.mul_le_mul_left r (le_of_not_ge h),Nat.zero_le (m^2)]
  have hu : 8*r^2*Q + 3*r*m^2 ≤ 2*r^3*m+12*m*Q := by
    zify at h hm ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hm)]
  unfold r m Q at hu
  linarith only [hu,hh,degree_coarse A,Nat.zero_le ((region A).card*(graph A).card^2)]

end Holes


end
end Conjectures.Erdos272
