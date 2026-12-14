module

public import Conjectures.Erdos272.ReduceMomentGraph

/-! A quadratic bound for the degree contribution to uncovered pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

def degreeCost (n d : ℕ) : ℕ := d*(2*n-d)^2

theorem degreeCost_bound {d : ℕ} (hd : d ≤ n) :
    degreeCost n d + 3*n*d^2 ≤ 4*n^2*d := by
  have hs := Nat.sub_add_cancel (show d ≤ 2*n by omega)
  have hw : (2*n-d)^2 + 3*n*d ≤ 4*n^2 := by
    nlinarith only [congrArg (fun v => v^2) hs,Nat.mul_le_mul_left d hd,
      congrArg (fun v => d*v) hs]
  unfold degreeCost
  linarith only [Nat.mul_le_mul_left d hw]

theorem edge_bound {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    degreeCost n u + degreeCost n v ≤ 2*n^3 + 2*n*(u*v) := by
  have h1 := degreeCost_bound hu
  have h2 := degreeCost_bound hv
  have h3 : 4*n*(u+v) ≤ 2*n^2 + 3*u^2+3*v^2+2*u*v := by
    zify
    linarith only [sq_nonneg ((n:ℤ)-u-v),sq_nonneg ((u:ℤ)-v)]
  linarith only [h1,h2,Nat.mul_le_mul_left n h3]

theorem Atlas.degree_square (h : Atlas n A a) :
    ∑ x ∈ region A, (deg A x*(2*n-deg A x))^2 ≤
       n^3*(graph A).card + n*(graph A).card^2 := by
  let f (p : Pair) := degreeCost n (deg A p.1)
  have ht (p : Pair) (_ : p ∈ graph A) :
      f p + f p.swap ≤ 2*n^3 + 2*n*(deg A p.1*deg A p.2) :=
    edge_bound (h.deg_le _) (h.deg_le _)
  have hh := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,graph_flip A f,sum_const,
    smul_eq_mul,← mul_sum] at hh
  have hw : ∑ p ∈ graph A, f p = ∑ x ∈ region A, (deg A x*(2*n-deg A x))^2 := by
    rw [graph_sum]
    apply sum_congr rfl
    intro x _
    simp only [f,sum_const,smul_eq_mul,degreeCost,deg]
    ring
  rw [hw] at hh
  linarith only [hh,Nat.mul_le_mul_left (2*n) (graph_product A)]

theorem Atlas.region_square (h : Atlas n A a) {b : ℕ}
    (hb : n^2-(region A).card^2+(graph A).card ≤ b) :
    ∑ x ∈ region A, (exposed n A x).card^2 ≤ n*b^2 + 4*n*b*(graph A).card +
      (n^3*(graph A).card + n*(graph A).card^2) := by
  have hv (x : ℤ) (_ : x ∈ region A) :
      (exposed n A x).card^2 ≤ b^2 + 4*n*b*deg A x + (deg A x*(2*n-deg A x))^2 := by
    have he := (h.point_bound x).trans (Nat.add_le_add_right hb _)
    have ht := Nat.mul_le_mul_left (2*b*deg A x) (Nat.sub_le (2*n) (deg A x))
    linarith only [Nat.pow_le_pow_left he 2,ht]
  have hs := sum_le_sum hv
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,deg_sum] at hs
  exact hs.trans (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.size) _) h.degree_square)

theorem Atlas.board_square (h : Atlas n A a) {b : ℕ}
    (hb : n^2-(region A).card^2+(graph A).card ≤ b) :
    ∑ x ∈ board n, (exposed n A x).card^2 ≤
      (n-(region A).card)*n^4 + (n*b^2 + 4*n*b*(graph A).card +
        (n^3*(graph A).card + n*(graph A).card^2)) := by
  have he (x : ℤ) (_ : x ∈ board n \ region A) : (exposed n A x).card^2 ≤ n^4 := by
    exact (Nat.pow_le_pow_left (exposed_le n A x) 2).trans_eq (by ring)
  have ht := sum_le_sum he
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset h.sub,card_board] at ht
  rw [← sum_sdiff h.sub]
  exact Nat.add_le_add ht (h.region_square hb)


end Holes


end
end Conjectures.Erdos272
