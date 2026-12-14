module

public import Conjectures.Erdos272.ReduceMomentGraph

/-! A quadratic saving in the total number of uncovered triples. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

theorem Atlas.exposed_degrees (h : Atlas n A a) :
    (∑ x ∈ board n, (exposed n A x).card) + (region A).card^3 +
      (∑ x ∈ region A, (deg A x)^2) ≤
      n^3 + 3*(region A).card*(graph A).card := by
  have h1 (x : ℤ) (_ : x ∈ region A) :
      (exposed n A x).card + (region A).card^2 + (deg A x)^2 ≤
        n^2 + (graph A).card + 2*(region A).card*deg A x := by
    have hv : (visible A x).card + deg A x = (region A).card :=
      card_sdiff_add_card_eq_card (show adjacent A x ⊆ region A from filter_subset ..)
    rw [← hv]
    linarith only [h.exposed_graph x]
  have ht := sum_le_sum h1
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,deg_sum,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at ht
  have ho := sum_le_sum (s:=board n \ region A) (fun x _ => exposed_le n A x)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset h.sub,card_board] at ho
  rw [← sum_sdiff h.sub]
  linarith only [ht,ho,congrArg (fun s => s*n^2) (Nat.sub_add_cancel h.size)]

theorem Atlas.graph_square (h : Atlas n A a) :
    (graph A).card^2 ≤ n * ∑ x ∈ region A, (deg A x)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (region A) (fun _ => (1:ℕ)) (deg A)
  simp only [one_mul,deg_sum,one_pow,sum_const,smul_eq_mul,mul_one] at hc
  exact hc.trans (Nat.mul_le_mul_right _ h.size)

theorem degree_arithmetic {r m q D T : ℕ}
    (hn : 0 < n) (hr : r ≤ n) (hD : n^2-r^2+2*m ≤ D) (hq : m^2 ≤ n*q)
    (hs : T+r^3+q ≤ n^3+3*r*m) :
    400*T ≤ 460*n*D + 49*n^3 := by
  apply Nat.le_of_mul_le_mul_left _ hn
  zify [Nat.pow_le_pow_left hr 2] at hr hD hq hs ⊢
  have hp : 0 ≤ ((n:ℤ)-r)^2*(n^2 + 2*(n:ℤ)*r - r^2) := by
    apply mul_nonneg (sq_nonneg _)
    have hn' : (r:ℤ)^2 ≤ (n:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left (by omega : r ≤ n) 2
    linarith [show 0 ≤ (n:ℤ)*r by positivity]
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 2*(n:ℤ)-r by omega)) (Int.natCast_nonneg m)
  have hu := sq_nonneg (10*((n:ℤ)^2-r^2+2*m) - 7*n^2)
  linarith only [hp,ht,hu,hq,mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_left hD (sq_nonneg (n:ℤ))]

theorem Atlas.sharp_total (h : Atlas n A a) (hn : 0 < n) :
    400*(∑ x ∈ board n, (exposed n A x).card) ≤ 460*n*deficit n A + 49*n^3 :=
  degree_arithmetic hn h.size h.deficit_graph h.graph_square h.exposed_degrees

end Holes


end
end Conjectures.Erdos272
