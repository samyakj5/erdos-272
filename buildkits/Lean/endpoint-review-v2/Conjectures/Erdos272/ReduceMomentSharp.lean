module

public import Conjectures.Erdos272.ReduceMomentInside

/-! Sharper second moment for ordered pairs in uncovered triples. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

theorem around_le (A : Family) (x : ℤ) :
    around A x ≤ deg A x*(2*(region A).card-deg A x) := by
  have hs := sum_le_sum (s:=adjacent A x) (fun y _ => deg_inside A y)
  rw [sum_const,smul_eq_mul] at hs
  have hh := deg_inside A x
  exact hs.trans (Nat.mul_le_mul_left _ (by omega))

theorem Atlas.point_corrected (h : Atlas n A a) {b : ℕ} (hx : x ∈ region A)
    (hb : n^2-(region A).card^2+(graph A).card ≤ b) :
    (exposed n A x).card^2 + 2*b*deg A x^2 + 4*b*around A x ≤
      b^2 + 4*(region A).card*b*deg A x +
        (deg A x*(2*(region A).card-deg A x))^2 := by
  have hv : (visible A x).card + deg A x = (region A).card :=
    card_sdiff_add_card_eq_card (show adjacent A x ⊆ region A from filter_subset ..)
  have ht : deg A x*(2*(region A).card-deg A x) + deg A x^2 =
      2*(region A).card*deg A x := by
    have hi := deg_inside A x
    linarith only [congrArg (fun t => deg A x*t)
      (Nat.sub_add_cancel (show deg A x ≤ 2*(region A).card by omega))]
  have hc : (exposed n A x).card+2*around A x ≤ b+deg A x*(2*(region A).card-deg A x) := by
    have he := h.exposed_around hx
    have hp := Nat.sub_add_cancel (Nat.pow_le_pow_left h.size 2)
    rw [← hv] at ht hp hb ⊢
    linarith only [ht,hp,hb,he]
  have hl := around_le A x
  have hw := Nat.pow_le_pow_left
    (show (exposed n A x).card ≤ b+deg A x*(2*(region A).card-deg A x)-2*around A x by omega) 2
  have hu := Nat.sub_add_cancel
    (show 2*around A x ≤ b+deg A x*(2*(region A).card-deg A x) by omega)
  generalize b+deg A x*(2*(region A).card-deg A x)-2*around A x = v at hu hw
  linarith only [hw,Nat.mul_le_mul_left (around A x) hl,congrArg (fun t => t^2) hu,
    congrArg (fun t => around A x*t) hu,congrArg (fun t => b*t) ht]

theorem Atlas.sharp_inside (h : Atlas n A a) {b : ℕ}
    (hb : n^2-(region A).card^2+(graph A).card ≤ b) :
    2*(∑ x ∈ region A, (exposed n A x).card^2) + (region A).card*(graph A).card^2 ≤
    2*(region A).card*b^2 + 8*(region A).card*b*(graph A).card +
      2*(region A).card^3*(graph A).card := by
  have hs := sum_le_sum (fun _ hx => h.point_corrected hx hb)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum,← mul_sum,around_sum,deg_sum] at hs
  linarith only [hs,degree_corrected A (b:=b) (by omega)]

theorem sharp_numbers {r Q m : ℕ} (hr : r ≤ n)
    (hq : 2*Q + r*m^2 ≤
      2*r*(n^2-r^2+m)^2 + 8*r*(n^2-r^2+m)*m + 2*r^3*m) :
    8*((n-r)*n^4+Q) ≤ 4*n^3*(n^2-r^2+2*m) + 9*n*(n^2-r^2+2*m)^2 := by
  zify [hr,Nat.pow_le_pow_left hr 2] at hq ⊢
  have hs : 0 ≤ (n:ℤ)-r := by omega
  have hw : 0 ≤ (n:ℤ)^2 - r^2 := by
    linarith only [mul_nonneg hs (show 0 ≤ (n:ℤ)+r by positivity)]
  have h1 : 0 ≤ ((n:ℤ)-r)^3*(5*n^2+15*(n:ℤ)*r+8*r^2) := by positivity
  have h2 : 0 ≤ (2*(n:ℤ)+r)*((n:ℤ)-r)^2*m := by positivity
  have h3 : 0 ≤ ((n:ℤ)-r)*m*((n:ℤ)^2-r^2+m) := by positivity
  linarith only [h1,h2,h3,hq]

theorem Atlas.second_sharp (h : Atlas n A a) :
    8*(∑ x ∈ board n, (exposed n A x).card^2) ≤
      4*n^3*deficit n A + 9*n*(deficit n A)^2 := by
  have he (x : ℤ) (_ : x ∈ board n \ region A) : (exposed n A x).card^2 ≤ n^4 := by
    exact (Nat.pow_le_pow_left (exposed_le n A x) 2).trans_eq (by ring)
  have ht := sum_le_sum he
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset h.sub,card_board] at ht
  rw [← sum_sdiff h.sub]
  exact (Nat.mul_le_mul_left 8 (Nat.add_le_add_right ht _)).trans <|
    (sharp_numbers h.size (h.sharp_inside le_rfl)).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ h.deficit_graph)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.deficit_graph 2)))

end Holes


end
end Conjectures.Erdos272
