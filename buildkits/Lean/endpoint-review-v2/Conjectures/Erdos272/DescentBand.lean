module

public import Conjectures.Erdos272.DominantNumbers
public import Conjectures.Erdos272.DescentWeighted

/-! Combining gap, grid price and quadratic row estimates on one height interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Dominant
open ReserveGrid

variable {A R U h n D : ℕ}

theorem deficit1000 {b : ℕ} (hn : 0 < n) (hb : b*n ≤ 1000*h*(h-2))
    (hA : 4000*A+1000*D ≤ 1664*n^2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(235*n^2/10000)) :
    2*b*U + 2*3000*A ≤ 2543*n^2 := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (4*U) hb
  have h2 := Nat.mul_le_mul_left n hA
  have h3 := Nat.mul_le_mul_left n (Nat.mul_div_le (235*n^2) 10000)
  linarith only [h1,h2,h3,hU]

theorem absolute1000 {b : ℕ} (hn : 0 < n) (hb : b*n ≤ 1000*h*(h-2))
    (hU : 2*U*h*(h-2) ≤ n^3 + 2*n*(235*n^2/10000)) :
    2*b*U + 2*0*A ≤ 1047*n^2 := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (2*U) hb
  have h3 := Nat.mul_le_mul_left n (Nat.mul_div_le (235*n^2) 10000)
  linarith only [h1,h3,hU]

theorem cost1000 {k : ℕ} (hh : 0 < h-1) (hk : n-1 < (k+1)*(h-1))
    (hpay : 20*R+21*A ≤ 20*(n-1).choose 2 + descentTotal ((n-1)/(h-1))*n) :
    20*R+21*A ≤ 20*(n-1).choose 2 + descentTotal k*n := by
  have ht : (n-1)/(h-1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh).mpr hk)
  exact hpay.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (descentTotal_mono ht)) _)

/-- A quadratic inequality on the entire half-line starting at 1000. -/
abbrev Checks1000 (x y a b c : ℕ) : Prop :=
  x ≤ y ∧ 1000000*x + 1000*a + c ≤ 1000000*y + 1000*b

theorem checks1000 {x y a b c : ℕ} (hn : 1000 ≤ n) (h : Checks1000 x y a b c) :
    x*n^2 + a*n + c ≤ y*n^2 + b*n := by
  have h1 := Nat.mul_le_mul_right (n*n - 1000*n) h.1
  have h2 := Nat.mul_le_mul_right n h.2
  have h3 := Nat.mul_le_mul_right c hn
  have h4 := Nat.mul_le_mul_right n hn
  have h5 := congrArg (fun t => t*x) (Nat.sub_add_cancel h4)
  have h6 := congrArg (fun t => t*y) (Nat.sub_add_cancel h4)
  linarith only [h1,h2,h3,h5,h6]

abbrev Valid1000 (p q t u v a : ℕ) : Prop :=
  0 < p+q ∧ Checks1000 (42*t*100000000) ((42*p+2*q)*a^2)
    (400000000*q*v + 840000*(p+q)*u) (105*100000000*(p+q))
    (200000000*(42*p+2*q) + 21*100000000*(p+q))

set_option maxHeartbeats 800000 in
theorem band1000 {p q t u v a : ℕ} (hn : 1000 ≤ n) (hvalid : Valid1000 p q t u v a)
    (hu : 10000*h ≤ u*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hW : 20*R+21*A ≤ 20*(n-1).choose 2 + v*n)
    (hU : 2*(p+q)*U+2*p*A ≤ t*n^2)
    (hG : a^2*n^2 ≤ 2*10000^2*((n-1-h).choose 2+1)) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  have he := checks1000 hn hvalid.2
  have hi : 42*(p+q)*(A+R+U)+(42*p+2*q)*(n-1-h).choose 2 ≤
      42*(p+q)*(n-1).choose 2 + 2*q*v*n + 21*t*n^2 := by
    have h1 := Nat.mul_le_mul_left (2*q) hW
    have h2 := Nat.mul_le_mul_left (42*p+2*q) hR
    linarith only [h1,h2,hU]
  have hj : 4*(A+R+U+h)+1 ≤ 4*(n-1).choose 2+5*n := by
    apply Nat.le_of_mul_le_mul_left _ hvalid.1
    have h1 := Nat.mul_le_mul_left (42*p+2*q) hG
    have h2 := Nat.mul_le_mul_left (p+q) hu
    linarith only [he,hi,h1,h2]
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  omega

end Dominant
end
end Conjectures.Erdos272
