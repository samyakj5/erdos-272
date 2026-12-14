module

public import Conjectures.Erdos272.DominantNumbers
public import Conjectures.Erdos272.DescentFineWeighted

/-! Height bands with a fixed price for each mixed step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Dominant
open ReserveGrid
variable {A R U h n D N s : ℕ}

theorem half_gap {a b : ℕ} (hs : 2*a*n ≤ b*(2*(n-1-h)-1)) :
    a^2*n^2 ≤ 2*b^2*((n-1-h).choose 2 + 1) := by
  have h1 := Nat.mul_le_mul hs hs
  have h2 : (2*(n-1-h)-1)*(2*(n-1-h)-1) ≤ 8*((n-1-h).choose 2 + 1) := by
    generalize n-1-h = r
    rcases r with _|r
    · decide
    rw [Nat.choose_two_right,show 2*r.succ-1 = 2*r+1 by omega,Nat.succ_sub_one]
    have ht := Nat.lt_div_mul_add (a:=r.succ*r) (show 0 < 2 by decide)
    linarith only [ht]
  have h3 := Nat.mul_le_mul_left (b^2) h2
  linarith only [h1,h3]

structure LowerRows (n h D U s : ℕ) : Prop where
  tangent : ∀ {b k : ℕ}, k ≤ 1500 → b*n ≤ 1000*h*(h-2) →
    2000*b*U + 1000*k*D ≤ 1500000*D + (k^2+2*s)*n^2
  absolute : ∀ {b : ℕ}, b*n ≤ 1000*h*(h-2) → 2000*b*U ≤ (1000000+2*s)*n^2

theorem LowerRows.price (hu : LowerRows n h D U s) {b p k t : ℕ}
    (hA : 4000*A+1000*D ≤ 1664*n^2)
    (hb : b*n ≤ 1000*h*(h-2))
    (hv : (k ≤ 1500 ∧ p+2*k = 3000 ∧ p*832+k^2+2*s ≤ 1000*t) ∨
      (p = 0 ∧ 1000000+2*s ≤ 1000*t)) :
    2*b*U + 2*p*A ≤ t*n^2 := by
  rcases hv with ⟨hk,hp,ht⟩|⟨rfl,ht⟩
  · have h1 := Nat.mul_le_mul_right D hp.le
    have h2 := Nat.mul_le_mul_right D hp.ge
    have h3 := Nat.mul_le_mul_right (n^2) ht
    have h4 := Nat.mul_le_mul_left p hA
    linarith only [h1,h2,h3,h4,hu.tangent hk hb]
  have h1 := Nat.mul_le_mul_right (n^2) ht
  linarith only [h1,hu.absolute hb]

theorem lower_cost {k : ℕ} (hh : 0 < h-1) (hk : n-1 < (k+1)*(h-1))
    (hpay : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + fineTotal ((n-1)/(h-1))) :
    20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + fineTotal k := by
  have ht : (n-1)/(h-1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh).mpr hk)
  exact hpay.trans (Nat.add_le_add_left (fineTotal_mono ht) _)

/-- A quadratic inequality on the entire half-line starting at N. -/
abbrev LowerCheck (N x y a b c : ℕ) : Prop :=
  x ≤ y ∧ N^2*x + N*a + c ≤ N^2*y + N*b

theorem lower_check {x y a b c : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (h : LowerCheck N x y a b c) :
    x*n^2 + a*n + c ≤ y*n^2 + b*n := by
  have h1 := Nat.mul_le_mul_right (n*n - N*n) h.1
  have h2 := Nat.mul_le_mul_right n h.2
  have h3 := Nat.mul_le_mul_right c hn
  have h4 := Nat.mul_le_mul_right n hn
  have h5 := congrArg (fun t => t*x) (Nat.sub_add_cancel h4)
  have h6 := congrArg (fun t => t*y) (Nat.sub_add_cancel h4)
  have h7 : x*n^2 + y*N*n ≤ y*n^2 + x*N*n := by linarith only [h1,h5,h6]
  apply Nat.le_of_mul_le_mul_left _ hn0
  linarith only [Nat.mul_le_mul_left N h7,h2,h3]

abbrev LowerValid (N p q t u v a : ℕ) : Prop :=
  0 < p+q ∧ LowerCheck N (42*t*100000000) ((42*p+2*q)*a^2)
    (400000000*q*11 + 840000*(p+q)*u) (105*100000000*(p+q))
    (400000000*q*v + 200000000*(42*p+2*q) + 21*100000000*(p+q))

set_option maxHeartbeats 800000 in
theorem lower_band {p q t u v a : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (hvalid : LowerValid N p q t u v a)
    (hu : 10000*h ≤ u*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hW : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + v)
    (hU : 2*(p+q)*U+2*p*A ≤ t*n^2)
    (hG : a^2*n^2 ≤ 2*10000^2*((n-1-h).choose 2+1)) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  have he := lower_check hn0 hn hvalid.2
  have hi : 42*(p+q)*(A+R+U)+(42*p+2*q)*(n-1-h).choose 2 ≤
      42*(p+q)*(n-1).choose 2 + 2*q*(11*n+v) + 21*t*n^2 := by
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
