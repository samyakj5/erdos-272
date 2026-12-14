module

public import Conjectures.Erdos272.HazelTiny
public import Conjectures.Erdos272.DescentLowerList

/-! A second price for the ordinary part of the regular contribution. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Oak
open Dominant
open ReserveGrid
variable {A R U h n D N s c m : ℕ}

theorem price {c : ℕ} (hu : LowerRows n h D U s) {b p k t : ℕ}
    (hA : 4000*A+1000*D ≤ 2*c*n^2)
    (hb : b*n ≤ 1000*h*(h-2))
    (hv : (k ≤ 1500 ∧ p+2*k = 3000 ∧ p*c+k^2+2*s ≤ 1000*t) ∨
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

abbrev Heavy (c n A R x v : ℕ) : Prop :=
  4000*(20*R+(21+x)*A) ≤ 4000*(20*(n-1).choose 2 + 11*n + v) + (2*c-1002)*x*n^2

theorem heavy_one {O v : ℕ} (hN : n ≤ 1000) (hc : 501 ≤ c)
    (hA : 4000*A+1000*((n+1)^2-4*O) ≤ 2*c*n^2)
    (hw : 20*R+21*A+O ≤ 20*(n-1).choose 2 + 11*n + v) : Heavy c n A R 1 v := by
  have h0 : 1002*n^2 ≤ 1000*(n+1)^2 := by nlinarith [Nat.mul_le_mul_left n hN]
  have h1 : (n+1)^2 ≤ ((n+1)^2-4*O)+4*O := by omega
  have h2 := Nat.mul_le_mul_right (n^2) (show 2*c ≤ 2*c-1002+1002 by omega)
  unfold Heavy
  linarith only [hA,h0,h1,h2,hw]

theorem heavy_zero {v : ℕ} (hw : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + v) :
    Heavy c n A R 0 v := by
  unfold Heavy
  omega

abbrev AcornValid (c x N p q t u v a : ℕ) : Prop :=
  0 < p+q ∧ LowerCheck N ((42+2*x)*t*100000000 + 100000*(2*c-1002)*q*x) (((42+2*x)*p+(2+2*x)*q)*a^2)
    (400000000*q*11 + 40000*(21+x)*(p+q)*u) (5*(21+x)*100000000*(p+q))
    (400000000*q*v + 200000000*((42+2*x)*p+(2+2*x)*q) + (21+x)*100000000*(p+q))

set_option maxHeartbeats 2200000 in
theorem acorn_band {x p q t u v a : ℕ} (hn0 : 0 < N) (hn : N ≤ n)
    (hvalid : AcornValid c x N p q t u v a)
    (hu : 10000*m ≤ u*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hW : Heavy c n A R x v)
    (hU : 2*(p+q)*U+2*p*A ≤ t*n^2)
    (hG : a^2*n^2 ≤ 2*10000^2*((n-1-h).choose 2+1)) :
    A+R+U+m ≤ n.choose 2 + 1 + (n-1)/4 := by
  have he := lower_check hn0 hn hvalid.2
  have hi : 4000*((42+2*x)*(p+q)*(A+R+U)+((42+2*x)*p+(2+2*x)*q)*(n-1-h).choose 2) ≤
      4000*((42+2*x)*(p+q)*(n-1).choose 2 + 2*q*(11*n+v) + (21+x)*t*n^2) +
        2*(2*c-1002)*q*x*n^2 := by
    have h1 := Nat.mul_le_mul_left (2*q) hW
    have h2 := Nat.mul_le_mul_left ((42+2*x)*p+(2+2*x)*q) hR
    have h3 := Nat.mul_le_mul_left (21+x) hU
    linarith only [h1,h2,h3]
  have hj : 4*(A+R+U+m)+1 ≤ 4*(n-1).choose 2+5*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < 21+x) hvalid.1)
    have h1 := Nat.mul_le_mul_left ((42+2*x)*p+(2+2*x)*q) hG
    have h2 := Nat.mul_le_mul_left ((21+x)*(p+q)) hu
    linarith only [he,hi,h1,h2]
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  omega

end Oak
end
end Conjectures.Erdos272


