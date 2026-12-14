module

public import Conjectures.Erdos272.GirthList
public import Conjectures.Erdos272.Rate23Plus

/-! Finite upper endpoint permits a convex quadratic on the height interval. -/
@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Hazel
open Grove
open Dominant Oak
open ReserveGrid
variable {A R U h n D N s c m : ℕ}

abbrev Heavy23 (c n A R x v : ℕ) : Prop :=
  4000*(20*R+(23+x)*A) ≤ 4000*(20*(n-1).choose 2 + 37*n + v) + (2*c-1002)*x*n^2

theorem one23 {O v : ℕ} (hN : n ≤ 1000) (hc : 501 ≤ c)
    (hA : 4000*A+1000*((n+1)^2-4*O) ≤ 2*c*n^2)
    (hw : 20*R+23*A+O ≤ 20*(n-1).choose 2 + 37*n + v) : Heavy23 c n A R 1 v := by
  have h0 : 1002*n^2 ≤ 1000*(n+1)^2 := by nlinarith [Nat.mul_le_mul_left n hN]
  have h1 : (n+1)^2 ≤ ((n+1)^2-4*O)+4*O := by omega
  have h2 := Nat.mul_le_mul_right (n^2) (show 2*c ≤ 2*c-1002+1002 by omega)
  unfold Heavy23
  linarith only [hA,h0,h1,h2,hw]

theorem zero23 {v : ℕ} (hw : 20*R+23*A ≤ 20*(n-1).choose 2 + 37*n + v) :
    Heavy23 c n A R 0 v := by
  unfold Heavy23
  omega

abbrev Check23 (c x N p q t u v a : ℕ) : Prop :=
  0 < p+q ∧ Bounded N ((46+2*x)*t*100000000 + 100000*(2*c-1002)*q*x) (((46+2*x)*p+(6+2*x)*q)*a^2)
    (400000000*q*37 + 40000*(23+x)*(p+q)*u) (5*(23+x)*100000000*(p+q))
    (400000000*q*v + 200000000*((46+2*x)*p+(6+2*x)*q) + (23+x)*100000000*(p+q))

set_option maxHeartbeats 2200000 in
theorem step23 {x p q t u v a : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (hMax : n ≤ 574)
    (hvalid : Check23 c x N p q t u v a)
    (hu : 10000*m ≤ u*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hW : Heavy23 c n A R x v)
    (hU : 2*(p+q)*U+2*p*A ≤ t*n^2)
    (hG : a^2*n^2 ≤ 2*10000^2*((n-1-h).choose 2+1)) :
    A+R+U+m ≤ n.choose 2 + 1 + (n-1)/4 := by
  have he := bounded hn0 hn hMax hvalid.2
  have hi : 4000*((46+2*x)*(p+q)*(A+R+U)+((46+2*x)*p+(6+2*x)*q)*(n-1-h).choose 2) ≤
      4000*((46+2*x)*(p+q)*(n-1).choose 2 + 2*q*(37*n+v) + (23+x)*t*n^2) +
        2*(2*c-1002)*q*x*n^2 := by
    have h1 := Nat.mul_le_mul_left (2*q) hW
    have h2 := Nat.mul_le_mul_left ((46+2*x)*p+(6+2*x)*q) hR
    have h3 := Nat.mul_le_mul_left (23+x) hU
    linarith only [h1,h2,h3]
  have hj : 4*(A+R+U+m)+1 ≤ 4*(n-1).choose 2+5*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < 23+x) hvalid.1)
    have h1 := Nat.mul_le_mul_left ((46+2*x)*p+(6+2*x)*q) hG
    have h2 := Nat.mul_le_mul_left ((23+x)*(p+q)) hu
    linarith only [he,hi,h1,h2]
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  omega

end Hazel
end
end Conjectures.Erdos272




