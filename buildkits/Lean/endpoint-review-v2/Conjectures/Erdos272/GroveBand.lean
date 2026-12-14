module

public import Conjectures.Erdos272.OakBand
public import Conjectures.Erdos272.ShortUnion

/-! Finite upper endpoint permits a convex quadratic on the height interval. -/
@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Grove
open Dominant Oak
open ReserveGrid
variable {A R U h n D N s c m : ℕ}

abbrev Bounded (N x y a b c : ℕ) : Prop :=
  N^2*x + N*a + c ≤ N^2*y + N*b ∧ 574^2*x + 574*a + c ≤ 574^2*y + 574*b

theorem bounded {x y a b c : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (hMax : n ≤ 574)
    (hv : Bounded N x y a b c) :
    x*n^2 + a*n + c ≤ y*n^2 + b*n := by
  by_cases h : x ≤ y
  · exact lower_check hn0 hn ⟨h,hv.1⟩
  obtain ⟨h1,h2⟩ := hv
  by_cases he : N = 574
  · have ht : n = 574 := by omega
    rw [ht]
    linarith only [h2]
  have hxy : y ≤ x := by omega
  have hlt : N < 574 := by omega
  zify at h1 h2 hn hMax hlt hxy ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hMax)
  have a2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hn)
  have a3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hn)) (sub_nonneg.mpr hMax)
  linarith only [a1,a2,mul_nonneg (sub_nonneg.mpr hlt.le) a3]

abbrev GoodBand (c x N p q t u v a : ℕ) : Prop :=
  0 < p+q ∧ Bounded N ((42+2*x)*t*100000000 + 100000*(2*c-1002)*q*x) (((42+2*x)*p+(2+2*x)*q)*a^2)
    (400000000*q*11 + 40000*(21+x)*(p+q)*u) (5*(21+x)*100000000*(p+q))
    (400000000*q*v + 200000000*((42+2*x)*p+(2+2*x)*q) + (21+x)*100000000*(p+q))

set_option maxHeartbeats 2200000 in
theorem step_band {x p q t u v a : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (hMax : n ≤ 574)
    (hvalid : GoodBand c x N p q t u v a)
    (hu : 10000*m ≤ u*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hW : Heavy c n A R x v)
    (hU : 2*(p+q)*U+2*p*A ≤ t*n^2)
    (hG : a^2*n^2 ≤ 2*10000^2*((n-1-h).choose 2+1)) :
    A+R+U+m ≤ n.choose 2 + 1 + (n-1)/4 := by
  have he := bounded hn0 hn hMax hvalid.2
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

end Grove
end
end Conjectures.Erdos272



