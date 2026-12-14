module

public import Conjectures.Erdos272.Pairs

/-! Numerical bounds for the large-avoider case. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Dominant

variable {A R U h n D : ℕ}

theorem gap {a b : ℕ} (hs : a*n ≤ b*(n-1-h-1)) :
    a^2*n^2 ≤ 2*b^2*((n-1-h).choose 2 + 1) := by
  have h1 := Nat.mul_le_mul hs hs
  have h2 := Nat.mul_le_mul_left (n-1-h-1) (Nat.sub_le (n-1-h) 1)
  have h3 : (n-1-h-1)*(n-1-h-1) ≤ 2*((n-1-h).choose 2 + 1) := by
    rw [Nat.choose_two_right]
    rw [Nat.mul_comm (n-1-h-1) (n-1-h)] at h2
    omega
  have h4 := Nat.mul_le_mul_left (b^2) h3
  linarith only [h1,h4]

theorem deficit {b : ℕ} (hn : 0 < n) (hb : b*n ≤ h*(h-2))
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(65*n^2/10000)) :
    4*b*U ≤ 3*D + 4*(65*n^2/10000) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (4*U) hb
  linarith only [h1,hU]

theorem absolute {b : ℕ} (hn : 0 < n) (hb : b*n ≤ h*(h-2))
    (hU : 2*U*h*(h-2) ≤ n^3 + 2*n*(65*n^2/10000)) :
    2*b*U ≤ n^2 + 2*(65*n^2/10000) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (2*U) hb
  linarith only [h1,hU]

theorem cost {k : ℕ} (hh : 0 < h-1) (hk : n-1 < (k+1)*(h-1))
    (hpay : 20*R+21*A ≤ 20*(n-1).choose 2 + 40*n + 36*n*((n-1)/(h-1))) :
    20*R+21*A ≤ 20*(n-1).choose 2 + 40*n + 36*n*k := by
  have ht : (n-1)/(h-1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh).mpr hk)
  exact hpay.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

theorem dominant_core (hn : 5000 ≤ n) (hh : n ≤ 25*h) (hl : 4*h < 3*n)
    (hA : 4000*A + 1000*D ≤ 1660*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(65*n^2/10000))
    (hU' : 2*U*h*(h-2) ≤ n^3 + 2*n*(65*n^2/10000))
    (hp : 2*n < 25*h → 20*R+21*A ≤
      20*(n-1).choose 2 + 40*n + 36*n*((n-1)/(h-1))) :
    A + R + U ≤ (n-1).choose 2 := by
  have hn' : 0 < n := by omega
  have hp0 : 0 < h-1 := by omega
  have hs : 5000*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  have weight (b s : ℕ) (hb : b*n ≤ h*s) (hs : s ≤ h-2) :
      b*n ≤ h*(h-2) := hb.trans (Nat.mul_le_mul_left h hs)
  by_cases h2 : 2*n < 25*h
  · have hpay := hp h2
    by_cases h6 : 6*h ≤ n
    · have h1 := deficit hn' (weight 30 375 (by omega) (by omega)) hU
      have h3 := gap (a := 83) (b := 100) (n := n) (h := h) (by omega)
      have h4 := cost (k := 12) hp0 (by omega) hpay
      omega
    by_cases h4 : 5*h ≤ 2*n
    · have h1 := absolute hn' (weight 130 780 (by omega) (by omega)) hU'
      have h3 := gap (a := 59) (b := 100) (n := n) (h := h) (by omega)
      have h5 := cost (k := 6) hp0 (by omega) hpay
      omega
    by_cases h5 : 5*h ≤ 3*n
    · have h1 := absolute hn' (weight 790 1975 (by omega) (by omega)) hU'
      have h3 := gap (a := 39) (b := 100) (n := n) (h := h) (by omega)
      have h6 := cost (k := 2) hp0 (by omega) hpay
      omega
    have h1 := absolute hn' (weight 1750 2950 (by omega) (by omega)) hU'
    have h3 := gap (a := 24) (b := 100) (n := n) (h := h) (by omega)
    have h6 := cost (k := 1) hp0 (by omega) hpay
    omega
  have h1 := deficit hn' (weight 7 175 (by omega) (by omega)) hU
  have h3 := gap (a := 919) (b := 1000) (n := n) (h := h) (by omega)
  omega

theorem numeric40 (hn : 5000 ≤ n) (hh : n ≤ 25*h) (hl : 4*h < 3*n)
    (hA : 4000*A + 1000*D ≤ 1660*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(65*n^2/10000))
    (hU' : 2*U*h*(h-2) ≤ n^3 + 2*n*(65*n^2/10000))
    (hp : 2*n < 25*h → 20*R+21*A ≤
      20*(n-1).choose 2 + 40*n + 36*n*((n-1)/(h-1))) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  have h1 := dominant_core hn hh hl hA hR hU hU' hp
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  omega

theorem numeric (hn : 5000 ≤ n) (hh : n ≤ 25*h) (hl : 4*h < 3*n)
    (hA : 4000*A + 1000*D ≤ 1660*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(65*n^2/10000))
    (hU' : 2*U*h*(h-2) ≤ n^3 + 2*n*(65*n^2/10000))
    (hp : 2*n < 25*h → 20*R+21*A ≤
      20*(n-1).choose 2 + 20*n + 36*n*((n-1)/(h-1))) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  refine numeric40 hn hh hl hA hR hU hU' ?_
  intro h2
  exact (hp h2).trans (by omega)

end Dominant

end
end Conjectures.Erdos272
