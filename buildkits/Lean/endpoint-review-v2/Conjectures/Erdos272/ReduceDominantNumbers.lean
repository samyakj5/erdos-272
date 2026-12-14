module

public import Conjectures.Erdos272.DominantNumbers

/-! Combining the weighted reserve and exposed triples at 2,200. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Dominant

variable {A R U h n D : ℕ}

theorem deficit2200 {b : ℕ} (hn : 0 < n) (hb : b*n ≤ h*(h-2))
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(130*n^2/10000)) :
    4*b*U ≤ 3*D + 4*(130*n^2/10000) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (4*U) hb
  linarith only [h1,hU]

theorem absolute2200 {b : ℕ} (hn : 0 < n) (hb : b*n ≤ h*(h-2))
    (hU : 2*U*h*(h-2) ≤ n^3 + 2*n*(130*n^2/10000)) :
    2*b*U ≤ n^2 + 2*(130*n^2/10000) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (2*U) hb
  linarith only [h1,hU]

theorem cost2200 {k : ℕ} (hh : 0 < h-1) (hk : n-1 < (k+1)*(h-1))
    (hpay : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + 36*n*((n-1)/(h-1))) :
    20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + 36*n*k := by
  have ht : (n-1)/(h-1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh).mpr hk)
  exact hpay.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

theorem numeric2200 (hn : 2200 ≤ n) (hh : 2*n < 25*h) (hl : 4*h < 3*n)
    (hA : 4000*A + 1000*D ≤ 1656*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(130*n^2/10000))
    (hU' : 2*U*h*(h-2) ≤ n^3 + 2*n*(130*n^2/10000))
    (hp : 20*R+21*A ≤
      20*(n-1).choose 2 + 11*n + 36*n*((n-1)/(h-1))) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hn' : 0 < n := by omega
  have hp0 : 0 < h-1 := by omega
  have hs : 2200*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  have weight (b s : ℕ) (hb : b*n ≤ h*s) (hs : s ≤ h-2) :
      b*n ≤ h*(h-2) := hb.trans (Nat.mul_le_mul_left h hs)
  by_cases hc0 : 10*h ≤ n
  · have hv := deficit2200 hn' (weight 14 175 (by omega) (by omega)) hU
    have hg := gap (a := 899) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 12) hp0 (by omega) hp
    omega
  by_cases hc1 : 8*h ≤ n
  · have hv := deficit2200 hn' (weight 21 210 (by omega) (by omega)) hU
    have hg := gap (a := 874) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 10) hp0 (by omega) hp
    omega
  by_cases hc2 : 6*h ≤ n
  · have hv := deficit2200 hn' (weight 34 272 (by omega) (by omega)) hU
    have hg := gap (a := 832) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 8) hp0 (by omega) hp
    omega
  by_cases hc3 : 5*h ≤ n
  · have hv := absolute2200 hn' (weight 60 360 (by omega) (by omega)) hU'
    have hg := gap (a := 799) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 6) hp0 (by omega) hp
    omega
  by_cases hc4 : 4*h ≤ n
  · have hv := absolute2200 hn' (weight 87 435 (by omega) (by omega)) hU'
    have hg := gap (a := 749) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 5) hp0 (by omega) hp
    omega
  by_cases hc5 : 5*h ≤ 2*n
  · have hv := absolute2200 hn' (weight 136 544 (by omega) (by omega)) hU'
    have hg := gap (a := 599) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 4) hp0 (by omega) hp
    omega
  by_cases hc6 : 5*h ≤ 3*n
  · have hv := absolute2200 hn' (weight 350 875 (by omega) (by omega)) hU'
    have hg := gap (a := 399) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 2) hp0 (by omega) hp
    omega
  by_cases hc7 : 3*h ≤ 2*n
  · have hv := absolute2200 hn' (weight 789 1315 (by omega) (by omega)) hU'
    have hg := gap (a := 332) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost2200 (k := 1) hp0 (by omega) hp
    omega
  have hv := absolute2200 hn' (weight 975 1463 (by omega) (by omega)) hU'
  have hg := gap (a := 249) (b := 1000) (n := n) (h := h) (by omega)
  have hw := cost2200 (k := 1) hp0 (by omega) hp
  omega

end Dominant


end
end Conjectures.Erdos272
