module

public import Conjectures.Erdos272.DominantNumbers

/-! Combining the weighted reserve and exposed triples at 1,500. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Dominant

variable {A R U h n D : ℕ}

theorem deficit1500 {b : ℕ} (hn : 0 < n) (hb : b*n ≤ h*(h-2))
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(180*n^2/10000)) :
    4*b*U ≤ 3*D + 4*(180*n^2/10000) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (4*U) hb
  linarith only [h1,hU]

theorem absolute1500 {b : ℕ} (hn : 0 < n) (hb : b*n ≤ h*(h-2))
    (hU : 2*U*h*(h-2) ≤ n^3 + 2*n*(180*n^2/10000)) :
    2*b*U ≤ n^2 + 2*(180*n^2/10000) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (2*U) hb
  linarith only [h1,hU]

theorem cost1500 {k : ℕ} (hh : 0 < h-1) (hk : n-1 < (k+1)*(h-1))
    (hpay : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + 24*n*((n-1)/(h-1))) :
    20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + 24*n*k := by
  have ht : (n-1)/(h-1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh).mpr hk)
  exact hpay.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

theorem numeric1500 (hn : 1500 ≤ n) (hh : 2*n < 25*h) (hl : 4*h < 3*n)
    (hA : 4000*A + 1000*D ≤ 1656*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(180*n^2/10000))
    (hU' : 2*U*h*(h-2) ≤ n^3 + 2*n*(180*n^2/10000))
    (hp : 20*R+21*A ≤
      20*(n-1).choose 2 + 11*n + 24*n*((n-1)/(h-1))) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hn' : 0 < n := by omega
  have hp0 : 0 < h-1 := by omega
  have hs : 1500*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  have weight (b s : ℕ) (hb : b*n ≤ h*s) (hs : s ≤ h-2) :
      b*n ≤ h*(h-2) := hb.trans (Nat.mul_le_mul_left h hs)
  by_cases hc1 : 1000*h ≤ 100*n
  · have hv := deficit1500 hn' (weight 9 119 (by omega) (by omega)) hU
    have hg := gap (a := 898) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 12) hp0 (by omega) hp
    omega
  by_cases hc2 : 1000*h ≤ 120*n
  · have hv := deficit1500 hn' (weight 14 149 (by omega) (by omega)) hU
    have hg := gap (a := 878) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 10) hp0 (by omega) hp
    omega
  by_cases hc3 : 1000*h ≤ 150*n
  · have hv := deficit1500 hn' (weight 21 179 (by omega) (by omega)) hU
    have hg := gap (a := 848) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 8) hp0 (by omega) hp
    omega
  by_cases hc4 : 1000*h ≤ 195*n
  · have hv := deficit1500 hn' (weight 33 224 (by omega) (by omega)) hU
    have hg := gap (a := 803) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 6) hp0 (by omega) hp
    omega
  by_cases hc5 : 1000*h ≤ 250*n
  · have hv := deficit1500 hn' (weight 56 291 (by omega) (by omega)) hU
    have hg := gap (a := 748) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 5) hp0 (by omega) hp
    omega
  by_cases hc6 : 1000*h ≤ 390*n
  · have hv := absolute1500 hn' (weight 93 374 (by omega) (by omega)) hU'
    have hg := gap (a := 608) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 4) hp0 (by omega) hp
    omega
  by_cases hc7 : 1000*h ≤ 560*n
  · have hv := absolute1500 hn' (weight 227 584 (by omega) (by omega)) hU'
    have hg := gap (a := 438) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 2) hp0 (by omega) hp
    omega
  by_cases hc8 : 1000*h ≤ 670*n
  · have hv := absolute1500 hn' (weight 469 839 (by omega) (by omega)) hU'
    have hg := gap (a := 328) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 1) hp0 (by omega) hp
    omega
  by_cases hc9 : 1000*h ≤ 730*n
  · have hv := absolute1500 hn' (weight 672 1004 (by omega) (by omega)) hU'
    have hg := gap (a := 268) (b := 1000) (n := n) (h := h) (by omega)
    have hw := cost1500 (k := 1) hp0 (by omega) hp
    omega
  have hv := absolute1500 hn' (weight 798 1094 (by omega) (by omega)) hU'
  have hg := gap (a := 248) (b := 1000) (n := n) (h := h) (by omega)
  have hw := cost1500 (k := 1) hp0 (by omega) hp
  omega

end Dominant


end
end Conjectures.Erdos272
