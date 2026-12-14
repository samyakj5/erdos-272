module

public import Conjectures.Erdos272.GroveTables

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Grove
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 12000000


abbrev short0 (n h k : ℕ) : Prop :=
   11*n + planeTotal k + 21*(n+n/3+1) ≤ (n-1-h).choose 2 + 21*(n+(n-1)/4)

abbrev short1 (n h k : ℕ) : Prop :=
   4000*(11*n + groveFee k + 22*(9*n+1)) + 666*n^2 ≤
     4000*(2*(n-1-h).choose 2 + 22*(n+(n-1)/4))

abbrev prices (n : ℕ) : Prop :=
  short0 n (n/4) 12 ∧ short0 n ((n+1)/2) 4 ∧ short0 n (2*n/3) 1 ∧
  short0 n (3*n/4) 0 ∧ short1 n (n/8) 12 ∧ short1 n (1800*n/10000) 8

def checkPrices : ℕ → Bool
  | 0 => true
  | j+1 => decide (prices (500+j)) && checkPrices j

theorem checkedPrices : checkPrices 75 = true := by decide +kernel

theorem prices500 (hl : 500 ≤ n) (hu : n ≤ 574) : prices n := by
  have aux {j : ℕ} (hc : checkPrices j = true) (h : n < 500+j) : prices n := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [checkPrices,Bool.and_eq_true] at hc
      by_cases he : n = 500+j
      · subst n; exact of_decide_eq_true hc.1
      exact ih hc.2 (by omega)
  exact aux checkedPrices (by omega)

theorem price_zero {k H : ℕ} (hn : 0 < n) (hu : U + t ≤ n+n/3+1)
    (hR : R+(n-1-h).choose 2 ≤ (n-1).choose 2)
    (hw : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + planeTotal k)
    (hv : short0 n H k) (hh : h ≤ H) :
    t + A + R + U ≤ szabo n := by
  have hg := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-h by omega)
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  unfold short0 at hv
  unfold szabo base
  omega

theorem price_one {k H : ℕ} (hn : 0 < n) (hu : U ≤ 9*n) (ht : t ≤ 1)
    (hR : R+(n-1-h).choose 2 ≤ (n-1).choose 2)
    (hw : Oak.Heavy 834 n A R 1 (groveFee k))
    (hv : short1 n H k) (hh : h ≤ H) :
    t + A + R + U ≤ szabo n := by
  have hg := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-h by omega)
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  unfold Oak.Heavy at hw
  unfold short1 at hv
  unfold szabo base
  omega
end Grove
end
end Conjectures.Erdos272

