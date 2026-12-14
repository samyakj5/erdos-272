module

public import Conjectures.Erdos272.BirchList

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Birch
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 150000
set_option maxHeartbeats 12000000


abbrev short0 (n h k : ℕ) : Prop :=
   37*n + flat k + 23*(n+(if k = 0 then 0 else n/3)+1) ≤ 3*(n-1-h).choose 2 + 23*(n+(n-1)/4)

abbrev prices (n : ℕ) : Prop :=
  short0 n (n/4) 8 ∧ short0 n ((n+1)/2) 4 ∧ short0 n (2*n/3) 1 ∧
  short0 n (71*n/100) 0

def checkPrices : ℕ → Bool
  | 0 => true
  | j+1 => decide (prices (300+j)) && checkPrices j

theorem checkedPrices : checkPrices 69 = true := by decide +kernel

theorem prices300 (hl : 300 ≤ n) (hu : n ≤ 368) : prices n := by
  have aux {j : ℕ} (hc : checkPrices j = true) (h : n < 300+j) : prices n := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [checkPrices,Bool.and_eq_true] at hc
      by_cases he : n = 300+j
      · subst n; exact of_decide_eq_true hc.1
      exact ih hc.2 (by omega)
  exact aux checkedPrices (by omega)

theorem price_zero {k H : ℕ} (hn : 0 < n) (hu : U + t ≤ n+(if k = 0 then 0 else n/3)+1)
    (hR : R+(n-1-h).choose 2 ≤ (n-1).choose 2)
    (hw : 20*R+23*A ≤ 20*(n-1).choose 2 + 37*n + flat k)
    (hv : short0 n H k) (hh : h ≤ H) :
    t + A + R + U ≤ szabo n := by
  have hg := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-h by omega)
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  unfold short0 at hv
  unfold szabo base
  omega

end Birch
end
end Conjectures.Erdos272
