module

public import Conjectures.Erdos272.CoprimeCheck

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {n i j : ℕ}

theorem discrepancy_aux (hc : Checked n) (hi : i ≤ n) (hj : j ≤ i) :
    60793*i*j ≤ 100000*pref i j ∧
      approx i j ≤ 100000*pref i j + 420000 ∧ 100000*pref i j ≤ approx i j + 420000 := by
  have hz : correction 0 = 0 := by decide +kernel
  cases j with
  | zero => simp [approx,hz,pref,tally,seg,sift]
  | succ j =>
    cases i with
    | zero => omega
    | succ i =>
      have h := line_ok (hc i hi) (j:=j) (by omega)
      simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [← verified hc hi (hj.trans hi)]
      exact h.2

theorem discrepancy (hc : Checked n) (hi : i ≤ n) (hj : j ≤ n) :
    60793*i*j ≤ 100000*pref i j ∧
      approx i j ≤ 100000*pref i j + 420000 ∧ 100000*pref i j ≤ approx i j + 420000 := by
  rcases le_total j i with h|h
  · exact discrepancy_aux hc hi h
  have e : approx i j = approx j i := by unfold approx; ring
  have f : pref i j = pref j i := tally_swap .. 
  rw [e,f,mul_right_comm 60793]
  exact discrepancy_aux hc hj h

def cr (i : ℕ) : ℚ := correction i / (100000:ℚ)
def rho : ℚ := 60793 / 100000
def estimate (i j : ℕ) : ℚ := rho*i*j+cr i*j+cr j*i

theorem cr_le (hc : Checked n) (hi : i ≤ n) : cr i ≤ 3/5 := by
  have h0 : correction i ≤ 60000 := by
    cases i with
    | zero => decide +kernel
    | succ i => exact (zero_col (hc i hi)).2
  have h : (correction i:ℚ) ≤ 60000 := by exact_mod_cast h0
  unfold cr
  linarith

theorem cr_nn (i : ℕ) : 0 ≤ cr i := by exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem base (hc : Checked n) (hi : i ≤ n) (hj : j ≤ n) :
    rho*i*j ≤ (pref i j:ℚ) := by
  have h : 60793*(i:ℚ)*j ≤ 100000*pref i j := by exact_mod_cast (discrepancy hc hi hj).1
  unfold rho
  linarith

theorem approx_eq (i j : ℕ) : (approx i j:ℚ) = 100000*estimate i j := by
  unfold approx estimate cr rho
  push_cast
  ring

theorem low (hc : Checked n) (hi : i ≤ n) (hj : j ≤ n) :
    estimate i j - 21/5 ≤ (pref i j:ℚ) := by
  have h : (approx i j:ℚ) ≤ 100000*pref i j + 420000 := by exact_mod_cast (discrepancy hc hi hj).2.1
  rw [approx_eq] at h
  linarith

theorem high (hc : Checked n) (hi : i ≤ n) (hj : j ≤ n) :
    (pref i j:ℚ) ≤ estimate i j + 21/5 := by
  have h : 100000*(pref i j:ℚ) ≤ approx i j + 420000 := by exact_mod_cast (discrepancy hc hi hj).2.2
  rw [approx_eq] at h
  linarith

end
end Conjectures.Erdos272.ReserveGrid.Plane

