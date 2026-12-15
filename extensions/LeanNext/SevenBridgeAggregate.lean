module

public import LeanNext.SevenBridgeBands
public import LeanNext.GramBridgeHigh

/-!
Box comparison for Proposition lg:seven. A single box records the range
of the ordinary deficit and of the size of the exterior. At each step use
the cheaper of the separator and the residue bounds.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset ShortBound Holes CloseRows
open scoped Classical BigOperators
noncomputable section

variable {n k b D o p C r L : ℕ} {A G : Family} {a : ℤ}

def cheaper (n k b D o p d : ℕ) :=
  min (lowPrice n k b d D o p) (GramBridge.high n k b d D o p)

def summed (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => summed f i + f (i+1)

theorem summed_eq (f : ℕ → ℕ) (j : ℕ) :
    summed f j = ∑ i ∈ range j, f (i+1) := by
  induction j with
  | zero => simp [summed]
  | succ i ih => rw [summed,ih,sum_range_succ]

def stepSum (n k b D o p : ℕ) :=
  summed (cheaper n k b D o p) (n/(k-3))

theorem step_sum (l : Data n k A G a) (base : Hit.Base G b) (low : 9 ≤ k)
    (dd : deficit n A ≤ D) (ol : o ≤ (exterior n A).card)
    (oh : (exterior n A).card ≤ p) : (near G 2).card ≤ stepSum n k b D o p := by
  have cover := l.range_cover (by omega : 3*2+2 ≤ k)
  rw [show k-2-1 = k-3 by omega] at cover
  rw [stepSum,summed_eq]
  apply cover.trans
  apply sum_le_sum
  intro i _
  exact le_min (low_price l base low (Nat.succ_pos i) dd ol oh)
    (GramBridge.high_step l base low (Nat.succ_pos i) dd ol oh)

def band (n k b C r L D o p : ℕ) :=
  decide (10000*stepSum n k b D o p ≤ 10000*C + r*L)

theorem band_fee (low : 9 ≤ k) (dl : L ≤ deficit n A) (dd : deficit n A ≤ D)
    (ol : o ≤ (exterior n A).card) (oh : (exterior n A).card ≤ p)
    (ok : band n k b C r L D o p = true) : Fee n k b C r A := by
  intro a G l base
  exact (Nat.mul_le_mul_left 10000 (step_sum l base low dd ol oh)).trans
    ((of_decide_eq_true ok).trans (Nat.add_le_add_left (Nat.mul_le_mul_left r dl) _))

def strips (n k b C r L D p : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => band n k b C r L D (4*i) (min p (4*i+3)) && strips n k b C r L D p i

theorem strips_fee {j : ℕ} (low : 9 ≤ k) (dl : L ≤ deficit n A) (dd : deficit n A ≤ D)
    (oh : (exterior n A).card ≤ p) (last : (exterior n A).card < 4*j)
    (ok : strips n k b C r L D p j = true) : Fee n k b C r A := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [strips,Bool.and_eq_true] at ok
    by_cases lt : (exterior n A).card < 4*i
    · exact ih lt ok.2
    exact band_fee low dl dd (by omega) (le_min oh (by omega)) ok.1

theorem outside_bound (h : Atlas n A a) (dd : deficit n A ≤ D)
    (price : D < (p+1)*(2*n-(p+1))) : (exterior n A).card ≤ p := by
  let x := (exterior n A).card
  have odd := h.cut
  have room := h.space
  have bill : x*(2*n-x) ≤ D := by unfold x; omega
  by_contra! bad
  change p < x at bad
  have xn : x ≤ n := by unfold x; omega
  have diff := mul_nonneg (show 0 ≤ (x:ℤ)-(p+1) by omega)
    (show 0 ≤ 2*(n:ℤ)-x-(p+1) by omega)
  zify [show p+1 ≤ 2*n by omega,show x ≤ 2*n by omega] at bill price
  nlinarith only [price,bill,diff]

end
end Conjectures.Erdos272.Middle.SevenBridge
