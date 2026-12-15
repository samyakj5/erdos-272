module

public import LeanNext.SevenBridgeRates
public import LeanNext.SmallHeightExtra

/-!
Proposition lg:seven, second minimum seven. Mix the full-family clipping
estimate with the one charging only the avoiders at their larger size.
Each comparison has two endpoints and two integer weights near the
intersection of the affine bounds.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint
noncomputable section

variable {n h s P U T W e L M D x y u v R : ℕ}

def pay (n P U R x y u v p : ℕ) :=
  let a := p
  let b := 100-p
  let r := scale n
  let V := P+4*U-R
  decide (p ≤ 100 ∧ r*(100*P+a*x+b*y)+(a*u+b*v-100*r)*V ≤ r*(100*R))

private theorem pay_ok {p : ℕ} (hn : 0 < n) (sm : M ≤ U)
    (low : scale n*(4*M) ≤ scale n*x+u*D)
    (high : scale n*(4*M) ≤ scale n*y+v*D)
    (pass : pay n P U R x y u v p = true) : P+4*M ≤ R+D := by
  let V := P+4*U-R
  let b := 100-p
  let r := scale n
  have check : p ≤ 100 ∧ r*(100*P+p*x+b*y)+(p*u+b*v-100*r)*V ≤ r*(100*R) :=
    of_decide_eq_true pass
  have balance : b+p = 100 := Nat.sub_add_cancel check.1
  have pos : 0 < 100*r := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hn)
  by_contra! bad
  have hv : D ≤ V := by unfold V; omega
  have slope : (p*u+b*v)*D ≤ 100*r*D + (p*u+b*v-100*r)*V := by
    have t : p*u+b*v ≤ 100*r+(p*u+b*v-100*r) := by omega
    have ht := Nat.mul_le_mul_right D t
    rw [add_mul (100*r)] at ht
    exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _)
  change r*(4*M) ≤ r*x+u*D at low
  change r*(4*M) ≤ r*y+v*D at high
  linarith only [Nat.mul_lt_mul_of_pos_left bad pos,check.2,slope,
    Nat.mul_le_mul_left p low,Nat.mul_le_mul_left b high,
    congrArg (fun t => t*r*(4*M)) balance]

def mix (n P U R x y u v : ℕ) : Bool :=
  let p := (100*(scale n-v))/(u-v)
  pay n P U R x y u v 0 || pay n P U R x y u v 100 ||
    pay n P U R x y u v p || pay n P U R x y u v (p+1)

theorem mix_ok (hn : 0 < n) (sm : M ≤ U)
    (low : scale n*(4*M) ≤ scale n*x+u*D)
    (high : scale n*(4*M) ≤ scale n*y+v*D)
    (pass : mix n P U R x y u v = true) : P+4*M ≤ R+D := by
  simp only [mix,Bool.or_eq_true] at pass
  rcases pass with ((p|p)|p)|p <;> exact pay_ok hn sm low high p

def plain (n W e : ℕ) := W*(n+1)-W*e
def raised (n W e : ℕ) := W*(n+4)+168-W*e

def gate (n h s P W e L : ℕ) :=
  let C := SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)
  let T := raised n W e
  signed n s && signed n h &&
    mix n P (plain n W e) (4*(SmallHeight.pairs n+1+(n-1)/4))
      (2*T+2*L+overhead n s 7) (2*T+2*C+overhead n h 7)
      (rate n s) (rate n h)

def row (n h : ℕ) :=
  gate n h 8 (WorstPoint.Gram.base n 8+4*n) (36+h) 6 0 &&
  gate n h 7 (WorstPoint.Gram.base n 7+4) (32+h) 6 0 &&
  gate n h 7 (regularCap n 7+4) (30+h) 0 (n-2)

def heights (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => row n (7+i) && heights n i

def boards : ℕ → Bool
  | 0 => true
  | i+1 => heights (294+i) 9 && boards i

private theorem rows_ok {j : ℕ} (hl : 7 ≤ h) (hu : h < 7+j)
    (ok : heights n j = true) : row n h = true := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [heights,Bool.and_eq_true] at ok
    by_cases eq : h = 7+i
    · exact eq.symm ▸ ok.1
    exact ih (by omega) ok.2

private theorem boards_ok {j : ℕ} (hl : 294 ≤ n) (hu : n < 294+j)
    (ok : boards j = true) : heights n 9 = true := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [boards,Bool.and_eq_true] at ok
    by_cases eq : n = 294+i
    · exact eq.symm ▸ ok.1
    exact ih (by omega) ok.2

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in
theorem checked : boards 6 = true := by decide +kernel

theorem table (hl : 294 ≤ n) (hu : n ≤ 299) (lo : 7 ≤ h) (hi : h ≤ 15) :
    (gate n h 8 (WorstPoint.Gram.base n 8+4*n) (36+h) 6 0 = true ∧
     gate n h 7 (WorstPoint.Gram.base n 7+4) (32+h) 6 0 = true) ∧
     gate n h 7 (regularCap n 7+4) (30+h) 0 (n-2) = true := by
  have z := rows_ok lo (by omega : h < 7+9)
    (boards_ok hl (by omega : n < 294+6) checked)
  simpa only [row,Bool.and_eq_true] using z

end
end Conjectures.Erdos272.Middle.SevenBridge
