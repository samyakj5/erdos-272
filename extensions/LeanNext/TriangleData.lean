module

public import LeanNext.TriangleGrid

/-!
The finite part of the triangle case in prop:pairs-pre,
paper/tex/pairs.tex lines 575–597. All board positions are represented
by four nonnegative integers l, a, b, r, where a,b are positive gaps.

At step one the grid bound plus a*b is at most
(1+l+a)*(1+b+r) ≤ floor((m+2)²/4). Thus only gap products up to
the unrestricted excess need checking. Discard incompatible steps,
then test the middle position before evaluating all the grid costs.
The possible deduction is deliberately restricted to three units
at a pair of gap two, with room for at least two endpoint deletions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriangleData
open Finset
open scoped BigOperators
noncomputable section

def price (m : ℕ) : ℕ := (m+1)*m/2 + 1 + m/4

def peak (m : ℕ) : ℕ := (m+2)*(m+2)/4

def middle (l a b r : ℕ) : ℕ := (1+(l+a))*(1+(b+r))

def ticket (l a b r : ℕ) : ℕ :=
  if a = 2 ∧ 2 ≤ b+r then 3 else if b = 2 ∧ 2 ≤ l+a then 3 else 0

def grid (l r u d : ℕ) : ℕ :=
  (1+l/d)*(1+r/d) - (if u = d then 1 else 0)

def step (m l a b r d : ℕ) : ℕ :=
  min (TriangleCost.cap (m/d))
    (if a%d = 0 then
       if b%d = 0 then grid l (b+r) a d + grid (l+a) r b d - grid l r (a+b) d
       else grid l (b+r) a d
     else if b%d = 0 then grid (l+a) r b d
     else if (a+b)%d = 0 then grid l r (a+b) d
     else 0)

def coarse (m a b d : ℕ) : ℕ :=
  if a%d = 0 ∨ b%d = 0 ∨ (a+b)%d = 0 then TriangleCost.cap (m/d) else 0

/-- Sum only steps 2 through j+1. -/
def tail (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tail f j + f (j+2)

def total (m l a b r : ℕ) : ℕ :=
  let f := step m l a b r
  f 1 + tail f (m/2-1)

def radius (m : ℕ) : ℕ :=
  peak m + tail (fun d => TriangleCost.cap (m/d)) (m/2-1) + 3*m - price m

def each (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => each f j && f j

def position (m a b t l : ℕ) : Bool :=
  let r := m-a-b-l
  decide (middle l a b r + t + 3*m ≤ price m + a*b) ||
    decide (total m l a b r + 3*m ≤ price m + ticket l a b r)

def gaps (m a b : ℕ) : Bool :=
  let t := tail (coarse m a b) (m/2-1)
  decide (peak m + t + 3*m ≤ price m + a*b) ||
    each (position m a b t) (m-a-b+1)

def test (m : ℕ) : Bool :=
  each (fun i =>
    let a := i+1
    each (fun j => gaps m a (j+1)) (min (m-a) (radius m / a))) (min m (radius m))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first : test 21 = true := by decide +kernel

theorem each_at {i j : ℕ} {f : ℕ → Bool} (pass : each f j = true) (index : i < j) :
    f i = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [each,Bool.and_eq_true] at pass
    by_cases e : i = j
    · subst i
      exact pass.2
    exact ih pass.1 (by omega)

def batch (s c : ℕ) : Bool := each (fun j => test (s+j)) c

private theorem batch_at {m s c : ℕ} (pass : batch s c = true) (lo : s ≤ m) (hi : m < s+c) :
    test m = true := by
  unfold batch at pass
  have h : test (s+(m-s)) = true := each_at (i := m-s) pass (by omega)
  rw [show s+(m-s) = m by omega] at h
  exact h

section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem second : batch 22 2 = true := by decide +kernel
private theorem third : batch 24 3 = true := by decide +kernel
private theorem fourth : batch 27 4 = true := by decide +kernel
private theorem fifth : batch 31 5 = true := by decide +kernel
private theorem sixth : batch 36 7 = true := by decide +kernel
private theorem last : batch 43 8 = true := by decide +kernel

end

theorem board_pass {m : ℕ} (lo : 21 ≤ m) (hi : m ≤ 50) : test m = true := by
  by_cases h₁ : m = 21
  · rw [h₁]
    exact first
  by_cases h₂ : m < 24
  · exact batch_at second (by omega) (by omega)
  by_cases h₃ : m < 27
  · exact batch_at third (by omega) (by omega)
  by_cases h₄ : m < 31
  · exact batch_at fourth (by omega) (by omega)
  by_cases h₅ : m < 36
  · exact batch_at fifth (by omega) (by omega)
  by_cases h₆ : m < 43
  · exact batch_at sixth (by omega) (by omega)
  exact batch_at last (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.TriangleData
