module

public import LeanNext.SevenBridgeShort

/-!
Exact short-member thresholds for Proposition lg:seven on the last six
boards. Each height is included up to 15 and k ranges from 8 through 14.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint
open scoped Classical
noncomputable section

def cutoff (k h : ℕ) :=
  if k = 8 then (if h ≤ 9 then 7 else 6)
  else if k = 9 then (if h ≤ 13 then 6 else 5)
  else if k = 10 then (if h = 10 then 6 else 5)
  else if k = 11 ∨ (k = 12 ∧ h ≤ 14) then 5
  else 4

theorem cutoff_le (k h : ℕ) : cutoff k h ≤ 7 := by
  unfold cutoff
  split_ifs <;> decide

def allHeights (n k : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => shortGate n k (k+i) (cutoff k (k+i)) && allHeights n k i

def allSeconds (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => allHeights n (8+i) (8-i) && allSeconds n i

def allBoards : ℕ → Bool
  | 0 => true
  | i+1 => allSeconds (294+i) 7 && allBoards i

variable {n k h j : ℕ}

private theorem heights_pass (lo : k ≤ h) (hi : h < k+j) (pass : allHeights n k j = true) :
    shortGate n k h (cutoff k h) = true := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [allHeights,Bool.and_eq_true] at pass
    by_cases eq : h = k+i
    · exact eq.symm ▸ pass.1
    exact ih (by omega) pass.2

private theorem seconds_pass (lo : 8 ≤ k) (hi : k < 8+j) (pass : allSeconds n j = true) :
    allHeights n k (16-k) = true := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [allSeconds,Bool.and_eq_true] at pass
    by_cases eq : k = 8+i
    · rw [eq,show 16-(8+i) = 8-i by omega]
      exact pass.1
    exact ih (by omega) pass.2

private theorem all_pass (lo : 294 ≤ n) (hi : n < 294+j) (pass : allBoards j = true) :
    allSeconds n 7 = true := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [allBoards,Bool.and_eq_true] at pass
    by_cases eq : n = 294+i
    · exact eq.symm ▸ pass.1
    exact ih (by omega) pass.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
theorem checked_short : allBoards 6 = true := by decide +kernel

theorem short {F : Family} {B Y S : Block} {c u : ℤ}
    (w : Witness F n c B) (r : Second F c u Y) (order : Y.card ≤ B.card)
    (low : 8 ≤ Y.card) (top : Y.card ≤ 14) (height : B.card ≤ 15)
    (lo : 294 ≤ n) (hi : n ≤ 299) (hs : S ∈ F)
    (small : S.card ≤ cutoff Y.card B.card) : F.card ≤ szabo n := by
  have first := all_pass lo (by omega : n < 294+6) checked_short
  have second := seconds_pass low (by omega : Y.card < 8+7) first
  have third := heights_pass order (by omega : B.card < Y.card+(16-Y.card)) second
  have cap := cutoff_le Y.card B.card
  exact short_gate w r order hs small (by omega) cap low (by omega) hi third

end
end Conjectures.Erdos272.Middle.SevenBridge
