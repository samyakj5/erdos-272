module

public import Conjectures.Erdos272.DescentReg

/-! An absolute regular budget for the intermediate boards. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

def fourHundredCheckBase (k c N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let n := N+j
      decide (1000*regularCap n k + c*n ≤ 1672*n^2) && fourHundredCheckBase k c N j

theorem fourHundredBase_sound {j k c N n : ℕ} (hc : fourHundredCheckBase k c N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    1000*regularCap n k + c*n ≤ 1672*n^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [fourHundredCheckBase,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le (by omega : n ≤ N+j) with he|he
    · subst n
      exact of_decide_eq_true hc.1
    exact ih hc.2 he

set_option maxRecDepth 80000 in
set_option maxHeartbeats 42000000 in
theorem fourHundred_regular_check : fourHundredCheckBase 3 0 400 50 = true := by decide +kernel

variable {c : ℤ}

theorem Witness.regular400 (w : Witness F n c B) (hn : 400 ≤ n) (hu : n ≤ 449) :
    4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1672*n^2 := by
  have hs := w.bare_mill_cap
  have hv := fourHundredBase_sound fourHundred_regular_check hn (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272




