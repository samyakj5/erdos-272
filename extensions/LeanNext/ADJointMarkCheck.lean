module

public import LeanNext.ADJointBoth

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped and lem:pairs-graph.
The total exterior allowance is at most fifteen when the interval
length is at most fifty-five. Most gaps allow independent margins.
Only the larger divisor counts need the sum of the margins. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

namespace Conjectures.Erdos272.Middle.ADJointMarkCheck
open Finset WorstPoint CoverGraph ReserveGrid
open ADJointMarks (cost)
open ADJointBoth (Pass)
open StarIntervalTable (scan scan_sound scan_block)
noncomputable section

def test (g : ℕ) :=
  scan (fun j => decide (cost g j ((82-g)/2) ≤ 7 ∧ cost g j (82-g) ≤ 8)) (55-g) ||
    scan (fun l => scan (fun r =>
      decide (cost g l ((82-g)/2) + cost g r (82-g) ≤ 15)) (55-g-l)) (55-g)

def checks (i m : ℕ) := scan (fun j => test (i+j)) m

private theorem a : checks 0 18 = true := by decide +kernel
private theorem b : checks 18 6 = true := by decide +kernel
private theorem c : checks 24 6 = true := by decide +kernel
private theorem d : checks 30 6 = true := by decide +kernel
private theorem e : checks 36 6 = true := by decide +kernel
private theorem f : checks 42 13 = true := by decide +kernel

theorem valid : Pass 55 15 := by
  intro g l r h
  have ok : test g = true := by
    by_cases ha : g < 18
    · exact scan_block (f := test) a (by omega) (by omega)
    by_cases hb : g < 24
    · exact scan_block (f := test) b (by omega) (by omega)
    by_cases hc : g < 30
    · exact scan_block (f := test) c (by omega) (by omega)
    by_cases hd : g < 36
    · exact scan_block (f := test) d (by omega) (by omega)
    by_cases he : g < 42
    · exact scan_block (f := test) e (by omega) (by omega)
    exact scan_block (f := test) f (by omega) (by omega)
  rw [test,Bool.or_eq_true] at ok
  rcases ok with simple | joint
  · have := of_decide_eq_true (scan_sound simple (show l < 55-g by omega))
    have := of_decide_eq_true (scan_sound simple (show r < 55-g by omega))
    omega
  have atLeft := scan_sound joint (show l < 55-g by omega)
  have atBoth := scan_sound atLeft (show r < 55-g-l by omega)
  exact of_decide_eq_true atBoth

end
end Conjectures.Erdos272.Middle.ADJointMarkCheck
