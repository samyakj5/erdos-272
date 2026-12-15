module

public import LeanNext.StarWindowScan

/-!
paper/tex/pairs.tex, Proposition pairs-pre, (eq:pairs-window).
At fixed left boundary and inner endpoints, sweep the right boundary
from q to W using a common multiplier and a supplied clip table.
The running maximum includes the empty through grid.
The q entry covers the whole first interval of through extents. Each
subsequent extent adds one new clipped price with its own refund.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWeightedScan
open StarWindowGrid (Cap)
noncomputable section

open StarWindowScan (active index)

/-- The arguments after the fixed window data are the number of
remaining entries, the current right boundary, and the maximum
through price already seen, including the common offset. -/
def scan (T : Cap) (u : ℕ) (clip : ℕ → ℕ → ℕ) (a p q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, b, E =>
    let refund := 100 * active a p q b
    let peak := max E (clip (p-1) (index p q b) + refund)
    decide (u*((p-a+1)*(b-q+1)) + peak ≤
      StarSplit.offset + refund + T b (min (q-a+1) (b-p+1)) (q-p)) &&
      scan T u clip a p q len (b+1) peak

/-- One fixed pivot p. The outer certificate checks these rows for
1 ≤ p < W. Within a row, a runs from 1 to p and q from p+1 to W. -/
def row (T : Cap) (W u : ℕ) (clip : ℕ → ℕ → ℕ) (p : ℕ) : Bool :=
  StarSplit.allFrom (fun a =>
    StarSplit.allFrom (fun q => scan T u clip a p q (W-q+1) q StarSplit.offset)
      (p+1) (W-p)) 1 p

variable {T : Cap} {W u a p q b : ℕ} {clip : ℕ → ℕ → ℕ}

/-- A successful scan certifies every boundary in its range. At the
chosen boundary the same accumulated price dominates all earlier
through contributions, even those belonging to shorter windows. -/
theorem scan_bound {len start E : ℕ}
    (pass : scan T u clip a p q len start E = true)
    (empty : StarSplit.offset ≤ E)
    (before : ∀ j : ℕ, q ≤ j → j < start →
      clip (p-1) (index p q j) + 100*active a p q j ≤ E)
    (lower : start ≤ b) (upper : b < start+len) :
    ∃ price : ℕ, StarSplit.offset ≤ price ∧
      (∀ j : ℕ, q ≤ j → j ≤ b →
        clip (p-1) (index p q j) + 100*active a p q j ≤ price) ∧
      u*((p-a+1)*(b-q+1)) + price ≤
        StarSplit.offset + 100*active a p q b + T b (min (q-a+1) (b-p+1)) (q-p) := by
  induction len generalizing start E with
  | zero => omega
  | succ len ih =>
    let peak := max E (clip (p-1) (index p q start) +
      100*active a p q start)
    change (decide (u*((p-a+1)*(start-q+1)) + peak ≤
      StarSplit.offset + 100*active a p q start +
        T start (min (q-a+1) (start-p+1)) (q-p)) &&
      scan T u clip a p q len (start+1) peak) = true at pass
    rw [Bool.and_eq_true] at pass
    have large : E ≤ peak := le_max_left _ _
    have seen (j : ℕ) (hj : q ≤ j) (hs : j ≤ start) :
        clip (p-1) (index p q j) + 100*active a p q j ≤ peak := by
      rcases eq_or_lt_of_le hs with he | lt
      · subst j
        exact le_max_right _ _
      exact (before j hj lt).trans large
    rcases eq_or_lt_of_le lower with he | lt
    · subst b
      exact ⟨peak,empty.trans large,seen,of_decide_eq_true pass.1⟩
    exact ih pass.2 (empty.trans large) (fun j hj hs => seen j hj (by omega))
      (by omega) (by omega)

theorem bound (pass : StarSplit.Pass (row T W u clip) 1 W)
    (ha : 1 ≤ a) (hp : a ≤ p) (hq : p < q) (hb : q ≤ b) (hw : b ≤ W) :
    ∃ E : ℕ, StarSplit.offset ≤ E ∧
      (∀ j : ℕ, q ≤ j → j ≤ b →
        clip (p-1) (index p q j) + 100*active a p q j ≤ E) ∧
      u*((p-a+1)*(b-q+1)) + E ≤
        StarSplit.offset + 100*active a p q b + T b (min (q-a+1) (b-p+1)) (q-p) := by
  have check := pass p (ha.trans hp) (by omega)
  unfold row at check
  have left := StarSplit.checked check le_rfl a ha (by omega)
  have right : scan T u clip a p q (W-q+1) q StarSplit.offset = true :=
    StarSplit.checked left le_rfl q (by omega) (by omega)
  exact scan_bound right le_rfl (fun _ _ _ => by omega) hb (by omega)

end
end Conjectures.Erdos272.Middle.StarWeightedScan
