module

public import LeanNext.StarSplit

/-!
paper/tex/pairs.tex, Proposition pairs-pre and (eq:pairs-window).
An exact window ending at b has largest admissible minimum size s
and gap d. Its checked cap at (b,s,d) covers every larger board width
and every smaller size and gap. Check only neighboring entries in the
three directions. No assumed monotonicity of the data is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWindowGrid
open StarSplit (Pass allFrom checked)
noncomputable section

abbrev Cap := ℕ → ℕ → ℕ → ℕ

def cell (T : Cap) (w m h : ℕ) : Bool :=
  let k := T w m h
  decide (T (w-1) m h ≤ k ∧ T w (m+1) h ≤ k ∧ T w m (h+1) ≤ k)

def monoAt (T : Cap) (W w : ℕ) : Bool :=
  allFrom (fun m => allFrom (cell T w m) 1 W) 1 W

variable {T : Cap} {W b w m s h d : ℕ}

theorem local_bounds (checks : Pass (monoAt T W) 1 (W+1))
    (lw : 1 ≤ w) (hw : w ≤ W) (lm : 1 ≤ m) (hm : m ≤ W) (lh : 1 ≤ h) (hh : h ≤ W) :
    T (w-1) m h ≤ T w m h ∧ T w (m+1) h ≤ T w m h ∧ T w m (h+1) ≤ T w m h := by
  have row := checks w lw (Nat.lt_succ_of_le hw)
  unfold monoAt at row
  have line := checked row le_rfl m lm (by omega)
  have entry := checked line le_rfl h lh (by omega)
  unfold cell at entry
  exact of_decide_eq_true entry

theorem widen (checks : Pass (monoAt T W) 1 (W+1))
    (hbw : b ≤ w) (hw : w ≤ W)
    (lm : 1 ≤ m) (hm : m ≤ W) (lh : 1 ≤ h) (hh : h ≤ W) :
    T b m h ≤ T w m h := by
  induction w, hbw using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have step := (local_bounds checks (show 1 ≤ i+1 by omega) hw lm hm lh hh).1
    exact (ih (by omega)).trans step

theorem lower_size (checks : Pass (monoAt T W) 1 (W+1))
    (lw : 1 ≤ w) (hw : w ≤ W)
    (hm : 1 ≤ m) (hms : m ≤ s) (hs : s ≤ W) (lh : 1 ≤ h) (hh : h ≤ W) :
    T w s h ≤ T w m h := by
  induction s, hms using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have step := (local_bounds checks lw hw (hm.trans hi) (by omega) lh hh).2.1
    exact step.trans (ih (by omega))

theorem lower_gap (checks : Pass (monoAt T W) 1 (W+1))
    (lw : 1 ≤ w) (hw : w ≤ W) (lm : 1 ≤ m) (hm : m ≤ W)
    (hh : 1 ≤ h) (hhd : h ≤ d) (hd : d ≤ W) :
    T w m d ≤ T w m h := by
  induction d, hhd using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have step := (local_bounds checks lw hw lm hm (hh.trans hi) (by omega)).2.2
    exact step.trans (ih (by omega))

theorem mono (checks : Pass (monoAt T W) 1 (W+1))
    (hb : 1 ≤ b) (hbw : b ≤ w) (hw : w ≤ W)
    (hm : 1 ≤ m) (hms : m ≤ s) (hs : s ≤ W)
    (hh : 1 ≤ h) (hhd : h ≤ d) (hd : d ≤ W) :
    T b s d ≤ T w m h :=
  (widen checks hbw hw (hm.trans hms) hs (hh.trans hhd) hd).trans
    ((lower_size checks (hb.trans hbw) hw hm hms hs (hh.trans hhd) hd).trans
      (lower_gap checks (hb.trans hbw) hw hm (hms.trans hs) hh hhd hd))

end
end Conjectures.Erdos272.Middle.StarWindowGrid
