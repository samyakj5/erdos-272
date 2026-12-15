module

public import LeanNext.StarWeightedScan
public import LeanNext.StarWeightedClip

/-!
Keep both inner endpoints of a mixed window. For fixed p and q the
earlier sweep is unchanged. Only the output table now depends on the
actual pair, with monotonicity in the width and the minimum size.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarGapExtra
open StarSplit (Pass allFrom checked)
open StarWindowScan (active index)
noncomputable section

abbrev Raw := ℕ → ℕ → ℕ → ℕ → ℕ

def monoAt (T : Raw) (w : ℕ) : Bool :=
  allFrom (fun p => allFrom (fun q =>
    allFrom (fun m => decide (T (w-1) m p q ≤ T w m p q ∧ T w (m+1) p q ≤ T w m p q))
      1 (min q (w-p+1))) (p+1) (w-p)) 1 (w-1)

def pairTable (T : Raw) (p q : ℕ) : StarWindowGrid.Cap := fun b m _ => T b m p q

def row (T : Raw) (W u : ℕ) (clip : StarWeightedClip.Clip) (p : ℕ) : Bool :=
  allFrom (fun a => allFrom (fun q =>
    StarWeightedScan.scan (pairTable T p q) u clip a p q (W-q+1) q StarSplit.offset)
      (p+1) (W-p)) 1 p

variable {T : Raw} {W w u a p q b m s : ℕ} {clip : StarWeightedClip.Clip}

theorem bound (pass : Pass (row T W u clip) 1 W)
    (ha : 1 ≤ a) (hp : a ≤ p) (hq : p < q) (hb : q ≤ b) (hw : b ≤ W) :
    ∃ E : ℕ, StarSplit.offset ≤ E ∧
      (∀ j : ℕ, q ≤ j → j ≤ b →
        clip (p-1) (index p q j) + 100*active a p q j ≤ E) ∧
      u*((p-a+1)*(b-q+1)) + E ≤
        StarSplit.offset + 100*active a p q b + T b (min (q-a+1) (b-p+1)) p q := by
  have test := pass p (ha.trans hp) (by omega)
  unfold row at test
  have left := checked test le_rfl a ha (by omega)
  have right : StarWeightedScan.scan (pairTable T p q) u clip a p q
      (W-q+1) q StarSplit.offset = true :=
    checked left le_rfl q (by omega) (by omega)
  exact StarWeightedScan.scan_bound right le_rfl (fun _ _ _ => by omega) hb (by omega)

private theorem neighbors (mon : Pass (monoAt T) 1 (W+1))
    (hp : 1 ≤ p) (hq : p < q) (hb : q ≤ w) (hw : w ≤ W)
    (hm : 1 ≤ m) (hs : m ≤ min q (w-p+1)) :
    T (w-1) m p q ≤ T w m p q ∧ T w (m+1) p q ≤ T w m p q := by
  have test := mon w (by omega) (by omega)
  unfold monoAt at test
  have lhs := checked test le_rfl p hp (by omega)
  have rhs := checked lhs le_rfl q (by omega) (by omega)
  exact of_decide_eq_true (checked rhs le_rfl m hm (by omega))

theorem mono (mon : Pass (monoAt T) 1 (W+1))
    (hp : 1 ≤ p) (hq : p < q) (hb : q ≤ b) (hbw : b ≤ w) (hw : w ≤ W)
    (hm : 1 ≤ m) (hms : m ≤ s) (hs : s ≤ min q (b-p+1)) :
    T b s p q ≤ T w m p q := by
  apply le_trans (b := T b m p q)
  · induction s, hms using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have step := (neighbors mon hp hq hb (hbw.trans hw) (hm.trans hj) (by omega)).2
      exact step.trans (ih (by omega))
  induction w, hbw using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have step := (neighbors mon hp hq (show q ≤ j+1 by omega) hw hm (by omega)).1
    exact (ih (by omega)).trans step

end
end Conjectures.Erdos272.Middle.StarGapExtra
