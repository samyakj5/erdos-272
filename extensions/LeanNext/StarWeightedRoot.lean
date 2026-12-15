module

public import LeanNext.StarWeightedClip

/-!
paper/tex/pairs.tex, Proposition pairs-pre and (eq:pairs-window).
Check bare and pure prices for any multiplier. The cells with l+r=t
are tested at width t only, then the monotone row caps apply at every
larger width within the checked range.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWeightedRoot
open StarSplit (Pass allFrom checked)
noncomputable section

def cell (u : ℕ) (bare pureFee : ℕ → ℕ) (w l : ℕ) : Bool :=
  let r := w-l
  let loss := 100 * StarIntervalTable.packedRoot StarEntries.roots l r
  decide (u * StarLow.bareCells l r ≤ bare w + loss ∧
          u * StarWidths.cellsAt 0 l r ≤ pureFee w + loss)

def row (W u : ℕ) (bare pureFee : ℕ → ℕ) (w : ℕ) : Bool :=
  decide (w ≤ W ∧ bare (w-1) ≤ bare w ∧ pureFee (w-1) ≤ pureFee w) &&
    allFrom (cell u bare pureFee w) 0 (w+1)

variable {W u a w l r : ℕ} {bare pureFee : ℕ → ℕ}

theorem mono (checks : Pass (row W u bare pureFee) 0 (W+1)) (ha : a ≤ w) (hw : w ≤ W) :
    bare a ≤ bare w ∧ pureFee a ≤ pureFee w := by
  induction w, ha using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ i _ ih =>
    have step := checks (i+1) (Nat.zero_le _) (Nat.lt_succ_of_le hw)
    rw [row,Bool.and_eq_true,decide_eq_true_eq] at step
    obtain ⟨hb,hp⟩ := ih (by omega)
    exact ⟨hb.trans step.1.2.1,hp.trans step.1.2.2⟩

theorem bounds (top : W ≤ 174) (checks : Pass (row W u bare pureFee) 0 (W+1))
    (hw : w ≤ W) (hlr : l+r ≤ w) :
    u * StarLow.bareCells l r ≤ bare w + 100 * StarInterval.rootPrice w l r ∧
    u * StarWidths.cellsAt 0 l r ≤ pureFee w + 100 * StarInterval.rootPrice w l r := by
  have cut := checks (l+r) (Nat.zero_le _) (Nat.lt_succ_of_le (hlr.trans hw))
  rw [row,Bool.and_eq_true] at cut
  have value := checked cut.2 le_rfl l (Nat.zero_le _) (by omega)
  simp only [cell,show l+r-l = r by omega,decide_eq_true_eq] at value
  rw [StarWeightedClip.root_eq (hw.trans top) hlr] at value
  obtain ⟨hb,hp⟩ := mono checks hlr hw
  exact ⟨value.1.trans (Nat.add_le_add_right hb _),value.2.trans (Nat.add_le_add_right hp _)⟩

theorem bareOK (top : W ≤ 174) (checks : Pass (row W u bare pureFee) 0 (W+1)) :
    ∀ w l r : ℕ, w ≤ W → l+r ≤ w →
      (u:ℤ) * (StarLow.bareCells l r : ℤ) - 100 * (StarInterval.rootPrice w l r : ℤ) ≤
        bare w := by
  intro w l r hw hlr
  have := (bounds top checks hw hlr).1
  rw [← Nat.cast_mul]
  omega

theorem pureOK (top : W ≤ 174) (checks : Pass (row W u bare pureFee) 0 (W+1)) :
    ∀ w l r : ℕ, w ≤ W → l+r ≤ w → 1 ≤ r →
      StarLow.root u w l r 1 ≤ pureFee w := by
  intro w l r hw hlr _
  have := (bounds top checks hw hlr).2
  unfold StarLow.root
  rw [show ((1:ℤ)-1).toNat = 0 by decide,← Nat.cast_mul]
  omega

end
end Conjectures.Erdos272.Middle.StarWeightedRoot
