module

public import LeanNext.StarLow
public import LeanNext.StarWindowScan

/-!
paper/tex/pairs.tex, Proposition pairs-pre, (eq:pairs-window).
For the smaller boards one can check the through charge directly
at a chosen multiplier. Each triple (p,r,l) visits just one cell of
the clipped table. The initial entry also covers all r at most q.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWeightedClip
open ReserveGrid PairWindow
open StarSplit (Pass allFrom checked)
noncomputable section

abbrev Clip := ℕ → ℕ → ℕ

def band (u W : ℕ) (clip : Clip) (p r : ℕ) : Bool :=
  let v := clip (p-1) (r-p-1)
  decide (v ≤ clip (p-1) 0) &&
    allFrom (fun l => decide (StarSplit.offset + u * StarWidths.cellsAt (p-1) l r ≤
      v + 100 * StarIntervalTable.packedRoot StarEntries.roots l r)) 0 (W-r+1)

def row (u W : ℕ) (clip : Clip) (p : ℕ) : Bool :=
  allFrom (band u W clip p) p (W-p+1)

variable {u W w l r : ℕ} {clip : Clip}

theorem checked_cell {p : ℕ} (hc : Pass (row u W clip) 1 W)
    (hp : 1 ≤ p) (small : p < W) (hr : p ≤ r) (hlr : l+r ≤ W) :
    clip (p-1) (r-p-1) ≤ clip (p-1) 0 ∧
    StarSplit.offset + u * StarWidths.cellsAt (p-1) l r ≤ clip (p-1) (r-p-1) +
      100 * StarIntervalTable.packedRoot StarEntries.roots l r := by
  have h := hc p hp small
  unfold row at h
  have hb := checked h le_rfl r hr (by omega)
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at hb
  exact ⟨hb.1,of_decide_eq_true (checked hb.2 le_rfl l (Nat.zero_le _) (by omega))⟩

private theorem rootReady : StarIntervalTable.RootReady StarEntries.N StarEntries.roots :=
  fun r hr => StarEntries.Cert.allPrimitive r (Nat.zero_le r) (Nat.lt_succ_of_le hr)

open StarInterval in
private theorem side (hl : l ≤ 574) : Plane.atCell l l / 2 = same 0 l := by
  rw [Plane.verified Plane.checked hl hl, same, rectangle_eq]
  simp only [Plane.pref, ordered, stripe, Nat.zero_add]

theorem root_eq (hw : w ≤ 174) (hlr : l+r ≤ w) :
    StarIntervalTable.packedRoot StarEntries.roots l r = StarInterval.rootPrice w l r := by
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  rw [StarInterval.rootPrice,ite_eq_left hlr]
  change _ = StarInterval.same 0 l + StarInterval.same 0 r + Plane.pref l r
  rw [StarIntervalTable.packedRoot_eq rootReady l r (show l+r ≤ 174 by omega),
    StarIntervalTable.root,side hl,side hr,Plane.verified Plane.checked hl hr]

theorem through {p q : ℤ} (top : W ≤ 174) (hc : Pass (row u W clip) 1 W)
    (hw : w ≤ W) (hlr : l+r ≤ w) (hp : 1 ≤ p) (hq : p < q) (high : q ≤ (W:ℤ))
    (hr : p ≤ (r:ℤ)) :
    StarLow.root u w l r p + (StarSplit.offset : ℤ) ≤
      (clip (p.toNat-1) (StarWindowScan.index p.toNat q.toNat (max q.toNat r)) : ℤ) := by
  obtain ⟨first,charge⟩ := checked_cell (p := p.toNat) hc
    (by omega) (by omega) (by omega) (hlr.trans hw)
  have cap : clip (p.toNat-1) (r-p.toNat-1) ≤
      clip (p.toNat-1) (StarWindowScan.index p.toNat q.toNat (max q.toNat r)) := by
    unfold StarWindowScan.index
    split
    · exact first
    next ne =>
      rw [show max q.toNat r = r by omega]
  rw [root_eq (hw.trans top) hlr] at charge
  unfold StarLow.root
  rw [show (p-1).toNat = p.toNat-1 by omega,← Nat.cast_mul]
  omega

end
end Conjectures.Erdos272.Middle.StarWeightedClip
