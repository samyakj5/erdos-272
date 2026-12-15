module

public import LeanNext.StarLow
public import LeanNext.StarCertified

/-!
Prices for the small-board star comparison. The same primitive table
prices the two single-root cases and the mixed case. The latter uses
the full width-174 support certificate. Its endpoint comparison
retains only bounds on the sum and maximum of the active widths.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarLowSheet
open Finset ReserveGrid PairWindow
noncomputable section

variable {w m h l r i j : ℕ} {α p q β cap : ℤ}

private theorem rootReady : StarIntervalTable.RootReady StarEntries.N StarEntries.roots :=
  fun r hr => StarEntries.Cert.allPrimitive r (Nat.zero_le r) (Nat.lt_succ_of_le hr)

private theorem tableReady : StarIntervalTable.Ready StarEntries.N StarEntries.table :=
  ⟨by decide +kernel, fun t ht =>
    StarEntries.Cert.allIntervals t (Nat.zero_le t) (Nat.lt_succ_of_le ht)⟩

private abbrev loss := StarSplit.dataLoss StarEntries.D

private theorem safe : StarWidths.Safe 174 loss := StarSheet.safe tableReady rootReady

private theorem prices : StarBoxes.Bounds StarEntries.sheet loss := by
  refine StarBoxes.prefix_bounds ?_ ?_
  · intro a b s t
    exact StarSplit.prefix_le StarEntries.Cert.allMonotone
  intro a b
  exact StarSplit.price (D := StarEntries.D) (H := StarEntries.hull) (S := StarEntries.sheet)
    StarEntries.Cert.allSupporting StarEntries.Cert.allClips StarEntries.Cert.allWidths

open StarInterval in
private theorem side (hl : l ≤ 574) : Plane.atCell l l / 2 = same 0 l := by
  rw [Plane.verified Plane.checked hl hl, same, rectangle_eq]
  simp only [Plane.pref, ordered, stripe, Nat.zero_add]

/-- Equality here is important. A lower bound on the true primitive count
alone does not give a comparison to the root charge in StarLow.Certified. -/
private theorem root_eq (hw : w ≤ 98) (hlr : l+r ≤ w) :
    loss.root l r = StarInterval.rootPrice w l r := by
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  change StarIntervalTable.packedRoot StarEntries.roots l r = _
  rw [StarInterval.rootPrice,ite_eq_left hlr]
  change _ = StarInterval.same 0 l + StarInterval.same 0 r + Plane.pref l r
  rw [StarIntervalTable.packedRoot_eq rootReady l r (show l+r ≤ 174 by omega),
    StarIntervalTable.root,side hl,side hr,Plane.verified Plane.checked hl hr]

private theorem trim (hij : i ≤ j) (hj : j < r) :
    StarWidths.cellsAt j l r ≤ StarWidths.cellsAt i l r := by
  rcases eq_or_lt_of_le hij with he|hlt
  · rw [he]
  have hm := Nat.mul_le_mul_left (l+1) (show r-j+1 ≤ r-i by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold StarWidths.cellsAt
  split_ifs <;> omega

private theorem less_root (hw : w ≤ 98) (hlr : l+r ≤ w)
    (ha : 1 ≤ α) (hp : α ≤ p) (hr : p ≤ (r:ℤ)) :
    StarLow.root 105 w l r p ≤ StarWidths.base loss 105 (p-α).toNat l r := by
  unfold StarLow.root StarWidths.base
  rw [root_eq hw hlr]
  have ht := trim (i := (p-α).toNat) (j := (p-1).toNat) (l := l) (r := r)
    (by omega) (by omega)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (Int.natCast_nonneg _)) le_rfl

private theorem visitor_le :
    StarLow.visitor 105 m 0 α p q β ≤
      StarWidths.volume 105 (p-α).toNat (β-q).toNat -
        100 * (StarLow.activeCount α p q β : ℤ) := by
  unfold StarLow.visitor
  have h := mul_nonneg (show (0:ℤ) ≤ (↑(105:ℕ):ℤ)-100 by omega)
    (Int.natCast_nonneg (StarLow.shorts m p q))
  omega

set_option maxHeartbeats 800000 in
private theorem window (hw : w ≤ 98) (ha : 1 ≤ α) (hp : α ≤ p)
    (hq : p < q) (hb : q ≤ β) (high : β ≤ (w:ℤ))
    (bound : StarWidths.Price loss 174 105 (p-α).toNat (β-q).toNat cap) :
    StarLow.WindowPrice 105 w w m 0 α p q β p cap := by
  have top : β ≤ (↑(174:ℕ):ℤ) := by omega
  have count : primitiveCount (active α p q β) = StarLow.activeCount α p q β :=
    StarInterval.active_exact ha hp hq.le hb
  have away := visitor_le (m := m) (α := α) (p := p) (q := q) (β := β)
  constructor
  · have h := safe.whole α p q β ha hp hq.le hb top
    rw [count] at h
    have := bound.empty
    omega
  intro l r _ hlr hr _
  have visible := bound.visible ((r:ℤ)-q).toNat (by omega) l r (by omega)
    (by omega) (by omega)
  have refund := safe.clipped α p q β r ha hp hq.le hb top hr
  have clipped : primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) =
      StarLow.activeCount α p q (min β (r:ℤ)) :=
    StarInterval.clipped_exact ha hp hq.le hb hr
  rw [show (β-max q (r:ℤ)).toNat = (β-q).toNat - ((r:ℤ)-q).toNat by omega,
    count,clipped] at refund
  have pay := less_root hw hlr ha hp hr
  omega

def mixed (w m h : ℕ) : ℕ :=
  if h+1 ≤ w ∧ m ≤ w then StarEntries.sheet.cap (w-1-h) (w-m) else 0

private theorem mixed_bound (hw : w ≤ 98) (hh : 1 ≤ h)
    (feas : Feasible m w α p q β p) (sep : (h:ℤ) ≤ q-p) :
    StarLow.WindowPrice 105 w w m 0 α p q β p (mixed w m h : ℤ) := by
  obtain ⟨ha,hp,_,_,hb,high,first,last⟩ := feas
  have fit : h+1 ≤ w ∧ m ≤ w := by omega
  rw [mixed,ite_eq_left fit]
  apply window hw ha hp (by omega) hb high
  have top : StarEntries.sheet.top = 174 := rfl
  exact prices (w-1-h) (w-m) _ _ (by omega) (by omega) (by omega) (by omega)

def bare (w : ℕ) :=
  if w < 2 then 0 else if w < 3 then 5 else if w < 4 then 15 else
  if w < 8 then 130 else if w < 12 then 210 else 330

def pureFee (w : ℕ) :=
  if w < 2 then 0 else if w < 3 then 5 else if w < 4 then 15 else 25

def weights : List ℕ := [105]

def sheet (u : ℕ) : StarLow.Sheet := ⟨98,u,bare,pureFee,mixed⟩

private def paid (l r w : ℕ) : Bool :=
  let z := 100 * StarIntervalTable.packedRoot StarEntries.roots l r
  decide (105 * StarLow.bareCells l r ≤ bare w + z ∧
          105 * StarWidths.cellsAt 0 l r ≤ pureFee w + z)

private def row (w : ℕ) : Bool :=
  StarIntervalTable.scan (fun l => paid l (w-l) w) (w+1)

theorem bare_mono : Monotone bare := by
  intro i j hij
  unfold bare
  split_ifs <;> omega

theorem pureFee_mono : Monotone pureFee := by
  intro i j hij
  unfold pureFee
  split_ifs <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows : StarSplit.Pass row 0 99 := by
  have h : StarSplit.allFrom row 0 99 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

private theorem price_root
    (hw : w ≤ 98) (hlr : l+r ≤ w) :
    105 * StarLow.bareCells l r ≤ bare w + 100 * StarInterval.rootPrice w l r ∧
    105 * StarWidths.cellsAt 0 l r ≤ pureFee w + 100 * StarInterval.rootPrice w l r := by
  have hs := rows (l+r) (Nat.zero_le _) (by omega)
  unfold row at hs
  have he := StarIntervalTable.scan_sound hs (show l < l+r+1 by omega)
  rw [show l+r-l = r by omega] at he
  simp only [paid,decide_eq_true_eq] at he
  have hp : StarIntervalTable.packedRoot StarEntries.roots l r = StarInterval.rootPrice w l r :=
    root_eq hw hlr
  rw [hp] at he
  have hb := bare_mono hlr
  have hf := pureFee_mono hlr
  omega

theorem certified {u : ℕ} (hu : weights.contains u = true) : StarLow.Certified (sheet u) := by
  have eq : u = 105 := by simpa [weights] using hu
  subst u
  constructor
  · exact show 100 ≤ (105 : ℕ) by decide
  · intro w l r hw hlr
    change (↑(105:ℕ):ℤ) * (StarLow.bareCells l r : ℤ) -
      100 * (StarInterval.rootPrice w l r : ℤ) ≤ (bare w : ℤ)
    rw [← Nat.cast_mul]
    have := (price_root hw hlr).1
    omega
  · intro w l r hw hlr _
    change (↑(105:ℕ):ℤ) * (StarWidths.cellsAt 0 l r : ℤ) -
      100 * (StarInterval.rootPrice w l r : ℤ) ≤ (pureFee w : ℤ)
    rw [← Nat.cast_mul]
    have := (price_root hw hlr).2
    omega
  intro w m h hw _ hh α p q β feas sep
  exact mixed_bound hw hh feas sep

end
end Conjectures.Erdos272.Middle.StarLowSheet
