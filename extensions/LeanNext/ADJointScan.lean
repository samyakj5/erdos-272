module

public import LeanNext.ADJointCell
public import LeanNext.ADFront

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Group the windows by the final position w, middle width z=q-p,
and the smaller of the exposed lengths a,b. Once these are fixed,
one minimum covers every permissible avoidance height. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointScan
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open ADNarrow (Chart)
open StarIntervalTable (scan scan_sound scan_block)
open scoped Classical BigOperators
noncomputable section

variable {D : Chart} {C : ℕ → ℕ → ℕ} {n h w z i a b d x y j L R g : ℕ}
variable {F : Family} {W : Block} {B : Finset ℕ} {c α p q β : ℤ}

/-- Each admissible height contributes an upper limit. The initial
constant is arbitrary, since only the comparison with an included
term is used. -/
def quota (C : ℕ → ℕ → ℕ) (w z : ℕ) : ℕ → ℕ
  | 0 => 1000000
  | k+1 =>
    if k < 5 then 1000000 else
      min (C w (k+1) + 15*UnequalHigh.pairCount (k-z+1)) (quota C w z k)

theorem quota_le (lo : 6 ≤ h) (hi : h ≤ i) :
    quota C w z i ≤ C w h + 15*UnequalHigh.pairCount (h-1-z+1) := by
  induction i with
  | zero => omega
  | succ k ih =>
    rw [quota,ite_eq_right (show ¬ k < 5 by omega)]
    rcases eq_or_lt_of_le hi with eq|lt
    · subst h
      exact min_le_left ..
    exact (min_le_right ..).trans (ih (by omega))

def monotone (C : ℕ → ℕ → ℕ) :=
  scan (fun w => scan (fun j => decide (C w (j+6) ≤ C (w+1) (j+6))) (w-5)) 46

theorem increase (ok : monotone C = true) (lo : 6 ≤ h) (span : h ≤ i)
    (bound : i ≤ w) (top : w ≤ 46) : C i h ≤ C w h := by
  induction w with
  | zero => omega
  | succ w ih =>
    rcases eq_or_lt_of_le bound with eq|lt
    · rw [eq]
    have col := scan_sound ok (show w < 46 by omega)
    have row := of_decide_eq_true (scan_sound col (show h-6 < w-5 by omega))
    rw [Nat.sub_add_cancel lo] at row
    exact (ih (by omega) (by omega)).trans row

def cell (D : Chart) (w z a b t : ℕ) :=
  ADJointCell.test D (w-z-1-a-b) a (w-b) b t

def stripe (D : Chart) (C : ℕ → ℕ → ℕ) (w z : ℕ) :=
  scan (fun i =>
    if z+i+1 < 6 then true else
      let t := quota C w z (z+i+1)
      scan (fun j => cell D w z i (i+j) t && cell D w z (i+j) i t) (w-z-2*i))
    ((w-z+1)/2)

def block (D : Chart) (C : ℕ → ℕ → ℕ) (w start len : ℕ) :=
  scan (fun j => stripe D C w (start+j)) len

def complete (D : Chart) (C : ℕ → ℕ → ℕ) (w : ℕ) := block D C w 0 w

structure Valid (D : Chart) (C : ℕ → ℕ → ℕ) : Prop where
  monotonic : monotone C = true
  paid : ∀ w, 6 ≤ w → w ≤ 46 → ∀ z < w, stripe D C w z = true

theorem complete_ok (ok : complete D C w = true) (hz : z < w) : stripe D C w z = true :=
  scan_block (f := stripe D C w) (start := 0) (len := w) ok (by omega) (by omega)

theorem block_ok {start len : ℕ} (ok : block D C w start len = true)
    (low : start ≤ z) (top : z < start+len) : stripe D C w z = true :=
  scan_block (f := stripe D C w) ok low top

theorem by_shape (ok : Valid D C) (gap : x+a+1+z = y) (size : y+b = w) (top : w ≤ 46)
    (fit : 6 ≤ z+min a b+1) :
    ADJointCell.test D x a y b (quota C w z (z+min a b+1)) = true := by
  have row := ok.paid w (by omega) top z (by omega)
  unfold stripe at row
  have h := scan_sound row (show min a b < (w-z+1)/2 by omega)
  rw [ite_eq_right (not_lt.mpr fit)] at h
  have pair := scan_sound h (show max a b-min a b < w-z-2*min a b by omega)
  rw [Bool.and_eq_true] at pair
  have eq : min a b+(max a b-min a b) = max a b := by omega
  rw [eq] at pair
  have chosen : cell D w z a b (quota C w z (z+min a b+1)) = true := by
    rcases le_total a b with le|le
    · rw [min_eq_left le,max_eq_right le] at pair
      rw [min_eq_left le]
      exact pair.1
    rw [min_eq_right le,max_eq_left le] at pair
    rw [min_eq_right le]
    exact pair.2
  rw [cell,show w-z-1-a-b = x by omega,show w-b = y by omega] at chosen
  exact chosen

set_option maxHeartbeats 1000000 in
theorem charge (ready : ADCommonPrice.Ready D 49) (ok : Valid D C)
    (win : Feasible h R α p q β p) (lo : 6 ≤ h) (hw : L+R ≤ w) (top : w ≤ 46) :
    corrected 115 h d L B α p q β p ≤ (C w h : ℤ) := by
  let x := (α-1).toNat
  let a := (p-α).toNat
  let y := q.toNat
  let b := (β-q).toNat
  let z := (q-p).toNat
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have h6 := win.firstSize
  have h7 := win.lastSize
  have shape : x+a+1+z = y := by unfold x a z y; omega
  have last : y+b ≤ w := by unfold y b; omega
  have tall : h ≤ z+min a b+1 := by unfold a b z; omega
  have verified := by_shape ok shape (rfl : y+b = y+b) (last.trans top) (lo.trans tall)
  refine ADJointCell.certified ready win (by omega) verified ?_
  have price := increase ok.monotonic lo (by omega : h ≤ y+b) last top
  have test := quota_le (C := C) (w := y+b) (z := z) lo tall
  rw [StarLow.short_count,StarLow.shorts]
  rw [UnequalHigh.pair_eq,show h-1-z = (p+(h:ℤ)-1-q).toNat by unfold z; omega] at test
  omega

theorem single (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ ADFront.mixed F c g) (ready : ADCommonPrice.Ready D 49)
    (width : (n-1)/d ≤ 46) (ok : Valid D C) :
    ADFront.Slot (fun _ => 0) F n c B g d (C ((n-1)/d) W.card) := by
  obtain ⟨hd1,_,ha,hv⟩ := ADFront.mem_mixed.mp act
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (charge ready ok feasible hm (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

end
end Conjectures.Erdos272.Middle.ADJointScan
