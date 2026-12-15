module

public import LeanNext.ADJointCell
public import LeanNext.ADShortParity

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and (eq:pairs-window).
Apply the nonprimitive short-cell discount at the actual two middle
endpoints. Before checking individual placements, discard any lengths
or gaps already paid for by the uniform primitive bounds.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointParity
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow PairCells
open StarIntervalTable (scan scan_sound)
open UnequalHigh (pairCount pair_eq)
open ADShortParity (Live)
open scoped BigOperators Classical
noncomputable section

variable {D : ADNarrow.Chart} {M : ℕ → Bool} {N n w h a b x z t d g L R : ℕ}
  {α p q β c : ℤ} {F : Family} {W : Block} {B : Finset ℕ}

/-- The corner of the auxiliary rectangle has exactly the two inner
endpoints p,q. Increasing its right margin to h preserves all the
short cells, and makes the count independent of the outer endpoints. -/
def rebate (h p q : ℕ) (M : ℕ → Bool) :=
  ADShortParity.count (q+h) h (p-1) h M

theorem rebate_le (win : Feasible h R α p q β p) (hm : 6 ≤ h) (white : Live B d M) :
    rebate h p.toNat q.toNat M + (creditsAt p q h B d).card ≤ (shortCells p q h).card := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.firstSize
  exact ADShortParity.credit_gap (w := q.toNat+h) (a := p.toNat-1) (b := h)
    hm (by omega) (by omega) (by omega) white

/-- This also works with other verified prices for the same placement.
At height zero the correction and the credit vanish. -/
theorem discounted (ready : ADCommonPrice.Ready D N) (win : Feasible h R α p q β p)
    (hw : L+R ≤ N) (hm : 6 ≤ h) (white : Live B d M)
    (cell : ADJointCell.test D (α-1).toNat (p-α).toNat q.toNat (β-q).toNat
      (t + 15*(shortCells p q h).card + 100*rebate h p.toNat q.toNat M) = true) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  have mid := win.middle
  have low := win.lower
  have high := win.upper
  have empty : Feasible 0 R α p q β p :=
    ⟨win.pos,low,win.reach,mid,high,win.bound,by omega,by omega⟩
  have h0 : (shortCells p q 0).card = 0 := by
    rw [StarLow.short_count,StarLow.shorts,show (p+((0:ℕ):ℤ)-1-q).toNat = 0 by omega]
    decide
  have no : (creditsAt p q 0 B d).card ≤ (shortCells p q 0).card :=
    card_le_card (filter_subset ..)
  have base := ADJointCell.certified (d := d) (B := B)
    (t := t + 15*(shortCells p q h).card + 100*rebate h p.toNat q.toNat M)
    ready empty hw cell (by omega)
  have save := rebate_le win hm white
  unfold corrected awayTerm at base ⊢
  omega

def visit (D : ADNarrow.Chart) (w h : ℕ) (M : ℕ → Bool) (t a b z : ℕ) :=
  if h ≤ z+min a b+1 then
    let price := t + 15*pairCount (h-1-z+1)
    decide (D.upper a b ≤ price) ||
      scan (fun x => ADJointCell.test D x a (x+a+1+z) b
        (price + 100*rebate h (x+a+1) (x+a+1+z) M)) (w-a-b-z)
  else true

def band (D : ADNarrow.Chart) (w h : ℕ) (M : ℕ → Bool) (t a b : ℕ) :=
  if max a b+h ≤ w then
    decide (D.upper a b ≤ t + 15*pairCount (a+b-(w-h)+1)) ||
      scan (visit D w h M t a b) (w-a-b)
  else true

def check (D : ADNarrow.Chart) (w h : ℕ) (M : ℕ → Bool) (t : ℕ) :=
  scan (fun a => scan (band D w h M t a) (w-a)) w

private theorem cheap {u : ℕ} (le : D.upper a b ≤ t) :
    ADJointCell.test D x a (x+a+1+z) b (t+u) = true := by
  rw [ADJointCell.test,Bool.or_eq_true,decide_eq_true_eq]
  exact .inl (le.trans (Nat.le_add_right _ _))

theorem placement (ok : check D w h M t = true) (span : x+a+1+z+b ≤ w)
    (height : h ≤ z+min a b+1) :
    ADJointCell.test D x a (x+a+1+z) b
      (t + 15*pairCount (h-1-z+1) + 100*rebate h (x+a+1) (x+a+1+z) M) = true := by
  have top : max a b+h ≤ w := by omega
  have row := scan_sound ok (show a < w by omega)
  have col := scan_sound row (show b < w-a by omega)
  rw [band,ite_eq_left top,Bool.or_eq_true,decide_eq_true_eq] at col
  rcases col with easy | tests
  · have mono : pairCount (a+b-(w-h)+1) ≤ pairCount (h-1-z+1) := by
      rw [pair_eq,pair_eq]
      exact Nat.choose_le_choose 2 (by omega)
    apply cheap
    omega
  have gap := scan_sound tests (show z < w-a-b by omega)
  simp only [visit,ite_eq_left height,Bool.or_eq_true,decide_eq_true_eq] at gap
  rcases gap with paid | places
  · exact cheap paid
  have cell := scan_sound places (show x < w-a-b-z by omega)
  exact cell

set_option maxHeartbeats 800000 in
theorem corrected_bound (ready : ADCommonPrice.Ready D N)
    (win : Feasible h R α p q β p) (hm : 6 ≤ h) (hw : L+R ≤ w) (width : w ≤ N)
    (white : Live B d M) (pass : check D w h M t = true) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  refine discounted ready win (hw.trans width) hm white ?_
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have h6 := win.firstSize
  have h7 := win.lastSize
  have hit := placement (x := (α-1).toNat) (a := (p-α).toNat)
    (b := (β-q).toNat) (z := (q-p).toNat) pass (by omega) (by omega)
  rw [show (α-1).toNat + (p-α).toNat + 1 = p.toNat by omega,
      show p.toNat + (q-p).toNat = q.toNat by omega, pair_eq,
      show h-1-(q-p).toNat = (p+(h:ℤ)-1-q).toNat by omega] at hit
  rwa [StarLow.short_count,StarLow.shorts]

theorem slotFront (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ ADFront.mixed F c g)
    (ready : ADCommonPrice.Ready D N) (width : (n-1)/d ≤ N) (white : Live B d M)
    (pass : check D ((n-1)/d) W.card M t = true) :
    ADFront.Slot (fun _ => 0) F n c B g d t := by
  obtain ⟨hd1,_,ha,hv⟩ := ADFront.mem_mixed.mp act
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans
    (corrected_bound ready feasible hm (StarWidths.room w.point d) width white pass)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

end
end Conjectures.Erdos272.Middle.ADJointParity
