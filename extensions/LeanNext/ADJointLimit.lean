module

public import LeanNext.ADJointLift
public import LeanNext.ADJointFirst

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
Add the missing corner at large lengths to the missing corner at small
lengths. Their sum is bounded below in terms of the allowed range of
lengths, independently of the position of the two endpoint intervals. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointLimit
open Finset WorstPoint ReserveGrid PairAggregate PairWindow StarNegative
open StarIntervalTable (scan scan_sound)
open UnequalHigh (pairCount pair_eq)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {D : ADNarrow.Chart} {B : Finset ℕ}
  {n h L R N s t a b x y i m : ℕ} {c α p q β : ℤ}

private theorem twice (j : ℕ) : 2*pairCount (j+1) = j*j+j := by
  have eq := pairs_card (board (j+1))
  rw [card_pairs,card_board] at eq
  rw [pair_eq]
  nlinarith only [eq]

private theorem split_loss (enough : s ≤ x+y) :
    (s+1)*(s+1)/4 ≤ pairCount (x+1) + pairCount (y+1) := by
  have sq : 2*x*y ≤ x*x + y*y := by
    have h : 2*(x:ℤ)*y ≤ (x:ℤ)*x + (y:ℤ)*y := by
      nlinarith only [sq_nonneg ((x:ℤ)-(y:ℤ))]
    exact_mod_cast h
  have grow := Nat.mul_le_mul enough (Nat.add_le_add_right enough 2)
  have bound : (s+1)*(s+1) ≤ 4*(pairCount (x+1)+pairCount (y+1))+1 := by
    nlinarith only [grow,twice x,twice y,sq]
  omega

def deduction (a b m : ℕ) : ℕ :=
  let j := a+b-m
  min ((j+1)*(j+1)/4) (pairCount (min (a+1) (b+1) + 1))

theorem deduction_ok (enough : a+b-m ≤ x+y) :
    deduction a b m ≤ pairCount (x+1) + pairCount (min (min (a+1) (b+1)) y+1) := by
  unfold deduction
  dsimp only
  rcases le_total y (min (a+1) (b+1)) with le|le
  · rw [min_eq_right le]
    exact (min_le_left ..).trans (split_loss enough)
  rw [min_eq_left le]
  exact (min_le_right ..).trans (Nat.le_add_left ..)

def check (D : ADNarrow.Chart) (N m t : ℕ) :=
  scan (fun a => scan (fun b => decide (D.upper a b ≤ t+15*deduction a b m)) (N-a)) N

theorem price (valid : check D N m t = true) (span : a+b+1 ≤ N) :
    D.upper a b ≤ t + 15*deduction a b m := by
  have col := scan_sound valid (show a < N by omega)
  exact of_decide_eq_true (scan_sound col (show b < N-a by omega))

set_option maxHeartbeats 800000 in
theorem bound (ready : ADCommonPrice.Ready D N) (valid : check D N m t = true)
    (win : Feasible h R α p q β p) (tol : L ≤ h+m) (room : i+R ≤ N) :
    corrected 115 h 1 i B α p q β p ≤
      ((t + 15*pairCount (ADJointLong.cut α p q β L+1) : ℕ) : ℤ) := by
  refine ADCommonPrice.certified ready win room ?_
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have hs := price (a := (p-α).toNat) (b := (β-q).toNat) valid (by omega)
  have loss := deduction_ok (a := (p-α).toNat) (b := (β-q).toNat) (m := m)
    (x := (p+(h:ℤ)-1-q).toNat) (y := (β-α+1).toNat-L) (by omega)
  rw [StarLow.short_count,StarLow.shorts,← pair_eq]
  unfold ADJointLong.cut
  omega

theorem first (w : Witness F n c W) (hr : Right F c)
    (ready : ADCommonPrice.Ready D N) (width : n-1 ≤ N)
    (valid : check D N m t = true) (lo : W.card ≤ L) (tol : L ≤ W.card+m)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) : ADSchedule.First F n c t := by
  intro B act
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    ADJointLift.aligned_window w ha hr (card_pos.mp hv) lo limit B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have room := (StarWidths.room w.point 1).trans (show (n-1)/1 ≤ N by simpa using width)
  have hp := price.trans (bound ready valid feasible tol room)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

end
end Conjectures.Erdos272.Middle.ADJointLimit
