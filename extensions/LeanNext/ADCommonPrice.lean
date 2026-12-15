module

public import LeanNext.ADNarrow
public import LeanNext.ADCommon

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
The same right interval is used for every point on the left. Retain
the short-cell triangular correction down to minimum size five. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCommonPrice
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open StarIntervalTable (scan scan_sound scan_block)
open ADMixedOne (gain loss)
open ADNarrow (Chart discount pair line geometry)
open scoped BigOperators Classical
noncomputable section

variable {N w h a b d L R n t : ℕ} {α p q β c : ℤ} {F : Family} {W : Block} {B : Finset ℕ}

def check (D : Chart) (w : ℕ) :=
  scan (fun a => scan (fun b =>
    scan (fun j => discount D w a b (max a b+j)) (w-4-max a b)) (w-a)) w

structure Ready (D : Chart) (N : ℕ) : Prop where
  small : N ≤ 298
  grid : ADCommon.Ready N D.grid
  rows : ∀ i < N, line D N i = true

variable {D : Chart}

theorem price_ok (ready : Ready D N) (size : a+b+1 ≤ N) :
    115*((a+1)*(b+1)) ≤ 100*StarIntervalTable.whole D.grid a b + D.upper a b ∧
    ∀ v ≤ b, 115*((a+1)*(b+1)) + gain a v ≤
      100*StarIntervalTable.clipped D.grid a b (b-v) + loss a v + D.upper a b := by
  have row := ready.rows a (by omega)
  unfold line at row
  have valid := scan_sound row (show b < N-a by omega)
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨valid.1, fun v hv => of_decide_eq_true (scan_sound valid.2 (show v < b+1 by omega))⟩

theorem cost (valid : check D w = true) (hm : 5 ≤ h)
    (span : a+b+1 ≤ w) (side : max a b + h ≤ w) :
    D.upper a b ≤ D.price w (w-h) + 15*(a+b-(w-h)+1).choose 2 := by
  unfold check at valid
  have row := scan_sound valid (show a < w by omega)
  have col := scan_sound row (show b < w-a by omega)
  have hcell := scan_block (f := discount D w a b) (start := max a b)
    (len := w-4-max a b) (i := w-h) col (by omega) (by omega)
  simpa only [discount,decide_eq_true_eq,UnequalHigh.pair_eq] using hcell

set_option maxHeartbeats 800000 in
private theorem visible {l r : ℕ} (ready : Ready D N) (win : Feasible h R α p q β p)
    (hw : R ≤ N) (hr : p ≤ (r:ℤ)) (hb : (r:ℤ) ≤ β) (hl : l+r ≤ N) :
    throughTerm 115 p (active α p q β) l r ≤
      (D.upper (p-α).toNat (β-q).toNat : ℤ) -
        (StarWidths.volume 115 (p-α).toNat (β-q).toNat -
          100 * (primitiveCount (active α p q β) : ℤ)) := by
  have span := (geometry win hw).1
  have hc := (price_ok ready span).2 ((r:ℤ)-q).toNat (by have := win.upper; omega)
  have hs := ADCommon.visitor_lower ready.grid win.pos win.lower win.middle win.upper
    (by have := win.bound; omega) hr
  have left := win.pos
  have lower := win.lower
  have top := win.upper
  rw [show (β-max q (r:ℤ)).toNat = (β-q).toNat - ((r:ℤ)-q).toNat by omega] at hs
  have cells := StarWidths.through_cells (l := l) (a := (p-α).toNat) (by omega) hr
  have fee := ADMixedOne.rectangle (l := l) (r := r) (a := (p-α).toNat)
    (v := ((r:ℤ)-q).toNat) (hl.trans ready.small) (by have := win.middle; omega)
  unfold throughTerm StarWidths.volume
  omega

set_option maxHeartbeats 800000 in
theorem certified (ready : Ready D N) (win : Feasible h R α p q β p) (hw : L+R ≤ N)
    (net : D.upper (p-α).toNat (β-q).toNat ≤ t + 15*(PairCells.shortCells p q h).card) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  let X := active α p q β
  let U := StarWidths.volume 115 (p-α).toNat (β-q).toNat - 100 * (primitiveCount X : ℤ)
  let P : ℤ := D.upper (p-α).toNat (β-q).toNat
  have span := (geometry win (show R ≤ N by omega)).1
  have hU : U ≤ P := by
    have hs := ADCommon.empty_lower ready.grid win.pos win.lower win.middle win.upper
      (by have := win.bound; omega)
    have hc := (price_ok ready span).1
    unfold U X P StarWidths.volume
    omega
  have hmax : throughMax 115 L p β X ≤ (P-U).toNat := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    have hl' := (mem_Icc.mp hl).2
    obtain ⟨ht,hb⟩ := mem_Icc.mp hr
    have hβ := win.bound
    have hα := win.pos
    have hp := win.lower
    have hq := win.middle
    have hu := win.upper
    exact Int.toNat_le_toNat (visible (l := z.1) (r := z.2) ready win
      (by omega) (by omega) (by omega) (by omega))
  have hv : awayTerm 115 h d B α p q β ≤ U - 15*(PairCells.shortCells p q h).card := by
    have rect : (ReserveGrid.rect α p q β).card = ((p-α).toNat+1)*((β-q).toNat+1) := by
      have h1 := win.lower
      have h2 := win.upper
      rw [ReserveGrid.rect,card_product,Int.card_Icc,Int.card_Icc]
      congr 1 <;> omega
    have hs : (PairCells.creditsAt p q h B d).card ≤ (PairCells.shortCells p q h).card :=
      card_le_card (filter_subset ..)
    unfold U X StarWidths.volume awayTerm
    rw [rect]
    omega
  change awayTerm 115 h d B α p q β + (throughMax 115 L p β X : ℤ) ≤ _
  unfold P at hU hmax
  omega

theorem corrected_bound (ready : Ready D N) (valid : check D w = true)
    (win : Feasible h R α p q β p) (hm : 5 ≤ h) (hw : L+R ≤ w) (width : w ≤ N) :
    corrected 115 h d L B α p q β p ≤ (D.price w (w-h) : ℤ) := by
  refine certified ready win (hw.trans width) ?_
  obtain ⟨span,side,triangle⟩ := geometry win (show R ≤ w by omega)
  have net := cost valid hm span side
  omega

def flat (D : Chart) (N t : ℕ) :=
  scan (fun a => scan (fun b => decide (D.upper a b ≤ t)) (N-a)) N

theorem flat_bound (ready : Ready D N) (valid : flat D N t = true)
    (win : Feasible h R α p q β p) (hw : L+R ≤ N) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  refine certified ready win hw ?_
  have span := (geometry win (show R ≤ N by omega)).1
  unfold flat at valid
  have row := scan_sound valid (show (p-α).toNat < N by omega)
  have cost : D.upper (p-α).toNat (β-q).toNat ≤ t :=
    of_decide_eq_true (scan_sound row (show (β-q).toNat < N-(p-α).toNat by omega))
  exact cost.trans (Nat.le_add_right _ _)

theorem slot (w : Witness F n c W) (hr : Right F c) (hm : 5 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ StarEarly.active F c)
    (ready : Ready D N) (width : (n-1)/d ≤ N) (valid : check D ((n-1)/d) = true) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (D.price ((n-1)/d) ((n-1)/d-W.card)) := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (corrected_bound ready valid feasible hm (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

theorem flat_slot (w : Witness F n c W) (hr : Right F c)
    (B : Finset ℕ) (act : d ∈ StarEarly.active F c)
    (ready : Ready D N) (width : (n-1)/d ≤ N) (valid : flat D N t = true) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d t := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (flat_bound ready valid feasible ((StarWidths.room w.point d).trans width))
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

end
end Conjectures.Erdos272.Middle.ADCommonPrice
