module

public import LeanNext.ADNarrowData

/-!
Proposition prop:pairs-long, (eq:pairs-window) of paper/tex/pairs.tex.
For heights six through nine, keep the previously verified primitive
pair charges and the same maxima before the short-cell deduction.
Only four further entries per feasible rectangle need checking here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNarrowLow
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open ADNarrow (Chart Ready discount price_ok geometry)
open ADNarrowData (chart52 chart35 ready52 ready35)
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {D : Chart} {N w h a b n d L R : ℕ} {α p q β c : ℤ}
  {F : Family} {W : Block} {B : Finset ℕ}

/-- For fixed a,b the two extremal avoiders fit if max a b + h ≤ w. -/
private def cell (D : Chart) (w a b h : ℕ) : Bool :=
  if max a b + h ≤ w then discount D w a b (w-h) else true

private def check (D : Chart) (w : ℕ) : Bool :=
  scan (fun a => scan (fun b => scan (fun i => cell D w a b (6+i)) 4) (w-a)) w

private theorem cost (valid : check D w = true) (hm : 6 ≤ h) (top : h ≤ 9)
    (span : a+b+1 ≤ w) (side : max a b + h ≤ w) :
    D.upper a b ≤ D.price w (w-h) + 15*(a+b-(w-h)+1).choose 2 := by
  unfold check at valid
  have row := scan_sound valid (show a < w by omega)
  have col := scan_sound row (show b < w-a by omega)
  have hc := scan_block (f := cell D w a b) (start := 6) (len := 4) (i := h)
    col hm (by omega)
  simpa only [cell,ite_eq_left side,discount,decide_eq_true_eq,UnequalHigh.pair_eq] using hc

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem low52 : scan (fun i => check chart52 (49+i)) 3 = true := by decide +kernel
private theorem third : scan (fun i => check chart35 (33+i)) 2 = true := by decide +kernel
private theorem fourth : scan (fun i => check chart35 (24+i)) 2 = true := by decide +kernel
private theorem fifth : scan (fun i => check chart35 (19+i)) 2 = true := by decide +kernel
private theorem sixth : scan (fun i => check chart35 (16+i)) 2 = true := by decide +kernel

end

private theorem low35 (hn : 100 ≤ n) (hu : n ≤ 103) (lo : 3 ≤ d) (hi : d ≤ 6) :
    check chart35 ((n-1)/d) = true := by
  have range : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases range with rfl|rfl|rfl|rfl
  · exact scan_block (f := check chart35) (start := 33) (len := 2) third (by omega) (by omega)
  · exact scan_block (f := check chart35) (start := 24) (len := 2) fourth (by omega) (by omega)
  · exact scan_block (f := check chart35) (start := 19) (len := 2) fifth (by omega) (by omega)
  exact scan_block (f := check chart35) (start := 16) (len := 2) sixth (by omega) (by omega)

set_option maxHeartbeats 800000 in
/-- Factor out the undeducted price, independent of the range of h. -/
theorem before_discount (ready : Ready D N) (win : Feasible h R α p q β p)
    (size : L+R ≤ N) :
    corrected 115 h d L B α p q β p ≤ (D.upper (p-α).toNat (β-q).toNat : ℤ) -
      15*(PairCells.shortCells p q h).card := by
  let X := active α p q β
  let U := StarWidths.volume 115 (p-α).toNat (β-q).toNat - 100 * (primitiveCount X : ℤ)
  let P : ℤ := D.upper (p-α).toNat (β-q).toNat
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have hN : β ≤ (N:ℤ) := by omega
  have price := price_ok ready (geometry win (show R ≤ N by omega)).1
  have hU : U ≤ P := by
    have hs := StarIntervalTable.empty_lower ready.grid h1 h2 h3 h4 hN
    have hc := price.1
    unfold U X P StarWidths.volume
    omega
  have hmax : throughMax 115 L p β X ≤ (P-U).toNat := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    have hl' := (mem_Icc.mp hl).2
    obtain ⟨ht,hb⟩ := mem_Icc.mp hr
    apply Int.toNat_le_toNat
    have endpt : p ≤ (z.2:ℤ) := by omega
    have hc := price.2 ((z.2:ℤ)-q).toNat (by omega)
    have hs := StarIntervalTable.visitor_lower ready.grid h1 h2 h3 h4 hN endpt
    rw [show (β-max q (z.2:ℤ)).toNat = (β-q).toNat - ((z.2:ℤ)-q).toNat by omega] at hs
    have cells := StarWidths.through_cells (l := z.1) (a := (p-α).toNat) (by omega) endpt
    have fee := ADMixedOne.rectangle (l := z.1) (r := z.2) (a := (p-α).toNat)
      (v := ((z.2:ℤ)-q).toNat) ((show z.1+z.2 ≤ N by omega).trans ready.small) (by omega)
    unfold U X P StarWidths.volume throughTerm
    omega
  have hv : awayTerm 115 h d B α p q β ≤ U - 15*(PairCells.shortCells p q h).card := by
    have rect : (ReserveGrid.rect α p q β).card = ((p-α).toNat+1)*((β-q).toNat+1) := by
      rw [ReserveGrid.rect,card_product,Int.card_Icc,Int.card_Icc]
      congr 1 <;> omega
    have hs : (PairCells.creditsAt p q h B d).card ≤ (PairCells.shortCells p q h).card :=
      card_le_card (filter_subset ..)
    unfold U X StarWidths.volume awayTerm
    rw [rect]
    omega
  change awayTerm 115 h d B α p q β + (throughMax 115 L p β X : ℤ) ≤
    P - 15*(PairCells.shortCells p q h).card
  omega

private theorem corrected_bound (ready : Ready D N) (valid : check D w = true)
    (win : Feasible h R α p q β p) (hm : 6 ≤ h) (top : h ≤ 9)
    (hw : L+R ≤ w) (width : w ≤ N) :
    corrected 115 h d L B α p q β p ≤ (D.price w (w-h) : ℤ) := by
  obtain ⟨span,side,triangle⟩ := geometry win (show R ≤ w by omega)
  have net := cost valid hm top span side
  have price := before_discount (d := d) (B := B) ready win (hw.trans width)
  omega

private theorem slot (w : Witness F n c W) (hr : Right F c)
    (hm : 6 ≤ W.card) (top : W.card ≤ 9) (B : Finset ℕ)
    (act : d ∈ StarEarly.active F c) (ready : Ready D N)
    (width : (n-1)/d ≤ N) (valid : check D ((n-1)/d) = true) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (D.price ((n-1)/d) ((n-1)/d-W.card)) := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans
    (corrected_bound ready valid feasible hm top (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

theorem mixed (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 103)
    (hm : 6 ≤ W.card) (top : W.card ≤ 9) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (ADNarrowData.cap n W.card d) := by
  have range := mem_Icc.mp (mem_filter.mp act).1
  by_cases one : d = 1
  · rw [ADNarrowData.cap,ite_eq_left one]
    exact ADMixedOne.slot w hr B act ((Nat.div_le_self _ _).trans (by omega))
  have low : 16 ≤ (n-1)/d :=
    (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr (by omega)
  simp only [ADNarrowData.cap,ite_eq_right one,ite_eq_right (show ¬ (n-1)/d < W.card by omega)]
  by_cases two : d = 2
  · rw [ite_eq_left two]
    exact slot w hr hm top B act ready52 (by subst d; omega)
      (scan_block (f := check chart52) (start := 49) (len := 3) low52
        (by subst d; omega) (by subst d; omega))
  rw [ite_eq_right two]
  have width : (n-1)/d ≤ 35 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr (by omega))
  exact slot w hr hm top B act ready35 width (low35 hn hu (by omega) range.2)

end
end Conjectures.Erdos272.Middle.ADNarrowLow
