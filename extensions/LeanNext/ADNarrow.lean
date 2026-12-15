module

public import LeanNext.ADMixedOne
public import LeanNext.StarLow
public import LeanNext.UnequalHigh

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, eq:pairs-window.
For a step of width w and minimum length h the two exposed lengths a,b
are at most w−h. The common interval has length at most w−a−b, giving
a triangle of at least choose(a+b−(w−h)+1,2) short cells. The price
includes the 15 units saved per cell, even with every credit present.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNarrow
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open StarIntervalTable (scan scan_sound scan_block)
open ADMixedOne (gain loss)
open scoped BigOperators Classical
noncomputable section

variable {N w h a b d L R n : ℕ} {α p q β c : ℤ} {F : Family} {W : Block} {B : Finset ℕ}

/-- The candidate price is given by board width and remaining width.
Neither the tabulated maxima nor the interval minima are trusted. -/
structure Chart where
  grid : StarIntervalTable.Table
  upper : ℕ → ℕ → ℕ
  price : ℕ → ℕ → ℕ

def packed (pt within across upper price : ℕ → ℕ) : Chart where
  grid := StarIntervalTable.packed pt within across
  upper a b := StarIntervalTable.entry (upper a) b
  price w t := StarIntervalTable.entry (price w) t

def pair (D : Chart) (a b : ℕ) :=
  let V := 115*((a+1)*(b+1))
  let P := D.upper a b
  decide (V ≤ 100*StarIntervalTable.whole D.grid a b + P) &&
    scan (fun v => decide (V + gain a v ≤
      100*StarIntervalTable.clipped D.grid a b (b-v) + loss a v + P)) (b+1)

def line (D : Chart) (N a : ℕ) := scan (pair D a) (N-a)

def discount (D : Chart) (w a b t : ℕ) :=
  decide (D.upper a b ≤ D.price w t + 15*UnequalHigh.pairCount (a+b-t+1))

def check (D : Chart) (w : ℕ) :=
  scan (fun a => scan (fun b =>
    scan (fun j => discount D w a b (max a b+j)) (w-9-max a b)) (w-a)) w

structure Ready (D : Chart) (N : ℕ) : Prop where
  small : N ≤ 298
  grid : StarIntervalTable.Ready N D.grid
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

theorem cost (valid : check D w = true) (hm : 10 ≤ h)
    (span : a+b+1 ≤ w) (side : max a b + h ≤ w) :
    D.upper a b ≤ D.price w (w-h) + 15*(a+b-(w-h)+1).choose 2 := by
  unfold check at valid
  have row := scan_sound valid (show a < w by omega)
  have col := scan_sound row (show b < w-a by omega)
  have hcell := scan_block (f := discount D w a b) (start := max a b)
    (len := w-9-max a b) (i := w-h) col (by omega) (by omega)
  simpa only [discount,decide_eq_true_eq,UnequalHigh.pair_eq] using hcell

/-- All three numerical constraints follow from the two actual
extreme visitors and the positions of the four marked endpoints. -/
theorem geometry (win : Feasible h R α p q β p) (hw : R ≤ w) :
    let x := (p-α).toNat
    let y := (β-q).toNat
    x+y+1 ≤ w ∧ max x y + h ≤ w ∧
    (x+y-(w-h)+1).choose 2 ≤ (PairCells.shortCells p q h).card := by
  obtain ⟨pos,lower,_,middle,upper,top,first,last⟩ := win
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rw [StarLow.short_count,StarLow.shorts]
  exact Nat.choose_le_choose 2 (by omega)

set_option maxHeartbeats 800000 in
private theorem visible {l r : ℕ} (ready : Ready D N) (win : Feasible h R α p q β p)
    (hw : R ≤ N) (hr : p ≤ (r:ℤ)) (hb : (r:ℤ) ≤ β) (hl : l+r ≤ N) :
    throughTerm 115 p (active α p q β) l r ≤
      (D.upper (p-α).toNat (β-q).toNat : ℤ) -
        (StarWidths.volume 115 (p-α).toNat (β-q).toNat -
          100 * (primitiveCount (active α p q β) : ℤ)) := by
  have span := (geometry win hw).1
  have hc := (price_ok ready span).2 ((r:ℤ)-q).toNat (by have := win.upper; omega)
  have hs := StarIntervalTable.visitor_lower ready.grid win.pos win.lower win.middle win.upper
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
theorem corrected_bound (ready : Ready D N) (valid : check D w = true)
    (win : Feasible h R α p q β p) (hm : 10 ≤ h) (hw : L+R ≤ w) (width : w ≤ N) :
    corrected 115 h d L B α p q β p ≤ (D.price w (w-h) : ℤ) := by
  let X := active α p q β
  let U := StarWidths.volume 115 (p-α).toNat (β-q).toNat - 100 * (primitiveCount X : ℤ)
  let P : ℤ := D.upper (p-α).toNat (β-q).toNat
  obtain ⟨span,side,triangle⟩ := geometry win (show R ≤ w by omega)
  have net := cost valid hm span side
  have hU : U ≤ P := by
    have hs := StarIntervalTable.empty_lower ready.grid win.pos win.lower win.middle win.upper
      (by have := win.bound; omega)
    have hc := (price_ok ready (span.trans width)).1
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

theorem slot (w : Witness F n c W) (hr : Right F c) (hm : 10 ≤ W.card)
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

end
end Conjectures.Erdos272.Middle.ADNarrow
