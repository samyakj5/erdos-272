module

public import LeanNext.ADMixedOneTable
public import LeanNext.ADMixedOneCheck00
public import LeanNext.ADMixedOneCheck01
public import LeanNext.ADMixedOneCheck02
public import LeanNext.ADMixedOneCheck03
public import LeanNext.ADMixedOneCheck04
public import LeanNext.ADMixedOneCheck05
public import LeanNext.ADMixedOneCheck06
public import LeanNext.ADMixedOneCheck07
public import LeanNext.ADMixedOneCheck08
public import LeanNext.ADMixedOneCheck09
public import LeanNext.ADMixedOneCheck10
public import LeanNext.ADMixedOneCheck11
public import LeanNext.ADMixedOneCheck12
public import LeanNext.ADMixedOneCheck13
public import LeanNext.ADMixedOneCheck14
public import LeanNext.ADMixedOneCheck15

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMixedOne
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n m d l r a b v L R : ℕ} {α p q β c : ℤ} {F : Family} {W : Block} {B : Finset ℕ}

private def Done (s : ℕ) : Prop := ∀ i, s ≤ i → i ≤ 112 → row i = true

private theorem step {s k : ℕ} (first : rows s k = true) (rest : Done (s+k)) : Done s := by
  intro i lo hi
  by_cases left : i < s+k
  · exact scan_block (f := row) (start := s) (len := k) first lo left
  exact rest i (by omega) hi

set_option maxHeartbeats 800000 in
private theorem all_rows : Done 0 := by
  refine step r0 ?_
  refine step r1 ?_
  refine step r2 ?_
  refine step r3 ?_
  refine step r4 ?_
  refine step r5 ?_
  refine step r6 ?_
  refine step r7 ?_
  refine step r8 ?_
  refine step r9 ?_
  refine step r10 ?_
  refine step r11 ?_
  refine step r12 ?_
  refine step r13 ?_
  refine step r14 ?_
  refine step r15 ?_
  refine step r16 ?_
  refine step r17 ?_
  refine step r18 ?_
  refine step r19 ?_
  refine step r20 ?_
  refine step r21 ?_
  refine step r22 ?_
  refine step r24 ?_
  refine step r26 ?_
  refine step r28 ?_
  refine step r30 ?_
  refine step r32 ?_
  refine step r34 ?_
  refine step r36 ?_
  refine step r38 ?_
  refine step r40 ?_
  refine step r42 ?_
  refine step r44 ?_
  refine step r47 ?_
  refine step r50 ?_
  refine step r53 ?_
  refine step r56 ?_
  refine step r59 ?_
  refine step r62 ?_
  refine step r66 ?_
  refine step r70 ?_
  refine step r74 ?_
  refine step r78 ?_
  refine step r86 ?_
  refine step r94 ?_
  intro i lo hi
  omega

private theorem ready : StarIntervalTable.Ready 112 D := by
  refine ⟨by decide,?_⟩
  intro t ht
  have hv := all_rows t (Nat.zero_le t) ht
  rw [row,Bool.and_eq_true] at hv
  exact hv.1

private theorem price_ok (h : a+b+1 ≤ 112) :
    115*((a+1)*(b+1)) ≤ 100*StarIntervalTable.whole D a b + 7320 ∧
    ∀ v ≤ b, 115*((a+1)*(b+1)) + gain a v ≤
      100*StarIntervalTable.clipped D a b (b-v) + loss a v + 7320 := by
  have hv := all_rows a (Nat.zero_le a) (by omega)
  rw [row,Bool.and_eq_true] at hv
  have pair := scan_sound hv.2 (show b < 112-a by omega)
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at pair
  exact ⟨pair.1,fun v hv => of_decide_eq_true (scan_sound pair.2 (show v < b+1 by omega))⟩

set_option maxHeartbeats 800000 in
private theorem visible (win : Feasible m R α p q β p) (hw : R ≤ 112)
    (hr : p ≤ (r:ℤ)) (hb : (r:ℤ) ≤ β) (hl : l+r ≤ 112) :
    throughTerm 115 p (active α p q β) l r ≤
    7320 - (StarWidths.volume 115 (p-α).toNat (β-q).toNat -
      100 * (primitiveCount (active α p q β) : ℤ)) := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 : β ≤ (112:ℕ) := by have := win.bound; omega
  have hc := (price_ok (a := (p-α).toNat) (b := (β-q).toNat) (by omega)).2
    ((r:ℤ)-q).toNat (by omega)
  have hs := StarIntervalTable.visitor_lower ready h1 h2 h3 h4 h5 hr
  rw [show (β-max q (r:ℤ)).toNat = (β-q).toNat - ((r:ℤ)-q).toNat by omega] at hs
  have cells := StarWidths.through_cells (l := l) (a := (p-α).toNat) (by omega) hr
  have fee := rectangle (l := l) (r := r) (a := (p-α).toNat) (v := ((r:ℤ)-q).toNat)
    (by omega) (by omega)
  unfold throughTerm StarWidths.volume
  omega

set_option maxHeartbeats 800000 in
/-- Uniform mixed-step bound through width 112. No restriction on the
minimum size is needed, and the short-cell deduction is retained. -/
theorem corrected_bound (win : Feasible m R α p q β p) (hw : L+R ≤ 112) :
    corrected 115 m d L B α p q β p ≤
      (7320 : ℤ) - 15*(PairCells.shortCells p q m).card := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  let X := active α p q β
  let U := StarWidths.volume 115 (p-α).toNat (β-q).toNat - 100 * (primitiveCount X : ℤ)
  have hU : U ≤ 7320 := by
    have hs := StarIntervalTable.empty_lower ready h1 h2 h3 h4 (by omega)
    have hc := (price_ok (a := (p-α).toNat) (b := (β-q).toNat) (by omega)).1
    unfold U X StarWidths.volume
    omega
  have hmax : throughMax 115 L p β X ≤ (7320-U).toNat := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    have hl' := (mem_Icc.mp hl).2
    obtain ⟨ht,hb⟩ := mem_Icc.mp hr
    exact Int.toNat_le_toNat (visible (l := z.1) (r := z.2) win
      (by omega) (by omega) (by omega) (by omega))
  have hv : awayTerm 115 m d B α p q β ≤ U - 15*(PairCells.shortCells p q m).card := by
    have h : (ReserveGrid.rect α p q β).card = ((p-α).toNat+1)*((β-q).toNat+1) := by
      rw [ReserveGrid.rect, card_product, Int.card_Icc, Int.card_Icc]
      congr 1 <;> omega
    have hs : (PairCells.creditsAt p q m B d).card ≤ (PairCells.shortCells p q m).card :=
      card_le_card (filter_subset ..)
    unfold U X StarWidths.volume awayTerm
    rw [h]
    omega
  change awayTerm 115 m d B α p q β + (throughMax 115 L p β X : ℤ) ≤
    (7320 : ℤ) - 15*(PairCells.shortCells p q m).card
  omega

theorem slot (w : Witness F n c W) (hr : Right F c)
    (B : Finset ℕ) (act : d ∈ StarEarly.active F c) (width : (n-1)/d ≤ 112) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d 7320 := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (corrected_bound feasible ((StarWidths.room w.point d).trans width))
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

end
end Conjectures.Erdos272.Middle.ADMixedOne
