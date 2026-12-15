module

public import LeanNext.ADJointBonus

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
Use the exact height in both corner deductions at the first step.
A single pass over placements verifies the minimum of the applicable
height-specific bounds. The first and last visitor sizes rule out
heights above the shorter side plus the common segment. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointBonusLow
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open ADCommonData (chart98)
open StarIntervalTable (scan scan_sound scan_block)
open UnequalHigh (pairCount pair_eq)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {B : Finset ℕ} {c α p q β : ℤ}
  {n h L R i x a b z v t start len : ℕ}

def Case (h t : ℕ) : Prop :=
  (h=8 ∧ t=2950) ∨ (h=9 ∧ t=2950) ∨ (h=11 ∧ t=2980) ∨ (h=13 ∧ t=3100)

def extra (h a b z : ℕ) :=
  let j := a+b+z+1-(h+8)
  15*pairCount (h-z) + min (ADJointBonus.fee j)
    (15*pairCount (min (a+1) (b+1)+1) + 115*(j-b))

def budget (h t a b z : ℕ) :=
  if h ≤ z+min a b+1 then t + extra h a b z else chart98.upper a b

def best (a b z : ℕ) :=
  min (min (budget 8 2950 a b z) (budget 9 2950 a b z))
      (min (budget 11 2980 a b z) (budget 13 3100 a b z))

def price (a b z : ℕ) := max (2950+ADJointCurve.loss a b 8) (best a b z)

def band (a b : ℕ) :=
  decide (chart98.upper a b ≤ 2950+ADJointCurve.loss a b 8) ||
    scan (fun z =>
      let pay := price a b z
      decide (chart98.upper a b ≤ pay) ||
        scan (fun x => ADJointCell.test chart98 x a (x+a+1+z) b pay) (81-a-b-z))
      (81-a-b)

def line (a : ℕ) := scan (band a) (81-a)

def checks (start len : ℕ) := scan (fun j => line (start+j)) len

def Valid : Prop := ∀ a < 81, line a = true

theorem checked (pass : checks start len = true) (lo : start ≤ a)
    (hi : a < start+len) : line a = true :=
  scan_block (f := line) pass lo hi

theorem placement (valid : Valid) (span : x+a+1+z+b ≤ 81) :
    ADJointCell.test chart98 x a (x+a+1+z) b (price a b z) = true := by
  have row := valid a (by omega)
  unfold line at row
  have col := scan_sound row (show b < 81-a by omega)
  rw [band,Bool.or_eq_true,decide_eq_true_eq] at col
  rcases col with cheap|gaps
  · rw [ADJointCell.test,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inl (cheap.trans (le_max_left ..))
  have gap := scan_sound gaps (show z < 81-a-b by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gap
  rcases gap with cheap|cells
  · rw [ADJointCell.test,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inl cheap
  have cell := scan_sound cells (show x < 81-a-b-z by omega)
  exact cell

private theorem first_length (ha : Aligned F c 1)
    (hw : ReserveGrid.Window (cells (visitors F c 1) c 1) α p q β)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) : q - α + 1 ≤ (L : ℤ) := by
  obtain ⟨e,he,low⟩ := hw.first
  have endpt := mem_rect.mp (hw.cells he)
  obtain ⟨I,hI,rfl⟩ := mem_image.mp he
  have ht := visitors_sub _ _ _ hI
  have lineI := byStep_line (F := F) Subset.rfl ht
  have size : (cell c 1 I).2 - (cell c 1 I).1 = (I.card : ℤ)-1 := by
    have width := lineI.width
    have ep := (ha I ht).endpoints lineI
    rw [← ep.2,← ep.1,pix,pix] at width
    simp only [Nat.cast_one,mul_one,one_mul] at width
    omega
  have := limit I hI
  omega

private theorem select (caseH : Case h t) (feasible : h ≤ z+min a b+1) :
    best a b z ≤ t + extra h a b z := by
  have raw : best a b z ≤ budget h t a b z := by
    unfold best
    rcases caseH with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (min_le_left ..).trans (min_le_left ..)
    · exact (min_le_left ..).trans (min_le_right ..)
    · exact (min_le_right ..).trans (min_le_left ..)
    exact (min_le_right ..).trans (min_le_right ..)
  rwa [budget,ite_eq_left feasible] at raw

set_option maxHeartbeats 1200000 in
private theorem split_corner (win : Feasible h R α p q β p)
    (room : i+R ≤ 81) (tol : L ≤ h+8+v) (first : q-α+1 ≤ (L:ℤ)) :
    extra h (p-α).toNat (β-q).toNat (q-p).toNat ≤
      115*v + 15*pairCount (ADJointLong.cut α p q β L+1) +
        15*(PairCells.shortCells p q h).card := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have short : pairCount (h-(q-p).toNat) ≤ (PairCells.shortCells p q h).card := by
    rw [pair_eq,StarLow.short_count,StarLow.shorts]
    apply Nat.choose_le_choose 2
    omega
  let j := (p-α).toNat + (β-q).toNat + (q-p).toNat + 1 - (h+8)
  let u := (β-α+1).toNat - L
  have charge := ADJointBonus.fee_le (j := j) (u := u) (v := v) (by unfold j; omega)
    (by unfold u; omega) (by unfold j u; omega)
  have over : j - (β-q).toNat ≤ v := by unfold j; omega
  unfold j at charge over
  unfold extra ADJointLong.cut
  dsimp only
  rcases le_total (min ((p-α).toNat+1) ((β-q).toNat+1)) u with clipped | full
  · rw [min_eq_left clipped]
    omega
  rw [min_eq_right full]
  omega

set_option maxHeartbeats 1500000 in
theorem bound (ready : ADCommonPrice.Ready chart98 98) (valid : Valid)
    (win : Feasible h R α p q β p) (caseH : Case h t)
    (room : i+R ≤ 81) (tol : L ≤ h+8+v) (first : q-α+1 ≤ (L:ℤ)) :
    corrected 115 h 1 i B α p q β p ≤
      ((t + 115*v + 15*pairCount (ADJointLong.cut α p q β L+1) : ℕ) : ℤ) := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have cell := placement (x := (α-1).toNat) (a := (p-α).toNat)
    (z := (q-p).toNat) (b := (β-q).toNat) valid (by omega)
  rw [show (α-1).toNat + (p-α).toNat + 1 + (q-p).toNat = q.toNat by omega] at cell
  refine ADJointCell.certified ready win (by omega) cell ?_
  unfold price
  apply max_le
  · have base : 2950 ≤ t := by unfold Case at caseH; omega
    have old := ADJointCurve.loss_le (a := (p-α).toNat) (b := (β-q).toNat)
      (m := 8) (v := v) (by omega)
    have loss := ADJointLimit.deduction_ok (a := (p-α).toNat) (b := (β-q).toNat)
      (m := 8+v) (x := (p+(h:ℤ)-1-q).toNat) (y := (β-α+1).toNat-L) (by omega)
    unfold ADJointLong.cut
    rw [StarLow.short_count,StarLow.shorts,← pair_eq]
    omega
  have h6 := win.firstSize
  have h7 := win.lastSize
  have priceH := select (z := (q-p).toNat) (a := (p-α).toNat) (b := (β-q).toNat)
    caseH (by omega)
  have refined := split_corner win room tol first
  omega

theorem step (w : Witness F n c W) (hr : Right F c) (caseH : Case W.card t)
    (hu : n ≤ 82) (one : ADCommonPrice.Ready chart98 98) (valid : Valid)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (t+115*v) := by
  intro B act
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,initial⟩ :=
    ADJointLift.aligned_window w ha hr (card_pos.mp hv) lo limit B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have room := (StarWidths.room w.point 1).trans (show (n-1)/1 ≤ 81 by omega)
  have hp := initial.trans (bound one valid feasible caseH room tol (first_length ha window limit))
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

private theorem a0 : checks 0 11 = true := by decide +kernel
private theorem a11 : checks 11 2 = true := by decide +kernel
private theorem a13 : checks 13 2 = true := by decide +kernel
private theorem a15 : checks 15 2 = true := by decide +kernel
private theorem a17 : checks 17 1 = true := by decide +kernel
private theorem a18 : checks 18 2 = true := by decide +kernel
private theorem a20 : checks 20 61 = true := by decide +kernel

theorem valid : Valid := by
  intro a ha
  by_cases h1 : a < 11
  · exact checked a0 (by omega) (by omega)
  by_cases h2 : a < 13
  · exact checked a11 (by omega) (by omega)
  by_cases h3 : a < 15
  · exact checked a13 (by omega) (by omega)
  by_cases h4 : a < 17
  · exact checked a15 (by omega) (by omega)
  by_cases h5 : a < 18
  · exact checked a17 (by omega) (by omega)
  by_cases h6 : a < 20
  · exact checked a18 (by omega) (by omega)
  exact checked a20 (by omega) (by omega)

theorem low (w : Witness F n c W) (hr : Right F c) (hm : 8 ≤ W.card) (ht : W.card ≤ 9)
    (hu : n ≤ 82) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (2950+115*v) :=
  step (t := 2950) w hr (by unfold Case; omega) hu one valid v lo tol limit

theorem eleven (w : Witness F n c W) (hr : Right F c) (hm : W.card = 11)
    (hu : n ≤ 82) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (2980+115*v) :=
  step (t := 2980) w hr (by unfold Case; omega) hu one valid v lo tol limit

theorem thirteen (w : Witness F n c W) (hr : Right F c) (hm : W.card = 13)
    (hu : n ≤ 82) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (3100+115*v) :=
  step (t := 3100) w hr (by unfold Case; omega) hu one valid v lo tol limit

end
end Conjectures.Erdos272.Middle.ADJointBonusLow
