module

public import LeanNext.ADJointCurve

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and (eq:pairs-window).
For the ordinary visitor step, the length at the leftmost start bounds
the loss caused by clipping the long corner. This start is unchanged
when the right endpoint is extended to the through extent.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointBonus
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open ADCommonData (chart98)
open StarIntervalTable (scan scan_sound scan_block)
open UnequalHigh (pairCount pair_eq)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {B : Finset ℕ} {c α p q β : ℤ}
  {n h H L R i x a b z v t j u start len : ℕ}

/-- The cost of raising the length threshold by v is 115v.
Above seven missing diagonals the marginal cost of another
diagonal is at least 120, so the lower bound becomes linear. -/
def fee (j : ℕ) :=
  if j ≤ 7 then 15*pairCount (j+1) else 115*j-385

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem fees : ∀ j ∈ range 85, ∀ u ∈ range 85,
    fee j ≤ 15*pairCount (u+1) + 115*(j-u) := by decide +kernel

theorem fee_le (hj : j ≤ 84) (hu : u ≤ 84) (fit : j ≤ u+v) :
    fee j ≤ 15*pairCount (u+1) + 115*v := by
  have := fees j (mem_range.mpr (by omega)) u (mem_range.mpr (by omega))
  omega

/-- For z = q−p and 10 ≤ h ≤ H, at least (10−z choose 2)
short cells are missing. If the long corner is clipped, its
triangular count is supplemented by v ≥ j−b from the first visitor. -/
def extra (H a b z : ℕ) :=
  let j := a+b+z+1-(H+8)
  15*pairCount (10-z) + min (fee j)
    (15*pairCount (min (a+1) (b+1)+1) + 115*(j-b))

def bonus (H a b z : ℕ) := max (ADJointCurve.loss a b 8) (extra H a b z)

def band (H t a b : ℕ) :=
  decide (chart98.upper a b ≤ t + ADJointCurve.loss a b 8) ||
    scan (fun z =>
      let pay := t + bonus H a b z
      decide (chart98.upper a b ≤ pay) ||
        scan (fun x => ADJointCell.test chart98 x a (x+a+1+z) b pay) (84-a-b-z))
      (84-a-b)

def line (H t a : ℕ) := scan (band H t a) (84-a)

def checks (H t start len : ℕ) := scan (fun j => line H t (start+j)) len

def Valid (H t : ℕ) : Prop := ∀ a < 84, line H t a = true

theorem checked (pass : checks H t start len = true) (lo : start ≤ a)
    (hi : a < start+len) : line H t a = true :=
  scan_block (f := line H t) pass lo hi

theorem placement (valid : Valid H t) (span : x+a+1+z+b ≤ 84) :
    ADJointCell.test chart98 x a (x+a+1+z) b (t + bonus H a b z) = true := by
  have row := valid a (by omega)
  unfold line at row
  have col := scan_sound row (show b < 84-a by omega)
  rw [band,Bool.or_eq_true,decide_eq_true_eq] at col
  rcases col with cheap | gaps
  · rw [ADJointCell.test,Bool.or_eq_true,decide_eq_true_eq]
    left
    unfold bonus
    omega
  have gap := scan_sound gaps (show z < 84-a-b by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gap
  rcases gap with cheap | cells
  · rw [ADJointCell.test,Bool.or_eq_true,decide_eq_true_eq]
    exact .inl cheap
  have cell := scan_sound cells (show x < 84-a-b-z by omega)
  exact cell

private theorem first_length (ha : Aligned F c 1)
    (hw : ReserveGrid.Window (cells (visitors F c 1) c 1) α p q β)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) : q - α + 1 ≤ (L : ℤ) := by
  obtain ⟨e,he,low⟩ := hw.first
  have endpt := mem_rect.mp (hw.cells he)
  obtain ⟨I,hI,rfl⟩ := mem_image.mp he
  have ht := visitors_sub _ _ _ hI
  have lineI := byStep_line (F := F) Subset.rfl ht
  have len : (cell c 1 I).2 - (cell c 1 I).1 = (I.card : ℤ)-1 := by
    have width := lineI.width
    have ep := (ha I ht).endpoints lineI
    rw [← ep.2,← ep.1,pix,pix] at width
    simp only [Nat.cast_one,mul_one,one_mul] at width
    omega
  have := limit I hI
  omega

set_option maxHeartbeats 1200000 in
private theorem split_corner (win : Feasible h R α p q β p) (hm : 10 ≤ h)
    (ht : h ≤ H) (room : i+R ≤ 84) (tol : L ≤ h+8+v)
    (first : q - α + 1 ≤ (L : ℤ)) :
    extra H (p-α).toNat (β-q).toNat (q-p).toNat ≤
      115*v + 15*pairCount (ADJointLong.cut α p q β L+1) +
        15*(PairCells.shortCells p q h).card := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have short : pairCount (10-(q-p).toNat) ≤ (PairCells.shortCells p q h).card := by
    rw [pair_eq,StarLow.short_count,StarLow.shorts]
    exact Nat.choose_le_choose 2 (by omega)
  let j := (p-α).toNat + (β-q).toNat + (q-p).toNat + 1 - (H+8)
  let u := (β-α+1).toNat - L
  have charge := fee_le (j := j) (u := u) (v := v) (by unfold j; omega)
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

set_option maxHeartbeats 1200000 in
theorem bound (ready : ADCommonPrice.Ready chart98 98) (valid : Valid H t)
    (win : Feasible h R α p q β p) (hm : 10 ≤ h) (ht : h ≤ H)
    (room : i+R ≤ 84) (tol : L ≤ h+8+v) (first : q - α + 1 ≤ (L : ℤ)) :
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
  have refined := split_corner win hm ht room tol first
  have old := ADJointCurve.loss_le (a := (p-α).toNat) (b := (β-q).toNat)
    (m := 8) (v := v) (by omega)
  have loss := ADJointLimit.deduction_ok (a := (p-α).toNat) (b := (β-q).toNat)
    (m := 8+v) (x := (p+(h:ℤ)-1-q).toNat) (y := (β-α+1).toNat-L) (by omega)
  unfold bonus
  unfold ADJointLong.cut at refined ⊢
  rw [StarLow.short_count,StarLow.shorts,← pair_eq] at refined ⊢
  omega

theorem step (w : Witness F n c W) (hr : Right F c) (hm : 10 ≤ W.card) (ht : W.card ≤ H)
    (hu : n ≤ 85) (one : ADCommonPrice.Ready chart98 98) (valid : Valid H t)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (t+115*v) := by
  intro B act
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    ADJointLift.aligned_window w ha hr (card_pos.mp hv) lo limit B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have room := (StarWidths.room w.point 1).trans (show (n-1)/1 ≤ 84 by omega)
  have hp := price.trans (bound one valid feasible hm ht room tol (first_length ha window limit))
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

private theorem low : checks 16 3200 0 13 = true := by decide +kernel
private theorem mid : checks 16 3200 13 4 = true := by decide +kernel
private theorem upper : checks 16 3200 17 1 = true := by decide +kernel
private theorem rest : checks 16 3200 18 66 = true := by decide +kernel

theorem valid16 : Valid 16 3200 := by
  intro a ha
  by_cases h1 : a < 13
  · exact checked low (by omega) (by omega)
  by_cases h2 : a < 17
  · exact checked mid (by omega) (by omega)
  by_cases h3 : a < 18
  · exact checked upper (by omega) (by omega)
  exact checked rest (by omega) (by omega)

theorem first (w : Witness F n c W) (hr : Right F c) (hm : 10 ≤ W.card) (ht : W.card ≤ 16)
    (hu : n ≤ 85) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (3200+115*v) :=
  step w hr hm ht hu one valid16 v lo tol limit

end
end Conjectures.Erdos272.Middle.ADJointBonus
