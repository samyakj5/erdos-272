module

public import LeanNext.ADCommonEntries
public import LeanNext.ADJointCell
public import LeanNext.ADSchedule

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and (eq:pairs-window).
At step one, a window with endpoints α,p,q,β has offsets x = α−1,
z = q−p and lengths a = p−α, b = β−q. The true minimum height h
dominates H, so at least (H−z choose 2) short cells are removed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointFirst
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open StarIntervalTable (scan scan_sound scan_block)
open ADCommonData (chart98)
open scoped BigOperators Classical
noncomputable section

variable {D : ADNarrow.Chart} {M H N t x a z b start len h d L R n : ℕ}
  {α p q β c : ℤ} {B : Finset ℕ} {F : Family} {W : Block}

def band (D : ADNarrow.Chart) (M H t a b : ℕ) : Bool :=
  if max a b + H ≤ M then
    decide (D.upper a b ≤ t) ||
      scan (fun z =>
        if H ≤ z + min a b + 1 then
          scan (fun x => ADJointCell.test D x a (x+a+1+z) b
            (t + 15*UnequalHigh.pairCount (H-z))) (M-a-b-z)
        else true) (M-a-b)
  else true

def line (D : ADNarrow.Chart) (M H t a : ℕ) := scan (band D M H t a) (M-a)

def checks (D : ADNarrow.Chart) (M H t start len : ℕ) :=
  scan (fun j => line D M H t (start+j)) len

def Valid (D : ADNarrow.Chart) (M H t : ℕ) : Prop :=
  ∀ a < M, line D M H t a = true

theorem checked (pass : checks D M H t start len = true) (lo : start ≤ a)
    (hi : a < start+len) : line D M H t a = true :=
  scan_block (f := line D M H t) pass lo hi

theorem placement (valid : Valid D M H t) (span : x+a+1+z+b ≤ M)
    (side : max a b + H ≤ M) (size : H ≤ z + min a b + 1) :
    ADJointCell.test D x a (x+a+1+z) b (t + 15*UnequalHigh.pairCount (H-z)) = true := by
  have row := valid a (by omega)
  unfold line at row
  have col := scan_sound row (show b < M-a by omega)
  rw [band,ite_eq_left side,Bool.or_eq_true,decide_eq_true_eq] at col
  rcases col with cheap | gaps
  · rw [ADJointCell.test,Bool.or_eq_true,decide_eq_true_eq]
    exact .inl (cheap.trans (Nat.le_add_right _ _))
  have gap := scan_sound gaps (show z < M-a-b by omega)
  simp only [ite_eq_left size] at gap
  have cell := scan_sound gap (show x < M-a-b-z by omega)
  exact cell

set_option maxHeartbeats 1000000 in
theorem certified (ready : ADCommonPrice.Ready D N) (valid : Valid D M H t)
    (win : Feasible h R α p q β p) (hm : H ≤ h) (room : L+R ≤ M) (width : M ≤ N) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have h6 := win.firstSize
  have h7 := win.lastSize
  have check := placement (x := (α-1).toNat) (a := (p-α).toNat)
    (z := (q-p).toNat) (b := (β-q).toNat) valid (by omega) (by omega) (by omega)
  rw [show (α-1).toNat + (p-α).toNat + 1 + (q-p).toNat = q.toNat by omega] at check
  have triangle : UnequalHigh.pairCount (H-(q-p).toNat) ≤
      (PairCells.shortCells p q h).card := by
    rw [UnequalHigh.pair_eq,StarLow.short_count,StarLow.shorts]
    exact Nat.choose_le_choose 2 (by omega)
  exact ADJointCell.certified ready win (room.trans width) check (by omega)

theorem step (w : Witness F n c W) (hr : Right F c) (hm : H ≤ W.card)
    (hu : n-1 ≤ M) (ready : ADCommonPrice.Ready D N) (width : M ≤ N)
    (valid : Valid D M H t) : ADSchedule.First F n c t := by
  intro B act
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hw : (n-1)/1 ≤ M := by simpa using hu
  have hp := price.trans (certified ready valid feasible hm ((StarWidths.room w.point 1).trans hw)
    width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

private theorem small : checks chart98 92 6 6340 0 21 = true := by decide +kernel
private theorem a21 : checks chart98 92 6 6340 21 1 = true := by decide +kernel
private theorem a22 : checks chart98 92 6 6340 22 1 = true := by decide +kernel
private theorem a23 : checks chart98 92 6 6340 23 1 = true := by decide +kernel
private theorem a24 : checks chart98 92 6 6340 24 1 = true := by decide +kernel
private theorem a25 : checks chart98 92 6 6340 25 1 = true := by decide +kernel
private theorem a26 : checks chart98 92 6 6340 26 1 = true := by decide +kernel
private theorem large : checks chart98 92 6 6340 27 65 = true := by decide +kernel

theorem valid92 : Valid chart98 92 6 6340 := by
  intro a ha
  by_cases h0 : a < 21
  · exact checked small (by omega) (by omega)
  by_cases h1 : a < 22
  · exact checked a21 (by omega) (by omega)
  by_cases h2 : a < 23
  · exact checked a22 (by omega) (by omega)
  by_cases h3 : a < 24
  · exact checked a23 (by omega) (by omega)
  by_cases h4 : a < 25
  · exact checked a24 (by omega) (by omega)
  by_cases h5 : a < 26
  · exact checked a25 (by omega) (by omega)
  by_cases h6 : a < 27
  · exact checked a26 (by omega) (by omega)
  exact checked large (by omega) (by omega)

theorem first (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card) (hu : n ≤ 93)
    (ready : ADCommonPrice.Ready chart98 98) : ADSchedule.First F n c 6340 :=
  step (M := 92) w hr hm (by omega) ready (by decide) valid92

end
end Conjectures.Erdos272.Middle.ADJointFirst
