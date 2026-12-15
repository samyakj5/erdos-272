module

public import LeanNext.ADReachSmall
public import LeanNext.StarLow

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, eq:pairs-window.
Each aligned residue class gives two intervals of lengths at least h.
This caps each exposed tail by w−h. When their combined span exceeds
w−h+8 the omitted triangle of short cells gives an additional saving.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADResidues
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open scoped BigOperators Classical
noncomputable section

variable {n h d w i t L R : ℕ} {F : Family} {W : Block} {c α p q β : ℤ}
  {B : Finset ℕ}

/-- If the two exposed tails have total length w−1−i, at least
choose(h−i,2) short cells occur. The base case covers all smaller
widths, including the possibility that just one tail controls the bill. -/
def cutoff (w h : ℕ) : ℕ → ℕ
  | 0 => ADMixedTwo.cost (w-h+8)
  | i+1 => max (cutoff w h i)
    (ADMixedTwo.cost (w-i) - 15*UnequalHigh.pairCount (h-i))

def newCharge (w h : ℕ) := cutoff w h (h-8)

theorem base_le (w h t : ℕ) : ADMixedTwo.cost (w-h+8) ≤ cutoff w h t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (le_max_left ..)

theorem part_le (hi : i < t) :
    ADMixedTwo.cost (w-i) - 15*(h-i).choose 2 ≤ cutoff w h t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [cutoff]
    by_cases lt : i < t
    · exact (ih lt).trans (le_max_left ..)
    rw [show i = t by omega,UnequalHigh.pair_eq]
    exact le_max_right ..

theorem budget (win : Feasible h R α p q β p) (hm : 8 ≤ h)
    (hw : L+R ≤ w) (width : w ≤ 69) :
    corrected 115 h d L B α p q β p ≤ (newCharge w h : ℤ) := by
  have old := ADMixedTwo.corrected_at (d := d) (B := B) win hm hw width
  let a := (p-α).toNat
  let b := (β-q).toNat
  let u := max (a+b+1) (max a b+8)
  change corrected 115 h d L B α p q β p ≤
    (ADMixedTwo.cost u : ℤ) - 15*(PairCells.shortCells p q h).card at old
  by_cases short : u ≤ w-h+8
  · have le : ADMixedTwo.cost u ≤ newCharge w h :=
      (ADMixedTwo.mono short).trans (base_le w h _)
    omega
  obtain ⟨pos,lower,_,mid,upper,top,first,last⟩ := win
  have side : u = a+b+1 ∧ u ≤ w ∧ (q-p:ℤ) ≤ w-u := by
    unfold u a b
    unfold u a b at short
    omega
  have hi : w-u < h-8 := by omega
  have cost : ADMixedTwo.cost u - 15*(h-(w-u)).choose 2 ≤ newCharge w h := by
    have hp := part_le (w := w) (h := h) hi
    rwa [show w-(w-u) = u by omega] at hp
  have triangle : (h-(w-u)).choose 2 ≤ (PairCells.shortCells p q h).card := by
    rw [StarLow.short_count,StarLow.shorts]
    exact Nat.choose_le_choose 2 (by omega)
  omega

theorem step_price (w : Witness F n c W) (hr : Right F c) (hm : 8 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ StarEarly.active F c) (width : (n-1)/d ≤ 69) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (newCharge ((n-1)/d) W.card) := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (budget feasible hm (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

def cap (n h d : ℕ) :=
  if d = 1 then 12200 else min (ADReachSmall.cap n h d) (newCharge ((n-1)/d) h)

theorem mixed (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 113)
    (hm : 8 ≤ W.card) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (cap n W.card d) := by
  have old := ADReachSmall.mixed w hr hn (by omega) hm B act
  by_cases one : d = 1
  · rw [cap,ite_eq_left one]
    rwa [ADReachSmall.cap,ite_eq_left one] at old
  rw [cap,ite_eq_right one]
  rcases le_total (ADReachSmall.cap n W.card d) (newCharge ((n-1)/d) W.card) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  have hd := (mem_Icc.mp (mem_filter.mp act).1).1
  have width : (n-1)/d ≤ 69 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr (by omega))
  exact step_price w hr hm B act width

end
end Conjectures.Erdos272.Middle.ADResidues
