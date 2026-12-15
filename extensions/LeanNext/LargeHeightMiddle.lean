module

public import LeanNext.SmallBridgeCost

/-!
Proposition lg:high of paper/tex/large.tex. Use the intermediate-board
outside reservation also at height sixteen. Combining this with the
weighted first-hit estimate yields coverage between the low and
high minimum bounds for k = 4.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightMiddle
open Finset WorstPoint Holes CoverGraph
open ReserveGrid (Right)
open LargeHeightAnySharp (throughRate)
open SmallBridgeReserve (amount expense slot)
open SmallBridge (minimum paid_sound test)
open SmallHeight (secondPrice steps_eq)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n : ℕ} {c x : ℤ} {W Y : Block}

theorem oriented (w : Witness F n c W) (hr : Right F c)
    (hn : 160 ≤ n) (hu : n ≤ 219) (hm : 16 ≤ W.card) :
    HighAvoid.Charge F n c (expense n W.card) := by
  obtain ⟨B,ho,hq,reserve⟩ := ADMidBlock.outside w hn hu (by omega)
  let flag := decide (StarEarly.active F c).Nonempty
  have mark : flag = true ↔ (StarEarly.active F c).Nonempty := by simp [flag]
  have cost := ADMultiCharge.aggregateAt (throughRate flag) w (by omega) (LargeHeightAnySharp.extra n W.card flag)
    ho hq reserve (fun _ hd => slot w hr (by omega) hm B hd mark) (by
      intro i hi
      simp only [LargeHeightAnySharp.extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
      exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega)))
  have close : ∑ d ∈ Icc 1 19, LargeHeightAnySharp.extra n W.card flag d =
      ∑ d ∈ Icc 1 n, LargeHeightAnySharp.extra n W.card flag d := by
    apply sum_subset
    · intro i hi
      have := mem_Icc.mp hi
      exact mem_Icc.mpr (by omega)
    intro i hi absent
    have low := (mem_Icc.mp hi).1
    have big : 19 < i := by
      by_contra! bad
      exact absent (mem_Icc.mpr ⟨low,bad⟩)
    have width : (n-1)/i < 15 :=
      (Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega)
    simp only [LargeHeightAnySharp.extra,ite_eq_right (show ¬ i ≤ 6 by omega),StarEarly.fee,capacity,
      ite_eq_left (show (n-1)/i+1 < W.card by omega),Nat.zero_div,Nat.mul_zero]
  have total : amount n W.card flag ≤ expense n W.card := by
    unfold SmallBridgeReserve.expense
    cases flag
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [amount,ADFinal.total_eq,ADFinal.total_eq,close] at total
  exact cost.trans (Nat.add_le_add_left total _)

theorem minimum_le (w : Witness F n c W) (hr : Right F c) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (hn : 160 ≤ n) (hu : n ≤ 219) (hm : 16 ≤ W.card) (bad : szabo n < F.card) :
    minimum n W.card ≤ 115*(gaps F c).card := by
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have charge := oriented w hr hn hu hm
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have total := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  unfold HighAvoid.Charge at charge
  unfold szabo at bad
  unfold minimum SmallHeight.pairs
  rw [← Nat.choose_two_right]
  omega

theorem sufficient (w : Witness F n c W) (hr : Right F c) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (room : 2*Y.card ≤ n) (hn : 160 ≤ n) (hu : n ≤ 219)
    (hm : 16 ≤ W.card) (pass : test n Y.card W.card = true) : F.card ≤ szabo n := by
  by_contra! bad
  have need := minimum_le w hr r low hn hu hm bad
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have price := HighAvoid.avoiders w r
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [← eq,HighAvoid.allowance,HighAvoid.width,ite_eq_left lt] at price
  obtain ⟨p,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have bill := SmallHeight.weighted_away w r lt room (by omega) (by omega)
  have ok : SmallBridge.paid n (W.card-5) (Y.card-1-2) (n/(W.card-2))
      (regularCap n Y.card+4*(1+((n-1).choose 2-(n-1-W.card).choose 2)))
      (secondPrice n (Y.card-1)) (4*szabo n)
      (HighAvoid.layers (Y.card-1) (Y.card-1) (n-1)) (minimum n W.card) = true := by
    simpa only [test,steps_eq,szabo,base,Nat.choose_two_right,SmallHeight.pairs] using pass
  have fit := paid_sound (by omega : 0 < n) price need (by omega) area bill ok
  have family := w.divide
  omega

def start (h : ℕ) :=
  if h = 16 ∨ h = 27 then 198 else if h = 26 then 197
  else if h = 17 ∨ h = 25 then 196 else if h = 18 ∨ 23 ≤ h then 195 else 194

def trial (n h : ℕ) := decide (n < start h) || test n 4 h

def row (n : ℕ) := scan (fun i => trial n (16+i)) 12

section
set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem first : scan (fun i => row (194+i)) 13 = true := by decide +kernel
private theorem last : scan (fun i => row (207+i)) 13 = true := by decide +kernel

end

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : start W.card ≤ n) (hu : n ≤ 219) (hk : Y.card = 4)
    (hm : 16 ≤ W.card) (ht : W.card ≤ 27) : F.card ≤ szabo n := by
  have low : 194 ≤ n := by unfold start at hn; split_ifs at hn <;> omega
  have passed : row n = true := by
    by_cases small : n < 207
    · exact scan_block (f := row) (start := 194) (len := 13) first low small
    exact scan_block (f := row) (start := 207) (len := 13) last (by omega) (by omega)
  have good := scan_block (f := trial n) (i := W.card) (start := 16) (len := 12)
    passed hm (by omega)
  simp only [trial,Bool.or_eq_true,decide_eq_true_eq] at good
  have test4 := good.resolve_left (not_lt.mpr hn)
  rw [← hk] at test4
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact sufficient w hr r (by omega) (by omega) (by omega) (by omega) hu hm test4
  have lowY : 4 ≤ Y.card := hk.ge
  have lt : Y.card < W.card := by omega
  have room : 2*Y.card ≤ n := by omega
  have rev := sufficient (UnequalCentre.reverse_witness w) hr (UnequalCentre.reverse_second r n)
    (by simpa using lowY) (by simpa using lt) (by simpa using room)
    (by omega) hu (by simpa using hm) (by simpa using test4)
  rwa [reflect_card] at rev

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 198 ≤ n) (hu : n ≤ 219) (hk : Y.card = 4)
    (hm : 16 ≤ W.card) (ht : W.card ≤ 27) : F.card ≤ szabo n :=
  bound w r (le_trans (by unfold start; split_ifs <;> decide) hn) hu hk hm ht

end
end Conjectures.Erdos272.Middle.LargeHeightMiddle
