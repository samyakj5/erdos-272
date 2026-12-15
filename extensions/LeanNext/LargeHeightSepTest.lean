module

public import LeanNext.LargeHeightSeparator
public import LeanNext.SmallBridgeSeparator
public import LeanNext.ADSharpHigh
public import LeanNext.LargeHeightColumns

/-!
Propositions lg:separator and lg:high of paper/tex/large.tex.
Combine the endpoint compression, repeated-label price and
reservation for the crooked rows avoiding the chosen point.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSepTest
open Finset WorstPoint Holes CoverGraph
open SevenBridge (scale rate signed overhead steps)
open LargeHeightSepArithmetic (endpoints enough end_sound enough_sound)
open LargeHeightSeparator (labels geometry marked cover)
open SmallHeight (secondPrice)
open ReserveGrid (Right)
open LargeHeightAnySharp (throughRate)
open SmallBridgeReserve (amount expense slot)
open SmallBridge (minimum)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n h k N : ℕ} {c x : ℤ} {W Y : Block}

def main (n k h N : ℕ) :=
  let P := regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)))
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  let T := 2*secondPrice n (k-1)+overhead n h (k-1)
  let d := n/(h-2)
  signed n h && enough (n+1) d (scale n) (rate n h) P R T &&
    endpoints (n+1-2*d) P R T N (steps n h)

def test (n k h N : ℕ) :=
  main n k h N || LargeHeightColumns.test n k h N

set_option maxHeartbeats 3000000 in
theorem sufficient (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ W.card) (pass : test n Y.card W.card N = true)
    (need : szabo n < F.card → N ≤ 115*(gaps F c).card) : F.card ≤ szabo n := by
  simp only [test,Bool.or_eq_true] at pass
  rcases pass with pass|old
  case inr => exact LargeHeightColumns.sufficient w r low lt room hi lo old need
  by_contra! bad
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have family := w.divide
  simp only [main,Bool.and_eq_true] at pass
  obtain ⟨⟨ok,first⟩,last⟩ := pass
  obtain ⟨o,data⟩ := w.data
  have atlas := data.atlas
  have weight := SmallBridgeColumns.away w r lt room hi lo ok
  have large := enough_sound first weight atlas.eq (by
    unfold SmallHeight.pairs
    simp only [← Nat.choose_two_right]
    unfold szabo base at bad
    omega)
  have size : W.card ≤ n :=
    (card_le_card (w.inside (avoids_sub _ _ w.misses))).trans_eq (card_board n)
  have pos : 0 < n/(W.card-2) :=
    Nat.div_pos (by omega) (by omega)
  have sub : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have geom := geometry w.good w.inside sub atlas (marked w lo) pos large.1 large.2
  have bill := HeightSeparatorCost.away w r lt room hi lo (cover F c)
  have fit := end_sound last bill (need bad) geom
  unfold SmallHeight.pairs at fit
  simp only [← Nat.choose_two_right] at fit
  unfold szabo base at bad
  omega

/-- At the short end of this range use the corresponding block
reservation for 150 through 159. -/
theorem short (w : Witness F n c W) (hr : Right F c)
    (hn : 150 ≤ n) (hu : n ≤ 159) (hm : 16 ≤ W.card) :
    HighAvoid.Charge F n c (expense n W.card) := by
  obtain ⟨B,ho,hq,reserve⟩ := ADSharpHigh.outside w hn hu (by omega)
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
    unfold expense
    cases flag
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [amount,ADFinal.total_eq,ADFinal.total_eq,close] at total
  exact cost.trans (Nat.add_le_add_left total _)

theorem minimum_le (w : Witness F n c W) (hr : Right F c) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (hn : 150 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (bad : szabo n < F.card) :
    minimum n W.card ≤ 115*(gaps F c).card := by
  by_cases large : 220 ≤ n
  · exact SmallBridge.minimum_le w r low large hu hm bad
  by_cases mid : 160 ≤ n
  · exact LargeHeightMiddle.minimum_le w hr r low mid (by omega) hm bad
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have charge := short w hr hn (by omega) hm
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have total := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  unfold HighAvoid.Charge at charge
  unfold szabo at bad
  unfold minimum SmallHeight.pairs
  rw [← Nat.choose_two_right]
  omega

theorem apply_test (w : Witness F n c W) (r : Second F c x Y)
    (hn : 150 ≤ n) (hu : n ≤ 299) (low : 4 ≤ Y.card) (lt : Y.card < W.card)
    (room : 2*Y.card ≤ n) (hm : 16 ≤ W.card)
    (pass : test n Y.card W.card (minimum n W.card) = true) : F.card ≤ szabo n := by
  have oriented {G : Family} {C V : Block} {p u : ℤ}
      (z : Witness G n p C) (a : Second G p u V) (hr : Right G p)
      (h0 : 4 ≤ V.card) (h1 : V.card < C.card) (h2 : 2*V.card ≤ n) (size : 16 ≤ C.card)
      (check : test n V.card C.card (minimum n C.card) = true) :
      G.card ≤ szabo n :=
    sufficient z a h0 h1 h2 (by omega) (by omega) check
      (minimum_le z hr a h0 hn hu size)
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w r hr low lt room hm pass
  have rev := oriented (UnequalCentre.reverse_witness w) (UnequalCentre.reverse_second r n) hr
    (by simpa using low) (by simpa using lt) (by simpa using room)
    (by simpa using hm) (by simpa using pass)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.LargeHeightSepTest
