module

public import LeanNext.LargeHeightPlaneCharge
public import LeanNext.LargeHeightSepTest

/-!
Proposition lg:high of paper/tex/large.tex. Convert a rational plane
price to the minimum number of crooked avoiding rows necessary in
a counterexample, then apply the separator test.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPlaneTest
open Finset WorstPoint Holes CoverGraph ReserveGrid
open LargeHeightPlaneSlot (Offer)
open SmallBridgeExtend (outlay)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n k h b f : ℕ} {c x : ℤ} {W Y : Block}

def charge (n k h b f : ℕ) :=
  let P := regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)))
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  let D := 4*(115*(n+(n-1)/4)+15*SmallHeight.pairs (n-1-h))+b*(n+1)^2
  let E := 4*(outlay n h+f)
  115*((D+b*R-E-b*P+(459+4*b))/(460+4*b))

set_option maxHeartbeats 3000000 in
theorem raised (w : Witness F n c W) (hr : Right F c) (r : Second F c x Y)
    (low : 4 ≤ Y.card) (lt : Y.card < W.card)
    (hn : 160 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (hh : W.card ≤ 30)
    (price : Offer b f) (bad : szabo n < F.card) :
    charge n Y.card W.card b f ≤ 115*(gaps F c).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have family := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  obtain ⟨p,data⟩ := w.data
  have eq := data.atlas.eq
  have bill := LargeHeightPlaneCharge.oriented w hr hn hu hm hh price
  simp only [charge,SmallHeight.pairs,← Nat.choose_two_right]
  unfold szabo base at bad
  unfold base at num
  rcases price with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

def test (n k h b f : ℕ) :=
  LargeHeightSepTest.test n k h (charge n k h b f)

theorem direct (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (room : 2*Y.card ≤ n)
    (hn : 160 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (hh : W.card ≤ 30)
    (price : Offer b f) (pass : test n Y.card W.card b f = true) :
    F.card ≤ szabo n := by
  have oriented {G : Family} {C V : Block} {p u : ℤ}
      (z : Witness G n p C) (a : Second G p u V) (hr : Right G p)
      (h0 : 4 ≤ V.card) (h1 : V.card < C.card) (h2 : 2*V.card ≤ n)
      (size : 16 ≤ C.card) (upper : C.card ≤ 30)
      (check : test n V.card C.card b f = true) : G.card ≤ szabo n :=
    LargeHeightSepTest.sufficient z a h0 h1 h2 (by omega) (by omega) check
      (raised z hr a h0 h1 hn hu size upper price)
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w r hr low lt room hm hh pass
  have rev := oriented (UnequalCentre.reverse_witness w) (UnequalCentre.reverse_second r n) hr
    (by simpa using low) (by simpa using lt) (by simpa using room)
    (by simpa using hm) (by simpa using hh) (by simpa using pass)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.LargeHeightPlaneTest
