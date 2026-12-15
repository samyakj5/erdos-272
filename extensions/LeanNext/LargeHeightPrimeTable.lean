module

public import LeanNext.LargeHeightPrimeTest
public import LeanNext.LargeHeightShortTable

/-!
The first prime-grid descent in Proposition lg:high of
paper/tex/large.tex. Only new thresholds invoke the step-two
comparison. The three candidate slopes differ by one unit of
the common multiplier after dividing by seven.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPrimeTable
open Finset WorstPoint ReserveGrid
open LargeHeightShortTable (floorHeight)
open LargeHeightAnySharp (expense oriented)
open LargeHeightPrimeTest (target test)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {F : Family} {c x : ℤ} {W Y : Block}

def mark (n h : ℕ) :=
  if h < 18 then 18
  else if n < 114 then
    if 35 ≤ h then 4 else if 32 ≤ h then 6 else if 31 ≤ h then 7
    else if 28 ≤ h then 8 else if 24 ≤ h then 9 else 10
  else if n < 140 then
    if 38 ≤ h then 4 else if 35 ≤ h then 6 else if 32 ≤ h then 7
    else if 30 ≤ h then 8 else if 24 ≤ h then 9 else 10
  else if n < 160 then
    if 36 ≤ h then 4 else if 34 ≤ h then 5 else if 30 ≤ h then 6
    else if 26 ≤ h then 8 else 9
  else if n < 175 then
    if 32 ≤ h then 4 else if 31 ≤ h then 5 else if 30 ≤ h then 6
    else if 26 ≤ h then 7 else if 24 ≤ h then 8 else 9
  else if n < 200 then
    if 31 ≤ h then 4 else if 30 ≤ h then 5 else if 27 ≤ h then 6
    else if 24 ≤ h then 7 else if 21 ≤ h then 8 else if 19 ≤ h then 9 else 10
  else if n < 225 then
    if 30 ≤ h then 4 else if 28 ≤ h then 5 else if 26 ≤ h then 6
    else if 22 ≤ h then 7 else if 21 ≤ h then 8 else if 20 ≤ h then 9
    else if 19 ≤ h then 10 else 18
  else if n < 250 then
    if 28 ≤ h then 4 else if 27 ≤ h then 5 else if 24 ≤ h then 6
    else if 22 ≤ h then 7 else if 21 ≤ h then 8 else 18
  else if n < 275 then
    if 27 ≤ h then 4 else if 26 ≤ h then 5 else if 23 ≤ h then 6
    else if 22 ≤ h then 7 else if 21 ≤ h then 10 else 18
  else
    if 26 ≤ h then 4 else if 24 ≤ h then 5 else if 23 ≤ h then 6
    else if 22 ≤ h then 9 else 18

def threshold (n h : ℕ) := min (LargeHeightShortTable.threshold n h) (mark n h)

def trial (n h : ℕ) : Bool :=
  let k := mark n h
  let E := expense n h
  let t := target n h k E
  decide (LargeHeightShortTable.threshold n h ≤ k) ||
    (decide (4 ≤ k ∧ 2*k ≤ n) && (test n h k E t ||
      (test n h k E (t+1) || test n h k E (t-1))))

def row (n : ℕ) :=
  scan (fun i => trial n (floorHeight n+i)) (2+n/2-floorHeight n)

theorem cover (w : Witness F n c W) (hr : Right F c) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299)
    (size : 17 ≤ W.card) (cut : 4+(n-92)/12 < W.card)
    (enough : mark n W.card ≤ Y.card)
    (new : ¬ LargeHeightShortTable.threshold n W.card ≤ Y.card)
    (passed : trial n W.card = true) : F.card ≤ szabo n := by
  have bill := oriented w hr hn hu size cut
  simp only [trial,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at passed
  rcases passed with old|⟨⟨hk,room⟩,yes⟩
  · exact (new (old.trans enough)).elim
  rcases yes with mid|up|down
  · exact LargeHeightPrimeTest.checked w r hu (by omega) hk room enough bill mid
  · exact LargeHeightPrimeTest.checked w r hu (by omega) hk room enough bill up
  exact LargeHeightPrimeTest.checked w r hu (by omega) hk room enough bill down

theorem from_row (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (hk : threshold n W.card ≤ Y.card) (top : W.card ≤ 1+n/2)
    (base : LargeHeightShortTable.row n = true)
    (check : row n = true) : F.card ≤ szabo n := by
  by_cases done : LargeHeightShortTable.threshold n W.card ≤ Y.card
  · exact LargeHeightShortTable.from_row w r hn hu hm done top base
  have enough : mark n W.card ≤ Y.card := by unfold threshold at hk; omega
  have above : 17 ≤ W.card ∧ 4+(n-92)/12 < W.card := by
    unfold floorHeight at hm
    split_ifs at hm <;> omega
  have passed := scan_block (f := trial n) (start := floorHeight n)
    (len := 2+n/2-floorHeight n) (i := W.card) check hm (by omega)
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact cover w hr r hn hu above.1 above.2 enough done passed
  have rev := cover (UnequalCentre.reverse_witness w) hr (UnequalCentre.reverse_second r n)
    hn hu (by simpa using above.1) (by simpa using above.2)
    (by simpa using enough) (by simpa using done) (by simpa using passed)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.LargeHeightPrimeTable
