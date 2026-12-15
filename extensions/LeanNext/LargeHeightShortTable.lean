module

public import LeanNext.LargeHeightShortTest
public import LeanNext.LargeHeightAnySharp
public import LeanNext.LargeHeightTest

/-!
Proposition lg:high in paper/tex/large.tex. At each height test only
the least second minimum claimed. The comparison remains valid for
any larger second minimum. All entries use both witnesses and the
actual height of the first one.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightShortTable
open Finset WorstPoint ReserveGrid
open LargeHeightAnySharp (expense oriented)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {F : Family} {c x : ℤ} {W Y : Block}

def floorHeight (n : ℕ) :=
  if n < 175 then 17 else if n < 225 then 18 else if n < 250 then 19
  else if n < 275 then 20 else if n < 296 then 21 else 22

def threshold (n h : ℕ) := max 4 (
  if n < 114 then
    if 38 ≤ h then 4 else if 36 ≤ h then 5 else if 35 ≤ h then 6
    else if 32 ≤ h then 8 else if 28 ≤ h then 9 else 10
  else if n < 140 then
    if 42 ≤ h then 4 else if 39 ≤ h then 6 else if 38 ≤ h then 7
    else if 36 ≤ h then 8 else if 30 ≤ h then 9 else if 18 ≤ h then 10 else 12
  else if n < 160 then
    if 42 ≤ h then 4 else if 40 ≤ h then 5 else if 38 ≤ h then 6
    else if 34 ≤ h then 7 else if 32 ≤ h then 8 else if 26 ≤ h then 9
    else if 18 ≤ h then 10 else 14
  else if n < 175 then
    if 39 ≤ h then 4 else if 38 ≤ h then 5 else if 34 ≤ h then 6
    else if 31 ≤ h then 7 else if 30 ≤ h then 8 else if 24 ≤ h then 9
    else if 19 ≤ h then 10 else if 18 ≤ h then 11 else 15
  else if n < 200 then
    if 38 ≤ h then 4 else if 35 ≤ h then 5 else if 32 ≤ h then 6
    else if 30 ≤ h then 7 else if 28 ≤ h then 8 else if 21 ≤ h then 9
    else if 20 ≤ h then 10 else if 19 ≤ h then 12 else 13
  else if n < 225 then
    if 34 ≤ h then 4 else if 32 ≤ h then 5 else if 30 ≤ h then 6
    else if 28 ≤ h then 7 else if 26 ≤ h then 8 else if 22 ≤ h then 9
    else if 21 ≤ h then 10 else if 20 ≤ h then 12 else if 19 ≤ h then 13 else 16
  else if n < 250 then
    if 32 ≤ h then 4 else if 31 ≤ h then 5 else if 30 ≤ h then 6
    else if 26 ≤ h then 7 else if 23 ≤ h then 8 else if 22 ≤ h then 9
    else if 21 ≤ h then 12 else if 20 ≤ h then 15 else 16
  else if n < 275 then
    if 31 ≤ h then 4 else if 30 ≤ h then 5 else if 27 ≤ h then 6
    else if 24 ≤ h then 7 else if 23 ≤ h then 9 else if 22 ≤ h then 11
    else if 21 ≤ h then 14 else 18
  else
    if 30 ≤ h then 4 else if 28 ≤ h then 5 else if 26 ≤ h then 6
    else if 24 ≤ h then 7 else if 23 ≤ h then 11 else if 22 ≤ h then 13 else 18)

def upper (n : ℕ) := if n < 160 then 2+n/2 else LargeHeightTest.floorHeight n

def trial (n h : ℕ) :=
  LargeHeightShortTest.test n h (threshold n h) (expense n h)

def row (n : ℕ) :=
  scan (fun i => trial n (floorHeight n+i)) (upper n-floorHeight n)

theorem cover (w : Witness F n c W) (hr : Right F c)
    (r : Second F c x Y) (hn : 100 ≤ n) (hu : n ≤ 299)
    (size : 17 ≤ W.card) (cut : 4+(n-92)/12 < W.card)
    (hk : threshold n W.card ≤ Y.card) (test : trial n W.card = true) :
    F.card ≤ szabo n := by
  have bill := oriented w hr hn hu size cut
  have low : 4 ≤ threshold n W.card := le_max_left _ _
  exact LargeHeightShortTest.checked w r hu (by omega) low hk bill test

theorem from_row (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (hk : threshold n W.card ≤ Y.card) (top : W.card ≤ 1+n/2)
    (check : row n = true) : F.card ≤ szabo n := by
  by_cases done : upper n ≤ W.card
  · unfold upper at done
    split at done
    · omega
    have low : 4 ≤ threshold n W.card := le_max_left _ _
    exact LargeHeightTest.bound w r (low.trans hk) (by omega) hu done top
  have above : 17 ≤ W.card ∧ 4+(n-92)/12 < W.card := by
    unfold floorHeight at hm
    split_ifs at hm <;> omega
  have passed := scan_block (f := trial n) (start := floorHeight n)
    (len := upper n-floorHeight n) (i := W.card) check hm (by omega)
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact cover w hr r hn hu above.1 above.2 hk passed
  have rev := cover (UnequalCentre.reverse_witness w) hr (UnequalCentre.reverse_second r n)
    hn hu (by simpa using above.1) (by simpa using above.2)
    (by simpa using hk) (by simpa using passed)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.LargeHeightShortTable
