module

public import LeanNext.ADJointEnd
public import LeanNext.ADClipTen
public import LeanNext.ADClipSeven

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
The gap count for visiting intervals gives a change of threshold.
Retain only the flat bound beyond the range in which the rooted
estimate determines the graph budget. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointMarkRates
open Finset WorstPoint ReserveGrid
open CoverGraph (Price avoidRows)
open ADJointData (amount)
open StarIntervalTable (scan scan_block)
open scoped BigOperators
noncomputable section

variable {n h : ℕ}

def saving (h : ℕ) :=
  if 14 ≤ h ∧ h ≤ 15 then 8 else if 12 ≤ h ∧ h ≤ 13 then 7 else
    if 10 ≤ h ∧ h ≤ 11 then 6 else ADJointNarrow.saving h

theorem price_ok {F : Family} {W : Block} {c : ℤ}
    (w : Witness F n c W) (hu : n ≤ 87) (hm : 6 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-saving W.card) := by
  unfold saving
  split
  · exact ADClipSeven.eight w (by omega) hu
  split
  · exact ADClipSeven.seven w (by omega) hu
  split
  · exact ADClipTen.six w (by omega) hu
  exact ADJointEnd.price_ok w hu hm

theorem enough (hn : 80 ≤ n) (top : h ≤ 1+n/2) : 2 ≤ n-saving h := by
  unfold saving ADJointNarrow.saving ADJointFlexible.saving
  split_ifs <;> omega

def baseFee (h : ℕ) := if 10 ≤ h ∧ h ≤ 16 then ADJointWide.baseFee h else 3440

def target (h a : ℕ) :=
  max (baseFee h+115*(14+a-h-8)) (6340-115*(35-a))

def charge (n h a : ℕ) :=
  if 25 ≤ h then 5660 else if ADJointFlexible.applyCut n h then target h a else 6340

def row (n h : ℕ) :=
  let p := charge n h (saving h)
  if 25 ≤ h then ADJointEmpty.row amount p n h (n-saving h)
  else ADJointShift.row amount p n h (n-saving h)

def band (n low len : ℕ) := scan (fun j => row n (low+j)) len

theorem band_ok {low len : ℕ} (ok : band n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row n h = true :=
  scan_block (f := row n) ok hl hu

end
end Conjectures.Erdos272.Middle.ADJointMarkRates
