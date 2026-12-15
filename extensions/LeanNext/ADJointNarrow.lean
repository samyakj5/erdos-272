module

public import LeanNext.ADJointWide
public import LeanNext.ADJointEmpty

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
Use the refined cross class in the short middle band. At height 25
separate the empty mask, so each missing triple earns its own credit. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointNarrow
open Finset WorstPoint ReserveGrid
open ADCommonData (chart98 chart49)
open ADJointData (amount)
open StarIntervalTable (scan scan_block)
open scoped BigOperators
noncomputable section

variable {n h : ℕ}

def saving (h : ℕ) :=
  if h = 16 then 9 else if h = 14 then 7 else
    if h = 11 ∨ h = 12 then 6 else ADJointFlexible.saving h

def charge (n h : ℕ) :=
  if h = 25 then 5979 else
    if 10 ≤ h ∧ h ≤ 16 then ADJointWide.target h (saving h)
    else ADJointFlexible.charge n h (saving h)

def row (n h : ℕ) :=
  if h = 25 then ADJointEmpty.row amount (charge n h) n h (n-saving h)
  else ADJointShift.row amount (charge n h) n h (n-saving h)

def band (n low len : ℕ) := scan (fun j => row n (low+j)) len

theorem band_ok {low len : ℕ} (ok : band n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row n h = true :=
  scan_block (f := row n) ok hl hu

end
end Conjectures.Erdos272.Middle.ADJointNarrow
