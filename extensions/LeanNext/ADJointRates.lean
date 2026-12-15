module

public import LeanNext.ADJointLimit
public import LeanNext.ADLowerCosts

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
For a fixed upper bound on the largest visiting interval, only the
difference from the smallest allowed length enters the two corner losses.
These five checks therefore cover the twenty heights from 6 through 25. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointRates
open Finset
open ADCommonData (chart98)
open UnequalHigh (exceptional pairCount)
open ADLowerCosts (price)
open scoped BigOperators
noncomputable section

variable {n h m : ℕ}

def span : ℕ → ℕ
  | 6 | 7 | 25 => 26
  | 8 | 9 | 23 | 24 => 25
  | 10 | 22 => 24
  | 11 | 12 | 13 | 15 | 20 | 21 => 23
  | _ => 22

def fee : ℕ → ℕ
  | 26 => 5360
  | 25 => 5285
  | 24 => 5210
  | 23 => 5120
  | _ => 5030

def charge : ℕ → ℕ
  | 6 => 5420
  | 7 | 25 => 5360
  | 8 | 24 => 5305
  | 9 | 23 => 5285
  | 10 | 22 => 5210
  | 11 | 21 => 5190
  | 12 | 13 | 15 | 20 => 5120
  | 14 | 16 | 19 => 5075
  | 17 | 18 => 5030
  | _ => 6340

def conditions (n h : ℕ) :=
  let M := price n h
  let L := h+span h
  let p := charge h
  22 ≤ span h ∧ span h ≤ 26 ∧ L ≤ 56 ∧ fee (span h) ≤ p ∧ p ≤ 6340 ∧
    115*(3*M-2)+6340 ≤ 115*(4*M-4)+p ∧
    115*(3*M-4+(n-(L+1))+20)+6340 ≤ 115*(4*M-4)+p ∧
    pairCount (n-1)-h-exceptional n ≤ 2*pairCount (n-1-h)

instance (n h : ℕ) : Decidable (conditions n h) := by
  unfold conditions
  infer_instance

section
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem checked (lo : 22 ≤ m) (hi : m ≤ 26) :
    ADJointLimit.check chart98 98 m (fee m) = true := by
  interval_cases m <;> decide +kernel

private theorem small : ∀ i ∈ range 5, ∀ h ∈ Icc 6 22, conditions (80+i) h := by
  decide +kernel

private theorem large : ∀ i ∈ range 5, ∀ h ∈ Icc 6 25, conditions (85+i) h := by
  decide +kernel

end

theorem holds (hn : 80 ≤ n) (hu : n ≤ 89) (lo : 6 ≤ h) (hi : h ≤ 25)
    (room : 85 ≤ n ∨ h ≤ 22) : conditions n h := by
  by_cases mid : 85 ≤ n
  · have h0 := large (n-85) (mem_range.mpr (by omega)) h (mem_Icc.mpr ⟨lo,hi⟩)
    rwa [show 85+(n-85) = n by omega] at h0
  have h0 := small (n-80) (mem_range.mpr (by omega)) h (mem_Icc.mpr (by omega))
  rwa [show 80+(n-80) = n by omega] at h0

theorem upper (hi : 25 < h) : charge h = 6340 := by
  unfold charge
  split <;> omega

end
end Conjectures.Erdos272.Middle.ADJointRates
