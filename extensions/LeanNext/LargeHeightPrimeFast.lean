module

public import LeanNext.LargeHeightFast
public import LeanNext.LargeHeightPrimeTable

/-!
The prime-grid descent of Proposition lg:high in paper/tex/large.tex.
Use the same verified lookup for the local tariff and its rebates.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPrimeFast
open WorstPoint (capacity)
open LargeHeightPrimeShort (demand)
open LargeHeightLinear (needed)
open LargeHeightPrimeTable (mark)
open LargeHeightPrimeTest (passes)
open LargeHeightShortTable (floorHeight)
open LargeHeightAnySharp (expense)
open LargeHeightLookup (price basic rebate)
open StarIntervalTable (scan)
noncomputable section

def target (n h k E : ℕ) :=
  let ordinary := demand n h k - capacity k ((n-1)/2)/4 - needed n h E
  max 1 (min (price h/7) ((HighTariff.w0 ordinary-3)/8))

def test (n h k E t : ℕ) : Bool :=
  let q := price h
  let u := rebate n h
  let s := 7*t
  decide (s ≤ q) && (passes n h k E (min (basic k) s) 0 q u t ||
    (decide (10 ≤ k) && passes n h k E (min (price k) s) (rebate n k) q u t))

def trial (n h : ℕ) : Bool :=
  let k := mark n h
  let E := expense n h
  let t := target n h k E
  decide (LargeHeightShortTable.threshold n h ≤ k) ||
    (decide (4 ≤ k ∧ 2*k ≤ n) && (test n h k E t ||
      (test n h k E (t+1) || test n h k E (t-1))))

def row (n : ℕ) :=
  scan (fun i => trial n (floorHeight n+i)) (2+n/2-floorHeight n)

theorem test_eq (n h k E t : ℕ) :
    test n h k E t = LargeHeightPrimeTest.test n h k E t := by
  simp only [test,LargeHeightPrimeTest.test,LargeHeightLookup.price_eq,
    LargeHeightLookup.rebate_eq,LargeHeightLookup.basic_eq]

theorem trial_eq (n h : ℕ) : trial n h = LargeHeightPrimeTable.trial n h := by
  simp only [trial,LargeHeightPrimeTable.trial,test_eq,target,LargeHeightPrimeTest.target,
    LargeHeightLookup.price_eq]

theorem row_eq (n : ℕ) : row n = LargeHeightPrimeTable.row n := by
  simp only [row,LargeHeightPrimeTable.row,trial_eq]

end
end Conjectures.Erdos272.Middle.LargeHeightPrimeFast
