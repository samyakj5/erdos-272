module

public import LeanNext.LargeHeightLookup
public import LeanNext.LargeHeightShortTable

/-!
Proposition lg:high of paper/tex/large.tex. A kernel-equivalent
evaluation of the short table using verified charges and rebates.
The exact tariff is retained outside the lookup range.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightFast
open LargeHeightShortTest (passes slope)
open LargeHeightShortTable (threshold upper floorHeight)
open LargeHeightLookup (price basic rebate)
open StarIntervalTable (scan)
noncomputable section

def test (n h k E : ℕ) : Bool :=
  let q := price h
  let u := rebate n h
  let s := slope n h k E q
  passes n h k E (min (basic k) s) 0 q u s ||
    (decide (10 ≤ k) && passes n h k E (min (price k) s) (rebate n k) q u s)

def row (n : ℕ) :=
  scan (fun i =>
    let h := floorHeight n + i
    test n h (threshold n h) (LargeHeightAnySharp.expense n h))
    (upper n-floorHeight n)

theorem test_eq (n h k E : ℕ) : test n h k E = LargeHeightShortTest.test n h k E := by
  simp only [test,LargeHeightShortTest.test,LargeHeightLookup.price_eq,
    LargeHeightLookup.rebate_eq,LargeHeightLookup.basic_eq]

theorem row_eq (n : ℕ) : row n = LargeHeightShortTable.row n := by
  simp only [row,LargeHeightShortTable.row,LargeHeightShortTable.trial,test_eq]

end
end Conjectures.Erdos272.Middle.LargeHeightFast
