module

public import LeanNext.ADPure
public import LeanNext.StarEarly
public import LeanNext.UnequalHigh

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, the three graph
alternatives of eq:pairs-two. At the first six steps cap the excess
over a pure rectangle. At every later positive step up to eighteen,
pay the entire capacity of the avoiding rows. The factor 115 is applied
after rounding the capacity down to an integral number of rows.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMidTable
open Finset UnequalHigh
open StarIntervalTable (scan scan_block)
open scoped BigOperators
noncomputable section

variable {n h : ℕ}

def price (n h d : ℕ) : ℕ :=
  let cost := 115 * StarEarly.fee n h d
  if d ≤ 6 then min (12200 - ADPure.rate ((n-1)/d)) cost else cost

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + f (j+1)

private theorem total_eq (f : ℕ → ℕ) (j : ℕ) :
    total f j = ∑ d ∈ Icc 1 j, f d := by
  induction j with
  | zero => simp [total]
  | succ j ih => rw [total,ih,sum_Icc_succ_top (by omega)]

private def test (n base h : ℕ) : Bool :=
  let E := base + total (price n h) 18
  let j := pairCount (n-1-h)
  let l := pairCount (n-1)
  let top := 230*(n+(n-1)/4)
  decide (2*(E+115*lowBound n) < top + 15*(2*j)) &&
   (decide (2*(E+115*middleBound n) < top + 15*max (2*j) (l-edgeLimit n-exceptional n)) &&
    decide (2*(E+115*lastBound n) < top + 15*max (2*j) (l-h-exceptional n)))

private def row (n : ℕ) : Bool :=
  let m := 5+(n-92)/12
  let base := total (fun d => ADPure.rate ((n-1)/d)) n
  scan (fun j => test n base (m+j)) (2+n/2-m)

private def rows (s k : ℕ) : Bool := scan (fun j => row (s+j)) k

private theorem rows_at {s k : ℕ} (pass : rows s k = true) (lo : s ≤ n) (hi : n < s+k) :
    row n = true :=
  scan_block (f := row) (start := s) (len := k) pass lo hi

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

private theorem block0 : rows 164 8 = true := by decide +kernel
private theorem block1 : rows 172 8 = true := by decide +kernel
private theorem block2 : rows 180 8 = true := by decide +kernel
private theorem block3 : rows 188 8 = true := by decide +kernel
private theorem block4 : rows 196 8 = true := by decide +kernel
private theorem block5 : rows 204 8 = true := by decide +kernel
private theorem block6 : rows 212 8 = true := by decide +kernel

end

private theorem row_ok (hn : 164 ≤ n) (hu : n ≤ 219) : row n = true := by
  by_cases a : n < 172
  · exact rows_at block0 (by omega) (by omega)
  by_cases b : n < 180
  · exact rows_at block1 (by omega) (by omega)
  by_cases c : n < 188
  · exact rows_at block2 (by omega) (by omega)
  by_cases d : n < 196
  · exact rows_at block3 (by omega) (by omega)
  by_cases e : n < 204
  · exact rows_at block4 (by omega) (by omega)
  by_cases f : n < 212
  · exact rows_at block5 (by omega) (by omega)
  exact rows_at block6 (by omega) (by omega)

theorem paid (hn : 164 ≤ n) (hu : n ≤ 219) (hm : 4+(n-92)/12 < h) (cap : h ≤ 1+n/2) :
    let E := (∑ d ∈ Icc 1 n, ADPure.rate ((n-1)/d)) + ∑ d ∈ Icc 1 18, price n h d
    let j := (n-1-h).choose 2
    let l := (n-1).choose 2
    2*(E+115*lowBound n) < 230*(n+(n-1)/4) + 15*(2*j) ∧
    2*(E+115*middleBound n) < 230*(n+(n-1)/4) + 15*max (2*j) (l-edgeLimit n-exceptional n) ∧
    2*(E+115*lastBound n) < 230*(n+(n-1)/4) + 15*max (2*j) (l-h-exceptional n) := by
  have pass := row_ok hn hu
  have test_ok := scan_block
    (f := test n (total (fun d => ADPure.rate ((n-1)/d)) n))
    (start := 5+(n-92)/12) (len := 2+n/2-(5+(n-92)/12)) (i := h)
    pass (by omega) (by omega)
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, total_eq, pair_eq] at test_ok
  exact test_ok

end
end Conjectures.Erdos272.Middle.ADMidTable
