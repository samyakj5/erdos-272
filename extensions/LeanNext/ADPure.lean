module

public import LeanNext.PairFlags
public import LeanNext.StarIntervalTable

/-!
Pure through steps of Proposition prop:pairs-long in paper/tex/pairs.tex,
the first graph branch of eq:pairs-two. A through-only rectangle loses
the singleton and both possible two-term cells. Check its charge at
weight 115 against the coprime plane already verified in the kernel.
Only one of each reflected pair of rectangles is needed. In the same
pass check the primitive-pair density bound independently of the shape.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADPure
open Finset ReserveGrid
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators
noncomputable section

variable {l r w w' n : ℕ} {V : Pool}

/-- Upper envelope over all shapes of width at most w, used through 298. -/
def rate (w : ℕ) : ℕ :=
  if 32 ≤ w then 1190 else if 20 ≤ w then 1070 else if 12 ≤ w then 790
  else if 10 ≤ w then 480 else if 8 ≤ w then 430 else if 7 ≤ w then 255
  else if 6 ≤ w then 195 else if 4 ≤ w then 190 else if 3 ≤ w then 45
  else if 2 ≤ w then 15 else 0

private theorem constant_rate (lo : 32 ≤ w) : rate w = 1190 := by
  rw [rate,ite_eq_left lo]

theorem flat (lo : 32 ≤ w) (_hi : w ≤ 298) : rate w = 1190 := constant_rate lo

private theorem rising : scan (fun i => decide (rate i ≤ rate (i+1))) 32 = true := by
  decide +kernel

private theorem next_rate (w : ℕ) : rate w ≤ rate (w+1) := by
  by_cases h : w < 32
  · exact of_decide_eq_true (scan_sound rising h)
  rw [constant_rate (show 32 ≤ w by omega),constant_rate (show 32 ≤ w+1 by omega)]

theorem rate_mono (hw : w ≤ w') : rate w ≤ rate w' := by
  induction hw with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (next_rate _)

private def cells (l r : ℕ) : ℕ :=
  (l+1)*(r+1) - 1 - (if 0 < l then 1 else 0) - (if 0 < r then 1 else 0)

private def test (l r : ℕ) : Bool :=
  let a := StarIntervalTable.root l r
  decide (115*cells l r ≤ 100*a + rate (l+r)) &&
    decide (300*((l+r)*(l+r)) ≤ 1000*a + 300)

private def width (w : ℕ) : Bool := scan (fun i => test i (w-i)) (w/2+1)

private def rows (s k : ℕ) : Bool := scan (fun j => width (s+j)) k

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem block0 : rows 0 100 = true := by decide +kernel
private theorem block1 : rows 100 50 = true := by decide +kernel
private theorem block2 : rows 150 40 = true := by decide +kernel
private theorem block3 : rows 190 30 = true := by decide +kernel
private theorem block4 : rows 220 25 = true := by decide +kernel
private theorem block5 : rows 245 20 = true := by decide +kernel
private theorem block6 : rows 265 20 = true := by decide +kernel
private theorem block7 : rows 285 14 = true := by decide +kernel

end

private theorem rows_at {s k : ℕ} (pass : rows s k = true) (lo : s ≤ w) (hi : w < s+k) :
    width w = true :=
  scan_block (f := width) (start := s) (len := k) pass lo hi

private theorem width_ok (hw : w ≤ 298) : width w = true := by
  by_cases a : w < 100
  · exact rows_at block0 (by omega) (by omega)
  by_cases b : w < 150
  · exact rows_at block1 (by omega) (by omega)
  by_cases c : w < 190
  · exact rows_at block2 (by omega) (by omega)
  by_cases d : w < 220
  · exact rows_at block3 (by omega) (by omega)
  by_cases e : w < 245
  · exact rows_at block4 (by omega) (by omega)
  by_cases f : w < 265
  · exact rows_at block5 (by omega) (by omega)
  by_cases g : w < 285
  · exact rows_at block6 (by omega) (by omega)
  exact rows_at block7 (by omega) (by omega)

private theorem reflected (l r : ℕ) : test l r = test r l := by
  have hc : cells l r = cells r l := by
    unfold cells
    rw [mul_comm (l+1) (r+1)]
    omega
  have hr : StarIntervalTable.root l r = StarIntervalTable.root r l := by
    unfold StarIntervalTable.root
    rw [Plane.swap l r, add_comm (Plane.atCell l l / 2) (Plane.atCell r r / 2)]
  unfold test
  rw [hc,hr,add_comm l r]

private theorem half (h : l+r ≤ 298) (order : l ≤ r) : test l r = true := by
  have pass := width_ok h
  unfold width at pass
  have t : test l (l+r-l) = true :=
    scan_sound (f := fun i => test i (l+r-i)) pass (show l < (l+r)/2+1 by omega)
  rwa [Nat.add_sub_cancel_left] at t

private theorem primitive (h : l+r ≤ 298) : StarIntervalTable.root l r ≤ (prim l r).card := by
  have diag (i : ℕ) (hi : i ≤ 574) : Plane.atCell i i / 2 = StarInterval.same 0 i := by
    rw [Plane.verified Plane.checked hi hi, StarInterval.same, StarInterval.rectangle_eq]
    simp only [Plane.pref, StarInterval.ordered, StarInterval.stripe, Nat.zero_add]
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  have val := StarInterval.root_lower l r h
  rw [StarInterval.rootPrice, ite_eq_left h] at val
  rw [StarIntervalTable.root, diag l hl, diag r hr, Plane.verified Plane.checked hl hr]
  exact val

private theorem both (h : l+r ≤ 298) :
    115*(PairFlags.longBox l r).card ≤ 100*(prim l r).card + rate (l+r) ∧
    300*((l+r)*(l+r)) ≤ 1000*(prim l r).card + 300 := by
  have pass : test l r = true := by
    rcases le_total l r with a|a
    · exact half h a
    rw [reflected]
    exact half (by omega) a
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  have price := primitive h
  rw [PairFlags.long_count]
  unfold cells at pass
  omega

theorem density (hl : l+r ≤ 298) :
    300*((l+r)*(l+r)) ≤ 1000*(prim l r).card + 300 := (both hl).2

theorem through (hl : l+r ≤ 298) :
    115*(PairFlags.longBox l r).card ≤ 100*(prim l r).card + rate (l+r) := (both hl).1

/-- Pass from the containing rectangle to the actual paid cells. -/
theorem pure_grid (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (hw : l+r ≤ w) (hu : w ≤ 298) :
    115*V.card ≤ 100*(bills V l r).card + rate w := by
  have a := PairFlags.long_bound hv (by decide : 100 ≤ 115)
  have b := through (hw.trans hu)
  have c := rate_mono hw
  omega

private def charges (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => charges n d + rate ((n-1)/(d+1))

private theorem charges_eq (n j : ℕ) :
    charges n j = ∑ d ∈ Icc 1 j, rate ((n-1)/d) := by
  induction j with
  | zero => simp [charges]
  | succ j ih => rw [charges,ih,sum_Icc_succ_top (by omega)]

private def total_test (n : ℕ) : Bool := decide (charges n n ≤ 133*n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem totals : scan (fun j => total_test (220+j)) 40 = true := by decide +kernel

theorem rate_sum (hn : 220 ≤ n) (hu : n ≤ 259) :
    (∑ d ∈ Icc 1 n, rate ((n-1)/d)) ≤ 133*n := by
  have pass := scan_block (f := total_test) (start := 220) (len := 40) totals hn (by omega)
  rw [← charges_eq]
  exact of_decide_eq_true pass

end
end Conjectures.Erdos272.Middle.ADPure
