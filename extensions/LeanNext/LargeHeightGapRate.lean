module

public import LeanNext.LargeHeightCap
public import LeanNext.LargeHeightGap

/-!
The on-grid allowance in Proposition lg:high of paper/tex/large.tex.
The graded estimate charges the full low-price rebate only for short
end gaps. For each permitted grid multiplier count pairs of non-label
terms on its progression through the label.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightGapRate
open Finset LargeHeightGap LargeHeightRate
open UnequalHigh (pairCount pair_eq)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h r s : ℕ} {X : Block}

theorem near (hx : Close h r X) (hrs : r ≤ h-2) : LargeClose.Near h X := by
  obtain ⟨P,y,d,g,eq,out,line,len,lo,hi,side⟩ := hx
  exact ⟨P,y,d,g,eq,out,line,len,lo,hi.trans hrs,side⟩

def forbidden (h r : ℕ) :=
  ADFinal.total (fun s => if r < s then pairCount (1+(h-2)/s) else 0) (h-2)

theorem forbidden_eq (h r : ℕ) :
    forbidden h r = ∑ s ∈ Icc 1 (h-2), if r < s then (1+(h-2)/s).choose 2 else 0 := by
  simp only [forbidden,ADFinal.total_eq,pair_eq]

def price (h r : ℕ) := min (high h) (max (low h) (pairCount (h-1) - forbidden h r))

def budget (n h r : ℕ) :=
  min (LargeHeightCap.nearCount n h)
      (2*r*ADFinal.total (fun d => 1+((n-1)/d-h)/(h-r)) ((n-1)/h))

theorem order (h r : ℕ) : low h ≤ price h r ∧ price h r ≤ high h := by
  unfold price
  have := ordered h
  omega

/-- At level zero all crooked rows pay the basic rate. Each successive
level permits just those labels with gap at most i+1 to keep a rebate. -/
def credit (h i : ℕ) := if 0 < i then price h (i+1) else low h

def delta (h i : ℕ) := credit h i - credit h (i-1)

def correction (n h : ℕ) :=
  ADFinal.total (fun i => budget n h (i+1) * delta h i) 5

def test (h : ℕ) := decide (credit h 5 = high h)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem final_rate : scan (fun i => test (30+i)) 20 = true := by decide +kernel

theorem top (lo : 30 ≤ h) (hi : h < 50) : credit h 5 = high h := by
  have := scan_block (f := test) (start := 30) (len := 20) final_rate lo hi
  exact of_decide_eq_true this

end
end Conjectures.Erdos272.Middle.LargeHeightGapRate
