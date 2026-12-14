module

public import LeanNext.ADHeight
public import LeanNext.ADSharpHigh
public import LeanNext.ADNine

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. On boards of
size 140 through 149 take the better of the two estimates for a
clipped class. The same price applies to all three graph alternatives.
At height nine, counting short progressions suffices. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerHigh
open Finset WorstPoint CoverGraph ReserveGrid
open PairAggregate (Witnessed)
open StarNegative (countAt)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rows_checked : ∀ i ∈ range 10, ADMidBlock.rowOK (140+i) := by decide +kernel

theorem outside (w : Witness F n c W) (hn : 140 ≤ n) (hu : n ≤ 149)
    (hm : 9 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  have ok := rows_checked (n-140) (mem_range.mpr (by omega))
  rw [show 140+(n-140) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6⟩ := ok
  have test : ∀ i, 2 ≤ i → i ≤ 6 → ADMidBlock.fits 23 n i := by
    intro i lo hi
    interval_cases i <;> assumption
  obtain ⟨B,ho,hq,p⟩ := ADMidBlock.scaled w (by omega) test
  exact ⟨B,ho,hq,by omega⟩

def saving (h : ℕ) := max (ADSharp.saving h) (h-(39-h))

theorem price (w : Witness F n c W) (_hn : 140 ≤ n) (hu : n ≤ 149)
    (hm : 9 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-saving W.card) := by
  unfold saving
  rcases le_total (W.card-(39-W.card)) (ADSharp.saving W.card) with h|h
  · rw [max_eq_left h]
    exact ADSharp.cap w (by omega) (by omega)
  rw [max_eq_right h]
  have h4 : 4 ≤ ADSharp.saving W.card := le_max_left _ _
  exact ADHeight.cap w (by omega) hu

private def entry (n base h : ℕ) : Bool :=
  ADSharpHigh.test n h (base + ADFinal.total (ADWide.price n h) 18) (n-saving h)

private def row (n : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n
  scan (fun j => entry n base (28+j)) (2+n/2-28)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem block : scan (fun j => row (140+j)) 10 = true := by decide +kernel

theorem paid (hn : 140 ≤ n) (hu : n ≤ 149) (hm : 28 ≤ h) (cap : h ≤ 1+n/2) :
    ADSharpHigh.Checks n h (ADWide.expense n h) (n-saving h) := by
  have pass := scan_block (f := row) (start := 140) (len := 10) block hn (by omega : n < 140+10)
  have hpass := scan_block
    (f := entry n (ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n))
    (start := 28) (len := 2+n/2-28) (i := h) pass hm (by omega)
  simp only [entry,ADFinal.total_eq] at hpass
  exact ADSharpHigh.test_ok hpass

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 140 ≤ n) (hu : n ≤ 149) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_contra! big
  have cap := HeightConclusion.height w big
  have p := price w hn hu (by omega)
  have m : 2 ≤ n-saving W.card := by unfold saving ADSharp.saving; omega
  obtain ⟨B,ho,hq,reserve⟩ := outside w hn hu (by omega)
  have vis : ADWide.Visits F n c W.card := by
    intro d hd
    refine ⟨StarEarly.visit_fee w (by omega) hd,?_⟩
    intro pos
    have h := ADSharpHigh.visit_limit w pos
    have cutoff : PairBlockers.limit n W.card < 19 := by
      rw [PairBlockers.limit,Nat.div_lt_iff_lt_mul (by omega : 0 < W.card-1)]
      omega
    omega
  have cost := ADWide.charge w hr (by omega) (by omega) ho hq reserve vis
  exact big.not_ge (ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
    cost p m (paid hn hu hm cap))

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 140 ≤ n) (hu : n ≤ 149) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at h'

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem small : ∀ i ∈ range 10, i ≠ 1 → ADNine.test (140+i) 9 6 = true := by decide +kernel

theorem nine (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 140 ≤ n) (hu : n ≤ 149) (hm : W.card = 9) (skip : n ≠ 141) : F.card ≤ szabo n := by
  have pass := small (n-140) (mem_range.mpr (by omega)) (by omega)
  rw [show 140+(n-140)=n by omega,← hm] at pass
  exact ADNine.of_test w r hk (by omega) (by omega) (by omega) (by omega) pass

end
end Conjectures.Erdos272.Middle.ADLowerHigh
