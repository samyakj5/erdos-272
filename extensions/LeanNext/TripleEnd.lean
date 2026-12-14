module

public import LeanNext.TripleCore
public import Conjectures.Erdos272.ReduceRegular24Sum

/-! The direct summation range of paper/tex/pairs.tex, Proposition
prop:pairs-equal. Equation eq:pairs-regular is evaluated with the floor
taken separately at each step, including step one. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleEnd
open Finset WorstPoint
open scoped BigOperators Classical

variable {F : Family} {B Y : Block} {n d : ℕ} {c u : ℤ}

def stepCost (m d : ℕ) : ℕ := (m / d + 2)^2 / 4 - 3

def prefixCost (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => prefixCost m j + stepCost m (j+1)

def apCost (n : ℕ) : ℕ := prefixCost (n-1) ((n-1)/2)

theorem prefix_eq (m j : ℕ) :
    prefixCost m j = ∑ d ∈ Icc 1 j, stepCost m d := by
  induction j with
  | zero => simp [prefixCost]
  | succ j ih => rw [sum_Icc_succ_top (by omega), prefixCost, ih]

theorem step_price (w : Witness F n c B) (hd : 0 < d) :
    (longProgressions F 3 d).card ≤ stepCost (n-1) d := by
  have h := step_capacity w (show 2 ≤ 3 by decide) hd
  unfold capacity at h
  unfold stepCost
  split at h
  · omega
  split at h <;> omega

/-- Equation eq:pairs-regular for any witness, independently of the
two avoidance minima. -/
theorem regular_price (w : Witness F n c B) : (regular F).card ≤ apCost n := by
  unfold apCost
  rw [prefix_eq]
  have hc : (regular F).card ≤
      ∑ d ∈ Icc 1 ((n-1)/2), (longProgressions F 3 d).card := by
    apply count_cover (longProgressions F 3)
    intro S hS
    have line := (mem_regular.mp hS).2.1.line
    have size := (mem_regular.mp hS).2.2
    have width := (line.bounds (w.inside (regular_sub _ hS))).2.2
    have top : step S ≤ (n-1)/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (show 2 ≤ S.card-1 by omega)
      omega
    exact ⟨step S, mem_Icc.mpr ⟨line.pos, top⟩,
      mem_filter.mpr ⟨mem_byStep.mpr ⟨hS, rfl⟩, size⟩⟩
  exact hc.trans (sum_le_sum fun d hd => step_price w (mem_Icc.mp hd).1)

/-- This bound also applies below 94, where the comparison with Szabó's
construction may need further geometric deductions. -/
theorem equal_three_bound (w : Witness F n c B) (r : Second F c u Y)
    (hh : B.card = 3) (hk : Y.card = 3) (hn : 6 ≤ n) :
    F.card ≤ apCost n + (7*n-25) := by
  have ht := TripleCore.equal_three_price w r hh hk hn
  have hp := regular_price w
  have hs := split_regular F
  omega

/-- Use twice the cardinal inequality plus n to avoid computing binomials. -/
def checks (start : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let n := start+j
      decide (2 * (apCost n + (7*n-25)) + n ≤ n*n + 2*(1+(n-1)/4)) &&
        checks start j

theorem checks_sound {start j : ℕ} (h : checks start j = true)
    (hl : start ≤ n) (hu : n < start+j) :
    apCost n + (7*n-25) ≤ szabo n := by
  have hc : 2 * (apCost n + (7*n-25)) + n ≤ n*n + 2*(1+(n-1)/4) := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [checks, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le (by omega : n ≤ start+j) with he | he
      · subst n
        exact of_decide_eq_true h.1
      exact ih h.2 he
  have hh := pairs_card (board n)
  rw [card_pairs, card_board] at hh
  unfold szabo base
  omega

section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem checks94 : checks 94 56 = true := by decide +kernel
theorem checks150 : checks 150 50 = true := by decide +kernel
theorem checks200 : checks 200 50 = true := by decide +kernel
theorem checks250 : checks 250 50 = true := by decide +kernel

end

theorem comparison (hn : 94 ≤ n) (hu : n ≤ 299) :
    apCost n + (7*n-25) ≤ szabo n := by
  by_cases h1 : n < 150
  · exact checks_sound checks94 hn h1
  by_cases h2 : n < 200
  · exact checks_sound checks150 (by omega) h2
  by_cases h3 : n < 250
  · exact checks_sound checks200 (by omega) h3
  exact checks_sound checks250 (by omega) (by omega)

/-- Proposition prop:pairs-equal for every 94 ≤ n ≤ 299. -/
theorem equal_three (w : Witness F n c B) (r : Second F c u Y)
    (hh : B.card = 3) (hk : Y.card = 3) (hn : 94 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n :=
  (equal_three_bound w r hh hk (by omega)).trans (comparison hn hu)

end Conjectures.Erdos272.Middle.TripleEnd
