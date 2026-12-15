module

public import LeanNext.LargeHeightSepTable
public import LeanNext.LargeHeightSepBoost
public import LeanNext.LargeHeightLabelFastComplete

/-!
Propositions lg:high and lg:separator of paper/tex/large.tex.
Combine the compressed grid argument at middle heights with the
primitive-pair tariff for larger heights.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSepComplete
open Finset WorstPoint
open LargeHeightLabelTable (floorHeight mark)
open StarIntervalTable (scan scan_block)
open LargeHeightSepTest (test apply_test)
open scoped Classical
noncomputable section

variable {F : Family} {n h k : ℕ} {c x : ℤ} {W Y : Block}

def four (h : ℕ) :=
  if h ≤ 27 then LargeHeightSepTable.four h else if h = 28 then 164
  else if h = 29 then 167 else if h = 30 then 166 else 160

def five (h : ℕ) := if h ≤ 27 then LargeHeightSepTable.five h else 200

def six (h : ℕ) := if h ≤ 21 then LargeHeightSepBoost.six h else 250

def entry (n h : ℕ) :=
  decide (n < four h ∨ (175 ≤ n ∧ 29 ≤ h)) || test n 4 h (SmallBridge.minimum n h)

def row (n : ℕ) := scan (fun j => entry n (28+j)) 3

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
theorem four164 : scan (fun i => row (164+i)) 11 = true := by decide +kernel
theorem four175 : scan (fun i => row (175+i)) 25 = true := by decide +kernel
end

set_option maxHeartbeats 3000000 in
theorem large (w : Witness F n c W) (r : Second F c x Y) (hu : n ≤ 299)
    (top : W.card ≤ 1+n/2)
    (good : (Y.card = 4 ∧ 160 ≤ n ∧ 31 ≤ W.card) ∨
      (Y.card = 4 ∧ 175 ≤ n ∧ 29 ≤ W.card) ∨
      (Y.card = 4 ∧ 200 ≤ n ∧ 28 ≤ W.card) ∨
      (Y.card = 5 ∧ 200 ≤ n ∧ 26 ≤ W.card) ∨
      (Y.card = 6 ∧ 250 ≤ n ∧ 22 ≤ W.card)) :
    F.card ≤ szabo n := by
  have limit : floorHeight n ≤ W.card := by
    unfold floorHeight
    refine max_le ?_ ?_
    · unfold LargeHeightShortTable.floorHeight
      split_ifs <;> omega
    split_ifs <;> omega
  refine LargeHeightLabelFastComplete.bound w r (by omega) hu limit ?_ top
  unfold LargeHeightLabelFastComplete.threshold
  refine (min_le_right ..).trans ?_
  rw [mark,ite_eq_right (show ¬ n < 114 by omega),
    ite_eq_right (show ¬ n < 140 by omega),ite_eq_right (show ¬ n < 160 by omega)]
  by_cases lt3 : n < 175
  · rw [ite_eq_left lt3]
    split_ifs <;> omega
  rw [ite_eq_right lt3]
  by_cases lt4 : n < 200
  · rw [ite_eq_left lt4]
    split_ifs <;> omega
  rw [ite_eq_right lt4]
  by_cases lt5 : n < 225
  · rw [ite_eq_left lt5]
    split_ifs <;> omega
  rw [ite_eq_right lt5]
  by_cases lt6 : n < 250
  · rw [ite_eq_left lt6]
    split_ifs <;> omega
  rw [ite_eq_right lt6]
  by_cases lt7 : n < 275
  · rw [ite_eq_left lt7]
    split_ifs <;> omega
  rw [ite_eq_right lt7]
  split_ifs <;> omega

theorem bridge (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (top : W.card ≤ 1+n/2)
    (second : (Y.card = 4 ∧ four W.card ≤ n) ∨ (Y.card = 5 ∧ five W.card ≤ n) ∨
      (Y.card = 6 ∧ six W.card ≤ n)) : F.card ≤ szabo n := by
  rcases second with ⟨k4,hn⟩ | ⟨k5,hn⟩ | ⟨k6,hn⟩
  · by_cases old : W.card ≤ 27
    · rw [four,ite_eq_left old] at hn
      exact LargeHeightSepTable.bridge w r hu hm old (Or.inl ⟨k4,hn⟩)
    by_cases high : 31 ≤ W.card
    · apply large w r hu top
      unfold four at hn
      split_ifs at hn <;> omega
    by_cases big : 200 ≤ n
    · exact large w r hu top (by omega)
    by_cases mid : 175 ≤ n ∧ 29 ≤ W.card
    · exact large w r hu top (by omega)
    have low : 164 ≤ n := by unfold four at hn; split_ifs at hn <;> omega
    have done : row n = true := by
      by_cases small : n < 175
      · exact scan_block (f := row) (start := 164) (len := 11) four164 low small
      exact scan_block (f := row) (start := 175) (len := 25) four175 (by omega) (by omega)
    have pass := scan_block (f := entry n) (i := W.card) (start := 28) (len := 3)
      done (by omega) (by omega)
    simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at pass
    apply apply_test w r (by omega) hu k4.ge (by omega) (by omega) hm
    rw [k4]
    exact pass.resolve_left (by omega)
  · by_cases old : W.card ≤ 27
    · rw [five,ite_eq_left old] at hn
      exact LargeHeightSepTable.bridge w r hu hm old (Or.inr ⟨k5,hn⟩)
    rw [five,ite_eq_right old] at hn
    exact large w r hu top (by omega)
  by_cases old : W.card ≤ 21
  · rw [six,ite_eq_left old] at hn
    exact LargeHeightSepBoost.bridge w r hn hu k6 hm old
  rw [six,ite_eq_right old] at hn
  exact large w r hu top (by omega)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (top : W.card ≤ 1+n/2)
    (second : (Y.card = 4 ∧ 167 ≤ n) ∨ (Y.card = 5 ∧ 218 ≤ n) ∨
      (Y.card = 6 ∧ 263 ≤ n)) : F.card ≤ szabo n := by
  apply bridge w r hu hm top
  rcases second with ⟨k4,lo⟩|⟨k5,lo⟩|⟨k6,lo⟩
  · exact Or.inl ⟨k4,le_trans (by unfold four LargeHeightSepTable.four; split_ifs <;> decide) lo⟩
  · exact Or.inr (Or.inl ⟨k5,le_trans (by unfold five LargeHeightSepTable.five; split_ifs <;> decide) lo⟩)
  exact Or.inr (Or.inr ⟨k6,le_trans (by unfold six LargeHeightSepBoost.six; split_ifs <;> decide) lo⟩)

end
end Conjectures.Erdos272.Middle.LargeHeightSepComplete
