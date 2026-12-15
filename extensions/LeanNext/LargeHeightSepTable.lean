module

public import LeanNext.LargeHeightSepTest
public import LeanNext.SmallBridgeAll

/-!
Propositions lg:separator and lg:high of paper/tex/large.tex.
The separator test supplies the lower boards in the strict-height
window. On the larger boards the linear price already suffices.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSepTable
open Finset WorstPoint
open StarIntervalTable (scan scan_block)
open LargeHeightSepTest (test apply_test)
open scoped Classical
noncomputable section

variable {F : Family} {n : ℕ} {c x : ℤ} {W Y : Block}

def four (h : ℕ) :=
  if h = 17 ∨ h = 18 then 156 else if h ≤ 21 then 158 else
  if h = 22 then 159 else if h ≤ 24 then 160 else if h ≤ 26 then 162 else 164

def five (h : ℕ) :=
  if h = 16 then 218 else if h = 22 then 212 else
  if h = 19 ∨ h = 20 ∨ h = 23 then 213 else if h ≤ 26 then 214 else 216

def start (k h : ℕ) := if k = 4 then four h else five h

def entry (k n h : ℕ) :=
  decide (n < start k h) || test n k h (SmallBridge.minimum n h)

def row (k n : ℕ) := scan (fun j => entry k n (16+j)) 12

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000

theorem four156 : scan (fun i => row 4 (156+i)) 9 = true := by decide +kernel
theorem four165 : scan (fun i => row 4 (165+i)) 9 = true := by decide +kernel
theorem four174 : scan (fun i => row 4 (174+i)) 8 = true := by decide +kernel
theorem five212 : scan (fun i => row 5 (212+i)) 9 = true := by decide +kernel
theorem five221 : scan (fun i => row 5 (221+i)) 10 = true := by decide +kernel

end

theorem bridge (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (ht : W.card ≤ 27)
    (second : (Y.card = 4 ∧ four W.card ≤ n) ∨ (Y.card = 5 ∧ five W.card ≤ n)) :
    F.card ≤ szabo n := by
  have check (hn : 150 ≤ n) (low : 4 ≤ Y.card) (high : Y.card ≤ 5)
      (cut : start Y.card W.card ≤ n) (pass : row Y.card n = true) :
      F.card ≤ szabo n := by
    have good := scan_block (f := entry Y.card n) (i := W.card) (start := 16) (len := 12)
      pass hm (by omega)
    simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at good
    exact apply_test w r hn hu low (by omega) (by omega) hm (good.resolve_left (not_lt.mpr cut))
  rcases second with ⟨k4,lo⟩|⟨k5,lo⟩
  · by_cases big : 220 ≤ n
    · exact SmallBridgeColumns.bridge w r big hu hm ht (Or.inl k4)
    by_cases mid : 182 ≤ n
    · exact LargeHeightColumns.uniform w r mid (by omega) k4 hm ht
    have hn : 156 ≤ n := le_trans (by unfold four; split_ifs <;> decide) lo
    have cut : start Y.card W.card ≤ n := by rw [k4]; exact lo
    apply check (by omega) k4.ge (by omega) cut
    rw [k4]
    by_cases first : n < 165
    · exact scan_block (f := row 4) (start := 156) (len := 9) four156 hn first
    by_cases secondRow : n < 174
    · exact scan_block (f := row 4) (start := 165) (len := 9) four165 (by omega) secondRow
    exact scan_block (f := row 4) (start := 174) (len := 8) four174 (by omega) (by omega)
  by_cases big : 231 ≤ n
  · have old : SmallBridgeColumns.five W.card ≤ 231 := by
      unfold SmallBridgeColumns.five
      split_ifs <;> decide
    exact SmallBridgeColumns.bridge w r (by omega) hu hm ht (Or.inr (Or.inl ⟨k5,old.trans big⟩))
  have hn : 212 ≤ n := le_trans (by unfold five; split_ifs <;> decide) lo
  have cut : start Y.card W.card ≤ n := by rw [k5]; exact lo
  apply check (by omega) (by omega) k5.le cut
  rw [k5]
  by_cases first : n < 221
  · exact scan_block (f := row 5) (start := 212) (len := 9) five212 hn first
  exact scan_block (f := row 5) (start := 221) (len := 10) five221 (by omega) (by omega)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (ht : W.card ≤ 27)
    (second : (Y.card = 4 ∧ 164 ≤ n) ∨ (Y.card = 5 ∧ 218 ≤ n)) :
    F.card ≤ szabo n := by
  apply bridge w r hu hm ht
  rcases second with ⟨k4,lo⟩|⟨k5,lo⟩
  · exact Or.inl ⟨k4,le_trans (by unfold four; split_ifs <;> decide) lo⟩
  exact Or.inr ⟨k5,le_trans (by unfold five; split_ifs <;> decide) lo⟩

end
end Conjectures.Erdos272.Middle.LargeHeightSepTable
