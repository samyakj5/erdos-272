module

public import LeanNext.LargeHeightPlaneTest
public import LeanNext.LargeHeightSepEarly

/-! The last rational-price checks in the height window of
Proposition lg:high, paper/tex/large.tex. Only check the additional
boards below the earlier integral-price bounds. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPlaneTable
open Finset WorstPoint
open StarIntervalTable (scan scan_block)
open LargeHeightPlaneTest (test direct)
open scoped Classical
noncomputable section

variable {F : Family} {n k h : ℕ} {c x : ℤ} {W Y : Block}

def four (h : ℕ) :=
  if h ≤ 25 then LargeHeightSepComplete.four h else if h ≤ 27 then 160
  else if h = 28 then 163 else if h = 29 then 165 else if h = 30 then 164 else 160

def five (h : ℕ) :=
  if h ≤ 17 then 198 else if h ≤ 19 then 200 else if h = 21 then 202 else
  if h ≤ 23 then 203 else if h = 24 then 206 else if h = 25 then 204 else 200

def six (h : ℕ) := if h ≤ 18 then 258 else if h ≤ 20 then 260 else if h = 21 then 262 else 250

def fourCheck (n h : ℕ) :=
  decide (n < four h ∨ LargeHeightSepComplete.four h ≤ n) || test n 4 h 3 8100

def fiveCheck (n h : ℕ) :=
  decide (n < five h ∨ LargeHeightSepEarly.five h ≤ n) || test n 5 h 4 14600

def sixCheck (n h : ℕ) :=
  decide (n < six h ∨ LargeHeightSepComplete.six h ≤ n) || test n 6 h 4 14600

def fourRow (n : ℕ) := scan (fun i => fourCheck n (26+i)) 5
def fiveRow (n : ℕ) := scan (fun i => fiveCheck n (16+i)) 10
def sixRow (n : ℕ) := scan (fun i => sixCheck n (16+i)) 6

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000

theorem four160 : scan (fun i => fourRow (160+i)) 7 = true := by decide +kernel
theorem five198 : scan (fun i => fiveRow (198+i)) 14 = true := by decide +kernel
theorem six258 : scan (fun i => sixRow (258+i)) 5 = true := by decide +kernel
end

set_option maxHeartbeats 3000000 in
theorem bridge (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (top : W.card ≤ 1+n/2)
    (second : (Y.card = 4 ∧ four W.card ≤ n) ∨ (Y.card = 5 ∧ five W.card ≤ n) ∨
      (Y.card = 6 ∧ six W.card ≤ n)) : F.card ≤ szabo n := by
  rcases second with ⟨k4,lo⟩|⟨k5,lo⟩|⟨k6,lo⟩
  · by_cases old : LargeHeightSepComplete.four W.card ≤ n
    · exact LargeHeightSepComplete.bridge w r hu hm top (Or.inl ⟨k4,old⟩)
    have low : 26 ≤ W.card := by
      by_contra! bad
      rw [four,ite_eq_left (show W.card ≤ 25 by omega)] at lo
      omega
    have size : 160 ≤ n ∧ n < 167 ∧ W.card ≤ 30 := by
      unfold four at lo
      rw [ite_eq_right (show ¬ W.card ≤ 25 by omega)] at lo
      unfold LargeHeightSepComplete.four at old
      have bound : LargeHeightSepTable.four W.card ≤ 164 := by
        unfold LargeHeightSepTable.four
        split_ifs <;> decide
      split_ifs at lo old <;> omega
    have row := scan_block (f := fourRow) (start := 160) (len := 7) four160 size.1 size.2.1
    have pass := scan_block (f := fourCheck n) (i := W.card) (start := 26) (len := 5)
      row low (by omega)
    simp only [fourCheck,Bool.or_eq_true,decide_eq_true_eq] at pass
    have ok := pass.resolve_left (by omega)
    rw [← k4] at ok
    exact direct w r k4.ge (by omega) (by omega) size.1 hu hm size.2.2 (Or.inl ⟨rfl,rfl⟩) ok
  · by_cases old : LargeHeightSepEarly.five W.card ≤ n
    · exact LargeHeightSepEarly.bridge w r old hu k5 hm top
    have size : 198 ≤ n ∧ n < 212 ∧ W.card ≤ 25 := by
      unfold five at lo
      unfold LargeHeightSepEarly.five at old
      split_ifs at lo old <;> omega
    have row := scan_block (f := fiveRow) (start := 198) (len := 14) five198 size.1 size.2.1
    have pass := scan_block (f := fiveCheck n) (i := W.card) (start := 16) (len := 10)
      row hm (by omega)
    simp only [fiveCheck,Bool.or_eq_true,decide_eq_true_eq] at pass
    have ok := pass.resolve_left (by omega)
    rw [← k5] at ok
    exact direct w r (by omega) (by omega) (by omega) (by omega) hu hm (by omega)
      (Or.inr ⟨rfl,rfl⟩) ok
  by_cases old : LargeHeightSepComplete.six W.card ≤ n
  · exact LargeHeightSepComplete.bridge w r hu hm top (Or.inr (Or.inr ⟨k6,old⟩))
  have size : 258 ≤ n ∧ n < 263 ∧ W.card ≤ 21 := by
    unfold six at lo
    unfold LargeHeightSepComplete.six LargeHeightSepBoost.six at old
    split_ifs at lo old <;> omega
  have row := scan_block (f := sixRow) (start := 258) (len := 5) six258 size.1 size.2.1
  have pass := scan_block (f := sixCheck n) (i := W.card) (start := 16) (len := 6)
    row hm (by omega)
  simp only [sixCheck,Bool.or_eq_true,decide_eq_true_eq] at pass
  have ok := pass.resolve_left (by omega)
  rw [← k6] at ok
  exact direct w r (by omega) (by omega) (by omega) (by omega) hu hm (by omega)
    (Or.inr ⟨rfl,rfl⟩) ok

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (top : W.card ≤ 1+n/2)
    (second : (Y.card = 4 ∧ 165 ≤ n) ∨ (Y.card = 5 ∧ 206 ≤ n) ∨
      (Y.card = 6 ∧ 262 ≤ n)) : F.card ≤ szabo n := by
  apply bridge w r hu hm top
  rcases second with ⟨k4,lo⟩|⟨k5,lo⟩|⟨k6,lo⟩
  · have bound : LargeHeightSepTable.four W.card ≤ 164 := by
      unfold LargeHeightSepTable.four
      split_ifs <;> decide
    exact Or.inl ⟨k4,by unfold four LargeHeightSepComplete.four; split_ifs <;> omega⟩
  · exact Or.inr (Or.inl ⟨k5,le_trans (by unfold five; split_ifs <;> decide) lo⟩)
  exact Or.inr (Or.inr ⟨k6,le_trans (by unfold six; split_ifs <;> decide) lo⟩)

end
end Conjectures.Erdos272.Middle.LargeHeightPlaneTable
