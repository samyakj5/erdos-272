module

public import LeanNext.LargeHeightSepComplete
public import LeanNext.SmallBridgeEarly

/-!
Propositions lg:high and lg:separator of paper/tex/large.tex.
Use the early reservation with the boosted coefficient on the
ordinary grid at second minimum five.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSepEarly
open Finset WorstPoint
open StarIntervalTable (scan scan_block)
open LargeHeightSepTest (test sufficient)
open LargeHeightSepBoost (charge raised)
open scoped Classical
noncomputable section

variable {F : Family} {n : ℕ} {c x : ℤ} {W Y : Block}

def five (h : ℕ) :=
  if h = 16 then 203 else if h ≤ 18 then 204 else if h = 20 then 207 else
  if h ≤ 21 then 206 else if h ≤ 23 then 208 else if h ≤ 25 then 212 else 200

def entry (n h : ℕ) :=
  decide (n < five h ∨ LargeHeightSepTable.five h ≤ n) ||
    test n 5 h (charge n 5 h (SmallBridgeExtend.fees n h))

def row (n : ℕ) := scan (fun j => entry n (16+j)) 10

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
theorem five203 : scan (fun i => row (203+i)) 8 = true := by decide +kernel
theorem five211 : scan (fun i => row (211+i)) 7 = true := by decide +kernel
end

theorem bridge (w : Witness F n c W) (r : Second F c x Y)
    (hn : five W.card ≤ n) (hu : n ≤ 299) (hk : Y.card = 5)
    (hm : 16 ≤ W.card) (top : W.card ≤ 1+n/2) : F.card ≤ szabo n := by
  by_cases high : 26 ≤ W.card
  · have low : 200 ≤ n := le_trans (by unfold five; split_ifs <;> decide) hn
    exact LargeHeightSepComplete.large w r hu top (by omega)
  by_cases old : LargeHeightSepTable.five W.card ≤ n
  · exact LargeHeightSepTable.bridge w r hu hm (by omega) (Or.inr ⟨hk,old⟩)
  have lo : 203 ≤ n := by unfold five at hn; split_ifs at hn <;> omega
  have hi : n < 218 := by
    have hi0 : LargeHeightSepTable.five W.card ≤ 218 := by
      unfold LargeHeightSepTable.five
      split_ifs <;> decide
    omega
  have done : row n = true := by
    by_cases first : n < 211
    · exact scan_block (f := row) (start := 203) (len := 8) five203 lo first
    exact scan_block (f := row) (start := 211) (len := 7) five211 (by omega) hi
  have pass := scan_block (f := entry n) (i := W.card) (start := 16) (len := 10)
    done hm (by omega)
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at pass
  have ok := pass.resolve_left (by omega)
  rw [← hk] at ok
  apply sufficient w r (by omega) (by omega) (by omega) (by omega) (by omega) ok
  intro bad
  exact raised w r (by omega) (by omega) bad
    (SmallBridgeEarly.demands w r (by omega) (by omega) (by omega) hm (by omega) bad)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 16 ≤ W.card) (top : W.card ≤ 1+n/2)
    (second : (Y.card = 4 ∧ 167 ≤ n) ∨ (Y.card = 5 ∧ 212 ≤ n) ∨
      (Y.card = 6 ∧ 263 ≤ n)) : F.card ≤ szabo n := by
  rcases second with h|⟨k5,lo⟩|h
  · exact LargeHeightSepComplete.uniform w r hu hm top (Or.inl h)
  · exact bridge w r (le_trans (by unfold five; split_ifs <;> decide) lo) hu k5 hm top
  exact LargeHeightSepComplete.uniform w r hu hm top (Or.inr (Or.inr h))

end
end Conjectures.Erdos272.Middle.LargeHeightSepEarly
