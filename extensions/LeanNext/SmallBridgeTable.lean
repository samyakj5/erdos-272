module

public import LeanNext.SmallBridgeCost

/-! No geometric case split remains. Use just one scalar comparison for
each board, first height and second minimum in this rectangle. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridge
open Finset WorstPoint
open StarIntervalTable (scan scan_block)
noncomputable section

variable {F : Family} {n k h : ℕ} {W Y : Block} {c x : ℤ}

def fiveAt (h : ℕ) :=
  if h = 16 then 255 else if h = 17 then 258 else if h = 18 then 263 else
  if h ≤ 20 then 266 else if h = 21 then 269 else if h = 22 then 272 else
  if h ≤ 24 then 275 else if h ≤ 26 then 278 else 282

def entry (n h : ℕ) := test n 4 h && (decide (n < fiveAt h) || test n 5 h)

def row (n : ℕ) := scan (fun j => entry n (16+j)) 12

def batch (start : ℕ) := scan (fun j => row (start+j)) 10

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

theorem b220 : batch 220 = true := by decide +kernel
theorem b230 : batch 230 = true := by decide +kernel
theorem b240 : batch 240 = true := by decide +kernel
theorem b250 : batch 250 = true := by decide +kernel
theorem b260 : batch 260 = true := by decide +kernel
theorem b270 : batch 270 = true := by decide +kernel
theorem b280 : batch 280 = true := by decide +kernel
theorem b290 : batch 290 = true := by decide +kernel

end

theorem rows (lo : 220 ≤ n) (hi : n ≤ 299) : row n = true := by
  by_cases a : n < 230
  · exact scan_block (f := row) (start := 220) (len := 10) b220 lo a
  by_cases b : n < 240
  · exact scan_block (f := row) (start := 230) (len := 10) b230 (by omega) b
  by_cases d : n < 250
  · exact scan_block (f := row) (start := 240) (len := 10) b240 (by omega) d
  by_cases e : n < 260
  · exact scan_block (f := row) (start := 250) (len := 10) b250 (by omega) e
  by_cases f : n < 270
  · exact scan_block (f := row) (start := 260) (len := 10) b260 (by omega) f
  by_cases g : n < 280
  · exact scan_block (f := row) (start := 270) (len := 10) b270 (by omega) g
  by_cases h : n < 290
  · exact scan_block (f := row) (start := 280) (len := 10) b280 (by omega) h
  exact scan_block (f := row) (start := 290) (len := 10) b290 (by omega) (by omega)

theorem four_five (w : Witness F n c W) (r : Second F c x Y)
    (lo : 220 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ W.card) (ht : W.card ≤ 27)
    (second : Y.card = 4 ∨ (Y.card = 5 ∧ fiveAt W.card ≤ n)) :
    F.card ≤ szabo n := by
  have ok := scan_block (f := entry n) (start := 16) (len := 12)
    (i := W.card) (rows lo hi) hm (by omega)
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  apply bound w r (by omega) (by omega) (by omega) lo hi hm
  rcases second with eq|⟨eq,start⟩
  · rw [eq]
    exact ok.1
  rw [eq]
  exact ok.2.resolve_left (not_lt.mpr start)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (lo : 282 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ W.card) (ht : W.card ≤ 27)
    (low : 4 ≤ Y.card) (top : Y.card ≤ 5) : F.card ≤ szabo n := by
  have cap : fiveAt W.card ≤ 282 := by unfold fiveAt; split_ifs <;> decide
  exact four_five w r (by omega) hi hm ht (by omega)

end
end Conjectures.Erdos272.Middle.SmallBridge
