module

public import LeanNext.SmallBridgeColumns
public import LeanNext.SmallBridgeTable

/-! A single strict-witness estimate throughout heights 16 to 27,
combining the ordinary surplus with a rate for repeated fringe labels.
No side condition on the relative positions of the two witnesses. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeColumns
open Finset WorstPoint Holes CoverGraph
open SevenBridge (scale rate signed overhead)
open SmallHeight (secondPrice)
open SmallBridgePlus (demand fees demands)
open StarIntervalTable (scan scan_block)
open scoped Classical
noncomputable section

variable {F : Family} {n k h : ℕ} {B Y : Block} {c u : ℤ}

def test (n k h : ℕ) :=
  signed n h && paid (scale n) (rate n h) (2*secondPrice n (k-1)+overhead n h (k-1))
    (regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h))))
    (4*(SmallHeight.pairs n+1+(n-1)/4)) (fees n h) (demand n h) 5

theorem direct (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (pass : test n Y.card B.card = true) : F.card ≤ szabo n := by
  by_contra! bad
  have need := (demands w r low hn hu hm ht bad).1
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  simp only [test,Bool.and_eq_true] at pass
  have bill := away w r lt room (by omega) (by omega) pass.1
  have ok : paid (scale n) (rate n B.card)
      (2*secondPrice n (Y.card-1)+overhead n B.card (Y.card-1))
      (regularCap n Y.card + 4*(1+((n-1).choose 2-(n-1-B.card).choose 2)))
      (4*szabo n) (fees n B.card) (demand n B.card) 5 = true := by
    simpa only [szabo,base,Nat.choose_two_right,SmallHeight.pairs] using pass.2
  have fit := paid_sound need bill ok
  have family := w.divide
  omega

def five (h : ℕ) :=
  if h = 16 then 222 else if h = 17 then 223 else if h = 18 then 222 else
  if h ≤ 21 then 224 else if h = 23 then 224 else if h ≤ 25 then 228 else
  if h = 26 then 230 else 231

def entry (k n h : ℕ) := decide (k = 5 ∧ n < five h) || test n k h

def row (k n : ℕ) := scan (fun j => entry k n (16+j)) 12

def batch (k start : ℕ) := scan (fun i => row k (start+i)) 10

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem six290 : batch 6 290 = true := by decide +kernel
theorem five220 : batch 5 220 = true := by decide +kernel
theorem five230 : batch 5 230 = true := by decide +kernel
theorem five240 : batch 5 240 = true := by decide +kernel
theorem five250 : batch 5 250 = true := by decide +kernel
theorem five260 : batch 5 260 = true := by decide +kernel
theorem five270 : batch 5 270 = true := by decide +kernel
theorem five280 : batch 5 280 = true := by decide +kernel
end

theorem five_rows (lo : 220 ≤ n) (hi : n < 282) : row 5 n = true := by
  by_cases x0 : n < 230
  · exact scan_block (f := row 5) (start := 220) (len := 10) five220 (by omega) x0
  by_cases x1 : n < 240
  · exact scan_block (f := row 5) (start := 230) (len := 10) five230 (by omega) x1
  by_cases x2 : n < 250
  · exact scan_block (f := row 5) (start := 240) (len := 10) five240 (by omega) x2
  by_cases x3 : n < 260
  · exact scan_block (f := row 5) (start := 250) (len := 10) five250 (by omega) x3
  by_cases x4 : n < 270
  · exact scan_block (f := row 5) (start := 260) (len := 10) five260 (by omega) x4
  by_cases x5 : n < 280
  · exact scan_block (f := row 5) (start := 270) (len := 10) five270 (by omega) x5
  exact scan_block (f := row 5) (start := 280) (len := 10) five280 (by omega) (by omega)

theorem bridge (w : Witness F n c B) (r : Second F c u Y)
    (lo : 220 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (second : Y.card = 4 ∨ (Y.card = 5 ∧ five B.card ≤ n) ∨ (Y.card = 6 ∧ 290 ≤ n)) :
    F.card ≤ szabo n := by
  by_cases easy : Y.card = 4 ∨ (Y.card = 5 ∧ 282 ≤ n)
  · have old : SmallBridge.fiveAt B.card ≤ 282 := by
      unfold SmallBridge.fiveAt
      split_ifs <;> decide
    exact SmallBridge.four_five w r lo hi hm ht (by omega)
  have pass : row Y.card n = true := by
    rcases second with eq | ⟨eq,start⟩ | ⟨eq,start⟩
    · omega
    · rw [eq]
      exact five_rows lo (by omega)
    rw [eq]
    exact scan_block (f := row 6) (start := 290) (len := 10) six290 start (by omega)
  have ok := scan_block (f := entry Y.card n) (start := 16) (len := 12)
    (i := B.card) pass hm (by omega)
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact direct w r (by omega) (by omega) (by omega) lo hi hm ht (ok.resolve_left (by omega))

theorem uniform (w : Witness F n c B) (r : Second F c u Y)
    (lo : 290 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (low : 4 ≤ Y.card) (top : Y.card ≤ 6) : F.card ≤ szabo n := by
  have cap : five B.card ≤ 231 := by unfold five; split_ifs <;> decide
  exact bridge w r (by omega) hi hm ht (by omega)

end
end Conjectures.Erdos272.Middle.SmallBridgeColumns
