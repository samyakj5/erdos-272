module

public import LeanNext.SmallBridgeExtend
public import LeanNext.SmallBridgeAll

/-! Additional boards paid by the mixed prices through step ten. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeExtend
open Finset WorstPoint Holes CoverGraph
open SevenBridge (scale rate signed overhead)
open SmallHeight (secondPrice)
open SmallBridgePlus (demand)
open StarIntervalTable (scan scan_block)
open scoped Classical
noncomputable section

variable {F : Family} {n k h : ℕ} {B W Y : Block} {c x u : ℤ}

def fees (n h : ℕ) := 4*(outlay n h+36000)

theorem demands (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (hn : 220 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (hh : W.card ≤ 27)
    (bad : szabo n < F.card) :
    demand n W.card ≤ fees n W.card + 460*(gaps F c).card + 5*deficit n (ordinary F) := by
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have charge := estimate w hn hu hm hh
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have total := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  obtain ⟨p,data⟩ := w.data
  have eq := data.atlas.eq
  unfold SmallBridgeFirst.Charge at charge
  unfold szabo at bad
  unfold demand fees SmallHeight.pairs
  rw [← Nat.choose_two_right]
  omega

def test (n k h : ℕ) :=
  signed n h && SmallBridgeColumns.paid (scale n) (rate n h) (2*secondPrice n (k-1)+overhead n h (k-1))
    (regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h))))
    (4*(SmallHeight.pairs n+1+(n-1)/4)) (fees n h) (demand n h) 5

theorem direct (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (pass : test n Y.card B.card = true) : F.card ≤ szabo n := by
  by_contra! bad
  have need := demands w r low hn hu hm ht bad
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  simp only [test,Bool.and_eq_true] at pass
  have bill := SmallBridgeColumns.away w r lt room (by omega) (by omega) pass.1
  have ok : SmallBridgeColumns.paid (scale n) (rate n B.card)
      (2*secondPrice n (Y.card-1)+overhead n B.card (Y.card-1))
      (regularCap n Y.card + 4*(1+((n-1).choose 2-(n-1-B.card).choose 2)))
      (4*szabo n) (fees n B.card) (demand n B.card) 5 = true := by
    simpa only [szabo,base,Nat.choose_two_right,SmallHeight.pairs] using pass.2
  have fit := SmallBridgeColumns.paid_sound need bill ok
  have family := w.divide
  omega

def five (h : ℕ) :=
  if h ≤ 19 then 220 else if h ≤ 21 then 222 else if h ≤ 23 then 224 else
  if h ≤ 25 then 228 else if h = 26 then 230 else 231

def six (h : ℕ) :=
  if h = 16 then 270 else if h = 17 then 272 else if h = 18 then 273 else
  if h = 19 then 275 else if h = 20 then 276 else if h ≤ 22 then 278 else
  if h ≤ 24 then 282 else if h = 25 then 284 else if h = 26 then 285 else 287

def entry (k n h : ℕ) :=
  decide ((k = 5 ∧ (n < five h ∨ SmallBridgeColumns.five h ≤ n)) ∨
    (k = 6 ∧ n < six h)) || test n k h

def row (k n : ℕ) := scan (fun j => entry k n (16+j)) 12

def batch (k start : ℕ) := scan (fun i => row k (start+i)) 10

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

theorem six270 : batch 6 270 = true := by decide +kernel
theorem six280 : batch 6 280 = true := by decide +kernel
theorem five220 : scan (fun i => row 5 (220+i)) 11 = true := by decide +kernel

end

theorem bridge (w : Witness F n c B) (r : Second F c u Y)
    (lo : 220 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (second : Y.card = 4 ∨ (Y.card = 5 ∧ five B.card ≤ n) ∨ (Y.card = 6 ∧ six B.card ≤ n)) :
    F.card ≤ szabo n := by
  by_cases easy : Y.card = 4 ∨ (Y.card = 5 ∧ SmallBridgeColumns.five B.card ≤ n) ∨
      (Y.card = 6 ∧ 290 ≤ n)
  · exact SmallBridgeColumns.bridge w r lo hi hm ht easy
  have pass : row Y.card n = true := by
    rcases second with eq | ⟨eq,start⟩ | ⟨eq,start⟩
    · omega
    · have old : SmallBridgeColumns.five B.card ≤ 231 := by
        unfold SmallBridgeColumns.five
        split_ifs <;> decide
      rw [eq]
      exact scan_block (f := row 5) (start := 220) (len := 11) five220 lo (by omega)
    have low : 270 ≤ six B.card := by unfold six; split_ifs <;> decide
    rw [eq]
    by_cases small : n < 280
    · exact scan_block (f := row 6) (start := 270) (len := 10) six270 (by omega) small
    exact scan_block (f := row 6) (start := 280) (len := 10) six280 (by omega) (by omega)
  have ok := scan_block (f := entry Y.card n) (start := 16) (len := 12)
    (i := B.card) pass hm (by omega)
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact direct w r (by omega) (by omega) (by omega) lo hi hm ht (ok.resolve_left (by omega))

theorem uniform (w : Witness F n c B) (r : Second F c u Y)
    (lo : 287 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (low : 4 ≤ Y.card) (top : Y.card ≤ 6) : F.card ≤ szabo n := by
  have cap : five B.card ≤ 231 := by unfold five; split_ifs <;> decide
  have cap' : six B.card ≤ 287 := by unfold six; split_ifs <;> decide
  exact bridge w r (by omega) hi hm ht (by omega)

theorem main (w : Witness F n c B) (r : Second F c u Y)
    (lo : 278 ≤ n) (hi : n ≤ 299) (hm : 16 ≤ B.card) (ht : B.card ≤ 22)
    (low : 4 ≤ Y.card) (top : Y.card ≤ 6) : F.card ≤ szabo n := by
  have cap : five B.card ≤ 231 := by unfold five; split_ifs <;> decide
  have cap' : six B.card ≤ 278 := by unfold six; split_ifs <;> omega
  exact bridge w r (by omega) hi hm (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.SmallBridgeExtend
