module

public import LeanNext.LargeHeightSepTest
public import LeanNext.SmallBridgeFine

/-!
Propositions lg:high and lg:separator of paper/tex/large.tex.
Use the first-step improvement on the reservation. A putative
counterexample itself gives a strict upper bound on the ordinary
deficit, so its five-unit charge can be moved to the opposite side.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSepBoost
open Finset WorstPoint Holes CoverGraph
open LargeHeightSepTest (test sufficient)
open SmallBridgePlus (demand)
open SmallBridgeExtend (fees)
open StarIntervalTable (scan scan_block)
open scoped Classical
noncomputable section

variable {F : Family} {n h k E : ℕ} {c x : ℤ} {W Y : Block}

def charge (n k h E : ℕ) :=
  let P := regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)))
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  115*((demand n h+5*R-E-5*P+479)/480)

theorem raised (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (bad : szabo n < F.card)
    (need : demand n W.card ≤ E+460*(gaps F c).card+5*deficit n (ordinary F)) :
    charge n Y.card W.card E ≤ 115*(gaps F c).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have family := w.divide
  simp only [charge]
  unfold SmallHeight.pairs
  simp only [← Nat.choose_two_right]
  unfold szabo base at bad
  omega

def price (n k h : ℕ) := max (SmallBridge.minimum n h) (charge n k h (fees n h))

theorem direct (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (room : 2*Y.card ≤ n)
    (hn : 220 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (ht : W.card ≤ 27)
    (pass : test n Y.card W.card (price n Y.card W.card) = true) :
    F.card ≤ szabo n := by
  apply sufficient w r low lt room (by omega) (by omega) pass
  intro bad
  exact max_le (SmallBridge.minimum_le w r low hn hu hm bad)
    (raised w r low lt bad (SmallBridgeExtend.demands w r low hn hu hm ht bad))

def six (h : ℕ) :=
  if h = 16 then 259 else if h ≤ 18 then 260 else if h = 19 then 262 else 263

def entry (n h : ℕ) :=
  decide (n < six h ∨ SmallBridgeExtend.six h ≤ n) || test n 6 h (price n 6 h)

def row (n : ℕ) := scan (fun j => entry n (16+j)) 6

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000

theorem six259 : scan (fun i => row (259+i)) 10 = true := by decide +kernel
theorem six269 : scan (fun i => row (269+i)) 9 = true := by decide +kernel

end

theorem bridge (w : Witness F n c W) (r : Second F c x Y)
    (hn : six W.card ≤ n) (hu : n ≤ 299) (hk : Y.card = 6)
    (hm : 16 ≤ W.card) (ht : W.card ≤ 21) : F.card ≤ szabo n := by
  have low : 259 ≤ n := le_trans (by unfold six; split_ifs <;> decide) hn
  by_cases old : SmallBridgeExtend.six W.card ≤ n
  · exact SmallBridgeExtend.bridge w r (by omega) hu hm (by omega)
      (Or.inr (Or.inr ⟨hk,old⟩))
  have cap : SmallBridgeExtend.six W.card ≤ 278 := by
    unfold SmallBridgeExtend.six
    split_ifs <;> omega
  have done : row n = true := by
    by_cases early : n < 269
    · exact scan_block (f := row) (start := 259) (len := 10) six259 low early
    exact scan_block (f := row) (start := 269) (len := 9) six269 (by omega) (by omega)
  have pass := scan_block (f := entry n) (i := W.card) (start := 16) (len := 6)
    done hm (by omega)
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at pass
  apply direct w r (by omega) (by omega) (by omega) (by omega) hu hm (by omega)
  rw [hk]
  exact pass.resolve_left (by omega)

end
end Conjectures.Erdos272.Middle.LargeHeightSepBoost
