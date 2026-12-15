module

public import LeanNext.SmallBridgeTie
public import LeanNext.LargeHeightSepTest

/-! At second minimum six the repeated-root estimate gives a lower
bound on the number of crooked avoiders even before reserving pairs.
Use that bound at the lower endpoint in the separator calculation. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeSep
open Finset WorstPoint Holes CoverGraph
open StarIntervalTable (scan scan_block)
open scoped Classical
noncomputable section

variable {n k h : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

def charge (n h : ℕ) :=
  let C := SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)
  let P := regularCap n 6 + 4*(1+C)
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  115*((17*R+40*C+68-(17*P+10*SmallHeight.rootPrice n h))/68)

theorem need (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 6) (hm : 6 ≤ B.card) (hi : n ≤ 299)
    (bad : szabo n < F.card) : charge n B.card ≤ 115*(gaps F c).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ 6 by decide) (by omega) (by omega)
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have root := SmallBridgeRoot.root_bound w r hk (by omega)
  have family := w.divide
  unfold szabo base at bad
  simp only [charge,SmallHeight.pairs,← Nat.choose_two_right]
  omega

def start (h : ℕ) :=
  if h = 6 then 254 else if h = 7 then 248 else if h = 8 then 227 else
  if h = 9 then 234 else if h = 10 then 242 else if h = 11 then 248 else
  if h = 12 then 254 else if h = 13 then 260 else if h = 14 then 268 else 275

def entry (n h : ℕ) :=
  decide (n < start h ∨ SmallBridgeLow.start 6 h ≤ n) ||
    LargeHeightSepTest.test n 6 h (charge n h)

def row (n : ℕ) := scan (fun j => entry n (10+j)) 6
def tie (n : ℕ) := SmallBridgeLow.wideTest n 6 && SmallBridgeLow.sparseTest n 6

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem t254 : scan (fun i => tie (254+i)) 30 = true := by decide +kernel
theorem b242 : scan (fun i => row (242+i)) 20 = true := by decide +kernel
theorem b262 : scan (fun i => row (262+i)) 20 = true := by decide +kernel
end

theorem bridge (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 6)
    (hm : 6 ≤ B.card) (height : B.card ≤ 15) (hn : start B.card ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  have lo : 227 ≤ n := le_trans (by unfold start; split_ifs <;> decide) hn
  by_cases old : SmallBridgeLow.start 6 B.card ≤ n
  · exact SmallBridgeLow.below w r (by omega) (by omega) (by omega) height (by omega) hu
      (by rwa [hk])
  by_cases eq : B.card = 6
  · rw [eq] at hn old
    have min : 254 ≤ n := hn
    rw [show SmallBridgeLow.start 6 6 = 284 by decide] at old
    have max : n < 284 := by omega
    have ok := scan_block (f := tie) (start := 254) (len := 30) t254 min max
    simp only [tie,Bool.and_eq_true] at ok
    apply SmallBridgeLow.first_six w r (by omega) hk (by omega) (by omega)
    · rw [eq]
      exact ok.1
    rw [eq]
    exact ok.2
  have limits : 10 ≤ B.card ∧ 242 ≤ n ∧ n < 282 := by
    have options : B.card = 6 ∨ SmallBridgeLow.start 6 B.card ≤ start B.card ∨
        (10 ≤ B.card ∧ 242 ≤ start B.card ∧ SmallBridgeLow.start 6 B.card ≤ 282) := by
      generalize B.card = h at hm height ⊢
      interval_cases h <;> decide
    omega
  have rows : row n = true := by
    by_cases low : n < 262
    · exact scan_block (f := row) (start := 242) (len := 20) b242 limits.2.1 low
    exact scan_block (f := row) (start := 262) (len := 20) b262 (by omega) limits.2.2
  have ok := scan_block (f := entry n) (start := 10) (len := 6)
    (i := B.card) rows limits.1 (by omega)
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at ok
  refine LargeHeightSepTest.sufficient w r (by omega) (by omega) (by omega)
    (by omega) hm ?_ (need w r hk hm hu)
  rw [hk]
  exact ok.resolve_left (by omega)

set_option maxHeartbeats 4000000 in
theorem uniform (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 275 ≤ n) (hi : n ≤ 299) : F.card ≤ szabo n := by
  by_cases six : Y.card = 6
  · have cap : start B.card ≤ 275 := by unfold start; split_ifs <;> decide
    exact bridge w r six (by omega) height (by omega) hi
  apply SmallBridgeLow.below w r hk low top height (by omega) hi
  refine le_trans ?_ lo
  have bound : 4 ≤ B.card := low.trans hk
  generalize Y.card = k at low top hk six ⊢
  generalize B.card = h at height bound hk ⊢
  have upper : k ≤ 5 := by omega
  interval_cases k <;> interval_cases h <;> decide

end
end Conjectures.Erdos272.Middle.SmallBridgeSep
