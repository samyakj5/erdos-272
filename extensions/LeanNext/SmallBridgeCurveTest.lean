module

public import LeanNext.SmallBridgeCurved
public import LeanNext.SmallBridgeSep

/-! At height nine and above, a counterexample needs many
ordinary rows. Use the resulting unit-slope bound at the root
before applying the separator estimate to the avoiding rows. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeTail
open Finset WorstPoint Holes CoverGraph
open StarIntervalTable (scan scan_block)
open SevenBridge (scale rate signed overhead)
open LargeHeightSepArithmetic (enough enough_sound)
open scoped Classical
noncomputable section

variable {n k h : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

def charge (n h : ℕ) :=
  let q := (n+6)/7
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  115*((R+4-(regularCap n 6+4+SmallHeight.rootPrice n h+4*q))/4)

def check (n h : ℕ) :=
  let P := regularCap n 6 + 4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)))
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  let q := (n+6)/7
  let T := 2*SmallHeight.secondPrice n 5 + overhead n h 5
  ready n q && signed n h && enough (n+1) q (scale n) (rate n h) P R T

set_option maxHeartbeats 1800000 in
theorem need (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 6)
    (lo : 7 ≤ B.card) (low : 12 ≤ n) (hi : n ≤ 368)
    (pass : check n B.card = true) (bad : szabo n < F.card) :
    charge n B.card ≤ 115*(gaps F c).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ 6 by decide) (by omega) (by omega)
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have family := w.divide
  simp only [check,Bool.and_eq_true] at pass
  obtain ⟨⟨valid,sign⟩,first⟩ := pass
  obtain ⟨a,data⟩ := w.data
  have weight := SmallBridgeColumns.away w r (by omega) (by omega) hi (by omega) sign
  rw [hk] at weight
  have high := enough_sound first weight data.atlas.eq (by
    unfold SmallHeight.pairs
    simp only [← Nat.choose_two_right]
    unfold szabo base at bad
    omega)
  have root := root_bound w r hk hi valid high.2
  simp only [charge,SmallHeight.pairs,← Nat.choose_two_right]
  unfold szabo base at bad
  omega

def start (h : ℕ) :=
  if h = 6 then 254 else if h = 7 then 248 else if h = 8 then 227 else
  if h = 9 then 228 else if h = 10 then 230 else if h = 11 then 236 else
  if h = 12 then 242 else if h = 13 then 243 else if h = 14 then 248 else 254

def entry (n h : ℕ) :=
  decide (n < start h ∨ SmallBridgeSep.start h ≤ n) ||
    (check n h && LargeHeightSepTest.test n 6 h (charge n h))

def row (n : ℕ) := scan (fun j => entry n (9+j)) 7

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem b228 : scan (fun i => row (228+i)) 16 = true := by decide +kernel
theorem b244 : scan (fun i => row (244+i)) 16 = true := by decide +kernel
theorem b260 : scan (fun i => row (260+i)) 15 = true := by decide +kernel
end

theorem bridge (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 6)
    (hm : 6 ≤ B.card) (height : B.card ≤ 15) (hn : start B.card ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases old : SmallBridgeSep.start B.card ≤ n
  · exact SmallBridgeSep.bridge w r hk hm height old hu
  have limits : 9 ≤ B.card ∧ 228 ≤ n ∧ n < 275 := by
    have options : SmallBridgeSep.start B.card ≤ start B.card ∨
        (9 ≤ B.card ∧ 228 ≤ start B.card ∧ SmallBridgeSep.start B.card ≤ 275) := by
      generalize B.card = h at hm height ⊢
      interval_cases h <;> decide
    omega
  have rows : row n = true := by
    by_cases low : n < 244
    · exact scan_block (f := row) (start := 228) (len := 16) b228 limits.2.1 low
    by_cases mid : n < 260
    · exact scan_block (f := row) (start := 244) (len := 16) b244 (by omega) mid
    exact scan_block (f := row) (start := 260) (len := 15) b260 (by omega) limits.2.2
  have ok := scan_block (f := entry n) (start := 9) (len := 7)
    (i := B.card) rows limits.1 (by omega)
  simp only [entry,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pay,test⟩ := ok.resolve_left (by omega)
  refine LargeHeightSepTest.sufficient w r (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_ (need w r hk (by omega) (by omega) (by omega) pay)
  rw [hk]
  exact test

set_option maxHeartbeats 4000000 in
theorem uniform (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 255 ≤ n) (hi : n ≤ 299) : F.card ≤ szabo n := by
  by_cases six : Y.card = 6
  · have cap : start B.card ≤ 254 := by unfold start; split_ifs <;> decide
    exact bridge w r six (by omega) height (by omega) hi
  apply SmallBridgeLow.below w r hk low top height (by omega) hi
  refine le_trans ?_ lo
  have bound : 4 ≤ B.card := low.trans hk
  generalize Y.card = k at low top hk six ⊢
  generalize B.card = h at height bound hk ⊢
  have upper : k ≤ 5 := by omega
  interval_cases k <;> interval_cases h <;> decide

end
end Conjectures.Erdos272.Middle.SmallBridgeTail
