module

public import LeanNext.LargeHeightMiddle
public import LeanNext.SmallBridgeColumns

/-!
The weighted one-label estimate of Proposition lg:high, applied to
the intermediate reservation. Retain the separate charges for the
first four occurrences in a core residue. This reduces the board
cutoff without changing the mixed-step price.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightColumns
open Finset WorstPoint Holes CoverGraph
open SmallHeight (secondPrice)
open SevenBridge (scale rate signed overhead)
open StarIntervalTable (scan scan_block)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n h k N : ℕ} {c x : ℤ} {W Y : Block}

def test (n k h N : ℕ) :=
  signed n h && SmallBridgeColumns.paid (scale n) (rate n h)
    (2*secondPrice n (k-1)+overhead n h (k-1))
    (regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h))))
    (4*(SmallHeight.pairs n+1+(n-1)/4)) 0 (4*N) 0

theorem sufficient (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ W.card) (pass : test n Y.card W.card N = true)
    (need : szabo n < F.card → N ≤ 115*(gaps F c).card) : F.card ≤ szabo n := by
  by_contra! bad
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  simp only [test,Bool.and_eq_true] at pass
  have weight := SmallBridgeColumns.away w r lt room hi lo pass.1
  have req : 4*N ≤ 0+460*(gaps F c).card + 0*deficit n (ordinary F) := by
    have := need bad
    omega
  have fit := SmallBridgeColumns.paid_sound req weight pass.2
  have family := w.divide
  unfold SmallHeight.pairs at fit
  simp only [← Nat.choose_two_right] at fit
  unfold szabo base at bad
  omega

def start (h : ℕ) :=
  if h = 18 ∨ (21 ≤ h ∧ h ≤ 22) then 178 else if h ≤ 20 then 176
  else if h = 23 then 179 else if h ≤ 25 then 180 else 182

def trial (n h : ℕ) := decide (n < start h) || test n 4 h (SmallBridge.minimum n h)

def row (n : ℕ) := scan (fun i => trial n (16+i)) 12

section
set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem first : scan (fun i => row (176+i)) 11 = true := by decide +kernel
private theorem last : scan (fun i => row (187+i)) 11 = true := by decide +kernel

end

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : start W.card ≤ n) (hu : n ≤ 219) (hk : Y.card = 4)
    (hm : 16 ≤ W.card) (ht : W.card ≤ 27) : F.card ≤ szabo n := by
  by_cases old : 198 ≤ n
  · exact LargeHeightMiddle.uniform w r old hu hk hm ht
  have low : 176 ≤ n := by unfold start at hn; split_ifs at hn <;> omega
  have passed : row n = true := by
    by_cases small : n < 187
    · exact scan_block (f := row) (start := 176) (len := 11) first low small
    exact scan_block (f := row) (start := 187) (len := 11) last (by omega) (by omega)
  have good := scan_block (f := trial n) (i := W.card) (start := 16) (len := 12)
    passed hm (by omega)
  simp only [trial,Bool.or_eq_true,decide_eq_true_eq] at good
  have test4 := good.resolve_left (not_lt.mpr hn)
  rw [← hk] at test4
  have oriented {G : Family} {C V : Block} {p u : ℤ}
      (z : Witness G n p C) (a : Second G p u V) (hr : ReserveGrid.Right G p)
      (eq : V.card = 4) (size : 16 ≤ C.card)
      (check : test n V.card C.card (SmallBridge.minimum n C.card) = true) :
      G.card ≤ szabo n :=
    sufficient z a eq.ge (by omega) (by omega) (by omega) (by omega) check
      (LargeHeightMiddle.minimum_le z hr a eq.ge (by omega) hu size)
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w r hr hk hm test4
  have rev := oriented (UnequalCentre.reverse_witness w) (UnequalCentre.reverse_second r n) hr
    (by simpa using hk) (by simpa using hm) (by simpa using test4)
  rwa [reflect_card] at rev

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 182 ≤ n) (hu : n ≤ 219) (hk : Y.card = 4)
    (hm : 16 ≤ W.card) (ht : W.card ≤ 27) : F.card ≤ szabo n :=
  bound w r (le_trans (by unfold start; split_ifs <;> decide) hn) hu hk hm ht

end
end Conjectures.Erdos272.Middle.LargeHeightColumns
