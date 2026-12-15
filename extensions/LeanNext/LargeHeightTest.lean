module

public import LeanNext.LargeHeightCap

/-!
Proposition lg:high, first descent in paper/tex/large.tex.
For second minimum at least four, certify the indicated upper bands.
Only four applications of the ordinary-interval estimate are used.
The kernel checks every integer height through 1 + floor(n/2).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightTest
open Finset WorstPoint CoverGraph
open UnequalHigh (pairCount pair_eq exceptional)
open LargeHeightCap (saving iterate)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h u : ℕ} {F : Family} {W Y : Block} {c x : ℤ}

def floorHeight (n : ℕ) :=
  if n < 175 then 55 else if n < 200 then 58 else if n < 225 then 56
  else if n < 250 then 48 else if n < 275 then 44 else 41

def basePrice (n : ℕ) :=
  ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n

def passes (n h base u : ℕ) : Bool :=
  let E := base + ADFinal.total (ADWide.price n h) 18
  let T := n+(n-1)/4
  let V := ADFinal.total (StarEarly.fee n h) (PairBlockers.limit n h)
  decide (2*(E+115*u) < 230*T + 15*saving n h) ||
    decide (19*E+2500*u+300*(n-2+exceptional n)+165*n+315*V <
      300*pairCount (n-1)+2500*T)

def trial (n base h : ℕ) :=
  passes n h base (iterate n h 0) || passes n h base (iterate n h 4)

def row (n : ℕ) :=
  scan (fun i => trial n (basePrice n) (floorHeight n+i)) (2+n/2-floorHeight n)

theorem cover (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (hn : 160 ≤ n) (hu : n ≤ 299) (hm : 30 ≤ W.card)
    (big : szabo n < F.card) {i : ℕ}
    (test : passes n W.card (basePrice n) (iterate n W.card i) = true) : F.card ≤ szabo n := by
  have charge := HighAvoid.estimate w hn hu (by omega)
  have upper := LargeHeightCap.upper w r hk hu hm big i
  have few := HighAvoid.crooked_three w r hk
  simp only [passes,basePrice,ADFinal.total_eq,saving,pair_eq,Bool.or_eq_true,
    decide_eq_true_eq] at test
  rcases test with h|h
  · exact HighAvoid.finish w r hk charge upper few h
  exact HighAvoid.combine w r hk charge upper few h

theorem from_row (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (hn : 160 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (top : W.card ≤ 1+n/2) (check : row n = true) : F.card ≤ szabo n := by
  have size : 30 ≤ W.card := by unfold floorHeight at hm; split_ifs at hm <;> omega
  have ok := scan_block (f := trial n (basePrice n)) (start := floorHeight n)
    (len := 2+n/2-floorHeight n) (i := W.card) check hm (by omega)
  rw [trial,Bool.or_eq_true] at ok
  by_contra! big
  rcases ok with a|a
  · exact big.not_ge (cover w r hk hn hu size big (i := 0) a)
  exact big.not_ge (cover w r hk hn hu size big (i := 4) a)

section
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
private theorem first : scan (fun j => row (160+j)) 15 = true := by decide +kernel
private theorem second : scan (fun j => row (175+j)) 15 = true := by decide +kernel
private theorem third : scan (fun j => row (190+j)) 15 = true := by decide +kernel
private theorem fourth : scan (fun j => row (205+j)) 15 = true := by decide +kernel
private theorem fifth : scan (fun j => row (220+j)) 10 = true := by decide +kernel
private theorem sixth : scan (fun j => row (230+j)) 10 = true := by decide +kernel
private theorem seventh : scan (fun j => row (240+j)) 10 = true := by decide +kernel
private theorem eighth : scan (fun j => row (250+j)) 10 = true := by decide +kernel
private theorem ninth : scan (fun j => row (260+j)) 10 = true := by decide +kernel
private theorem tenth : scan (fun j => row (270+j)) 10 = true := by decide +kernel
private theorem eleventh : scan (fun j => row (280+j)) 10 = true := by decide +kernel
private theorem twelfth : scan (fun j => row (290+j)) 10 = true := by decide +kernel
end

theorem checked (hn : 160 ≤ n) (hu : n ≤ 299) : row n = true := by
  by_cases a : n < 175
  · exact scan_block (f := row) (start := 160) (len := 15) first hn a
  by_cases b : n < 190
  · exact scan_block (f := row) (start := 175) (len := 15) second (by omega) b
  by_cases d : n < 205
  · exact scan_block (f := row) (start := 190) (len := 15) third (by omega) d
  by_cases e : n < 220
  · exact scan_block (f := row) (start := 205) (len := 15) fourth (by omega) e
  by_cases f : n < 230
  · exact scan_block (f := row) (start := 220) (len := 10) fifth (by omega) f
  by_cases g : n < 240
  · exact scan_block (f := row) (start := 230) (len := 10) sixth (by omega) g
  by_cases i : n < 250
  · exact scan_block (f := row) (start := 240) (len := 10) seventh (by omega) i
  by_cases j : n < 260
  · exact scan_block (f := row) (start := 250) (len := 10) eighth (by omega) j
  by_cases k : n < 270
  · exact scan_block (f := row) (start := 260) (len := 10) ninth (by omega) k
  by_cases l : n < 280
  · exact scan_block (f := row) (start := 270) (len := 10) tenth (by omega) l
  by_cases q : n < 290
  · exact scan_block (f := row) (start := 280) (len := 10) eleventh (by omega) q
  exact scan_block (f := row) (start := 290) (len := 10) twelfth (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (hn : 160 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (top : W.card ≤ 1+n/2) : F.card ≤ szabo n :=
  from_row w r hk hn hu hm top (checked hn hu)

end
end Conjectures.Erdos272.Middle.LargeHeightTest
