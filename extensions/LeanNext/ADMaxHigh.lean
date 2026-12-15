module

public import LeanNext.ADMarker
public import LeanNext.ADRange
public import LeanNext.ADResidualBound

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
At height at least 28 only the first four steps can carry an
aligned visitor. Use the greatest such step as the marker. The
short-cell correction reduces the mixed charge at step two. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMaxHigh
open Finset WorstPoint ReserveGrid
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n i h : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def entry (n i base h : ℕ) : Bool :=
  ADSharpHigh.test n h (base+ADFinal.total (ADMarker.fee n h i i (ADResidualBound.cap n h)) n) (n-(h-(34-h)))

def band (n i : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMarker.rate i d ((n-1)/d)) n
  scan (fun j => entry n i base (28+j)) 15

def row (n : ℕ) := scan (fun j => band n (1+j)) (if n < 109 then 3 else 4)

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem block1 : scan (fun j => row (100+j)) 3 = true := by decide +kernel
private theorem block2 : scan (fun j => row (103+j)) 3 = true := by decide +kernel
private theorem block3 : scan (fun j => row (106+j)) 3 = true := by decide +kernel
private theorem block4 : scan (fun j => row (109+j)) 3 = true := by decide +kernel
private theorem block5 : scan (fun j => row (112+j)) 2 = true := by decide +kernel
end

theorem paid (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 28 ≤ h) (ht : h ≤ 42)
    (pos : 1 ≤ i) (limit : i*(h-1) ≤ n-1) :
    ADMarker.test n h i i (ADResidualBound.cap n h) (n-(h-(34-h))) = true := by
  have ok : row n = true := by
    by_cases a : n < 103
    · exact scan_block (f := row) (start := 100) (len := 3) block1 hn a
    by_cases b : n < 106
    · exact scan_block (f := row) (start := 103) (len := 3) block2 (by omega) b
    by_cases d : n < 109
    · exact scan_block (f := row) (start := 106) (len := 3) block3 (by omega) d
    by_cases e : n < 112
    · exact scan_block (f := row) (start := 109) (len := 3) block4 (by omega) e
    exact scan_block (f := row) (start := 112) (len := 2) block5 (by omega) (by omega)
  have len : i < 1+(if n < 109 then 3 else 4) := by
    have := (Nat.mul_le_mul_left i (show 27 ≤ h-1 by omega)).trans limit
    split <;> omega
  have active := scan_block (f := band n) (start := 1)
    (len := if n < 109 then 3 else 4) ok pos len
  exact scan_block
    (f := entry n i (ADFinal.total (fun d => ADMarker.rate i d ((n-1)/d)) n))
    (start := 28) (len := 15) (i := h) active hm (by omega)

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_cases done : (StarEarly.active F c).Nonempty → ADRange.cutoff n ≤ W.card
  · exact ADRange.oriented w hr r hk hn (by omega) hm done
  push Not at done
  obtain ⟨act,short⟩ := done
  have ht : W.card ≤ 42 := by
    unfold ADRange.cutoff at short
    split_ifs at short <;> omega
  obtain ⟨j,hj,top⟩ := exists_max_image (StarEarly.active F c) id act
  have one := (mem_Icc.mp (mem_filter.mp hj).1).1
  have lim := ADSharpHigh.visit_limit w (mem_filter.mp hj).2.2
  rw [PairBlockers.limit,Nat.le_div_iff_mul_le (show 0 < W.card-1 by omega)] at lim
  have proof := paid hn hu hm ht one lim
  exact ADMarker.from_test w hr r hk hn (by omega) (by omega) (.inr hj) top
    (ADResidualBound.mixed w hr hn hu (by omega)) (ADClip.cap w (by omega) (by omega))
    (by omega) proof

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADMaxHigh
