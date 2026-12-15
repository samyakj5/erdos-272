module

public import LeanNext.LargeHeightShortA
public import LeanNext.LargeHeightFast110
public import LeanNext.LargeHeightFast120
public import LeanNext.LargeHeightFast130
public import LeanNext.LargeHeightFast140
public import LeanNext.LargeHeightFast150
public import LeanNext.LargeHeightFast160
public import LeanNext.LargeHeightFast170
public import LeanNext.LargeHeightFast180
public import LeanNext.LargeHeightFast190
public import LeanNext.LargeHeightFast200
public import LeanNext.LargeHeightFast210
public import LeanNext.LargeHeightFast220
public import LeanNext.LargeHeightFast230
public import LeanNext.LargeHeightFast240
public import LeanNext.LargeHeightFast250
public import LeanNext.LargeHeightFast260
public import LeanNext.LargeHeightFast270
public import LeanNext.LargeHeightFast280
public import LeanNext.LargeHeightFast290

/-!
Proposition lg:high of paper/tex/large.tex. Certify the reservation
comparison at the first eligible second minimum in each row.
The remaining heights go directly to LargeHeightTest.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightFastAll
open Finset WorstPoint
open LargeHeightShortTable (row threshold floorHeight)
open StarIntervalTable (scan scan_block)

variable {n : ℕ} {F : Family} {c x : ℤ} {W Y : Block}

set_option maxHeartbeats 1000000 in
theorem checked (hn : 100 ≤ n) (hu : n ≤ 299) : row n = true := by
  by_cases a : n < 110
  · exact scan_block (f := row) (start := 100) (len := 10) LargeHeightShortA.first hn a
  rw [← LargeHeightFast.row_eq]
  by_cases b : n < 120
  · exact scan_block (f := LargeHeightFast.row) (start := 110) (len := 10) LargeHeightFast110.checked (by omega) b
  by_cases d : n < 130
  · exact scan_block (f := LargeHeightFast.row) (start := 120) (len := 10) LargeHeightFast120.checked (by omega) d
  by_cases e : n < 140
  · exact scan_block (f := LargeHeightFast.row) (start := 130) (len := 10) LargeHeightFast130.checked (by omega) e
  by_cases f : n < 150
  · exact scan_block (f := LargeHeightFast.row) (start := 140) (len := 10) LargeHeightFast140.checked (by omega) f
  by_cases g : n < 160
  · exact scan_block (f := LargeHeightFast.row) (start := 150) (len := 10) LargeHeightFast150.checked (by omega) g
  by_cases h : n < 170
  · exact scan_block (f := LargeHeightFast.row) (start := 160) (len := 10) LargeHeightFast160.checked (by omega) h
  by_cases i : n < 180
  · exact scan_block (f := LargeHeightFast.row) (start := 170) (len := 10) LargeHeightFast170.checked (by omega) i
  by_cases j : n < 190
  · exact scan_block (f := LargeHeightFast.row) (start := 180) (len := 10) LargeHeightFast180.checked (by omega) j
  by_cases k : n < 200
  · exact scan_block (f := LargeHeightFast.row) (start := 190) (len := 10) LargeHeightFast190.checked (by omega) k
  by_cases l : n < 210
  · exact scan_block (f := LargeHeightFast.row) (start := 200) (len := 10) LargeHeightFast200.checked (by omega) l
  by_cases m : n < 220
  · exact scan_block (f := LargeHeightFast.row) (start := 210) (len := 10) LargeHeightFast210.checked (by omega) m
  by_cases p : n < 230
  · exact scan_block (f := LargeHeightFast.row) (start := 220) (len := 10) LargeHeightFast220.checked (by omega) p
  by_cases q : n < 240
  · exact scan_block (f := LargeHeightFast.row) (start := 230) (len := 10) LargeHeightFast230.checked (by omega) q
  by_cases r : n < 250
  · exact scan_block (f := LargeHeightFast.row) (start := 240) (len := 10) LargeHeightFast240.checked (by omega) r
  by_cases s : n < 260
  · exact scan_block (f := LargeHeightFast.row) (start := 250) (len := 10) LargeHeightFast250.checked (by omega) s
  by_cases t : n < 270
  · exact scan_block (f := LargeHeightFast.row) (start := 260) (len := 10) LargeHeightFast260.checked (by omega) t
  by_cases u : n < 280
  · exact scan_block (f := LargeHeightFast.row) (start := 270) (len := 10) LargeHeightFast270.checked (by omega) u
  by_cases v : n < 290
  · exact scan_block (f := LargeHeightFast.row) (start := 280) (len := 10) LargeHeightFast280.checked (by omega) v
  exact scan_block (f := LargeHeightFast.row) (start := 290) (len := 10) LargeHeightFast290.checked (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (hk : threshold n W.card ≤ Y.card) (top : W.card ≤ 1+n/2) :
    F.card ≤ szabo n :=
  LargeHeightShortTable.from_row w r hn hu hm hk top (checked hn hu)

end Conjectures.Erdos272.Middle.LargeHeightFastAll
