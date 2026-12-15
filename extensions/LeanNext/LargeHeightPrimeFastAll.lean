module

public import LeanNext.LargeHeightPrimeFast

/-!
Proposition lg:high of paper/tex/large.tex. Certify the reservation
comparison at the first eligible second minimum in each row.
Only the additional entries in LargeHeightPrimeFast require a new charge.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPrimeFastAll
open LargeHeightPrimeFast (row)
open StarIntervalTable (scan scan_block)

variable {n : ℕ}

section
set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem part100 : scan (fun i => row (100+i)) 10 = true := by decide +kernel
private theorem part110 : scan (fun i => row (110+i)) 10 = true := by decide +kernel
private theorem part120 : scan (fun i => row (120+i)) 10 = true := by decide +kernel
private theorem part130 : scan (fun i => row (130+i)) 10 = true := by decide +kernel
private theorem part140 : scan (fun i => row (140+i)) 10 = true := by decide +kernel
private theorem part150 : scan (fun i => row (150+i)) 10 = true := by decide +kernel
private theorem part160 : scan (fun i => row (160+i)) 10 = true := by decide +kernel
private theorem part170 : scan (fun i => row (170+i)) 10 = true := by decide +kernel
private theorem part180 : scan (fun i => row (180+i)) 10 = true := by decide +kernel
private theorem part190 : scan (fun i => row (190+i)) 10 = true := by decide +kernel
private theorem part200 : scan (fun i => row (200+i)) 10 = true := by decide +kernel
private theorem part210 : scan (fun i => row (210+i)) 10 = true := by decide +kernel
private theorem part220 : scan (fun i => row (220+i)) 10 = true := by decide +kernel
private theorem part230 : scan (fun i => row (230+i)) 10 = true := by decide +kernel
private theorem part240 : scan (fun i => row (240+i)) 10 = true := by decide +kernel
private theorem part250 : scan (fun i => row (250+i)) 10 = true := by decide +kernel
private theorem part260 : scan (fun i => row (260+i)) 10 = true := by decide +kernel
private theorem part270 : scan (fun i => row (270+i)) 10 = true := by decide +kernel
private theorem part280 : scan (fun i => row (280+i)) 10 = true := by decide +kernel
private theorem part290 : scan (fun i => row (290+i)) 10 = true := by decide +kernel

end

set_option maxHeartbeats 1000000 in
theorem checked (hn : 100 ≤ n) (hu : n ≤ 299) : LargeHeightPrimeTable.row n = true := by
  rw [← LargeHeightPrimeFast.row_eq]
  by_cases a : n < 110
  · exact scan_block (f := row) (start := 100) (len := 10) part100 hn a
  by_cases b : n < 120
  · exact scan_block (f := row) (start := 110) (len := 10) part110 (by omega) b
  by_cases d : n < 130
  · exact scan_block (f := row) (start := 120) (len := 10) part120 (by omega) d
  by_cases e : n < 140
  · exact scan_block (f := row) (start := 130) (len := 10) part130 (by omega) e
  by_cases f : n < 150
  · exact scan_block (f := row) (start := 140) (len := 10) part140 (by omega) f
  by_cases g : n < 160
  · exact scan_block (f := row) (start := 150) (len := 10) part150 (by omega) g
  by_cases h : n < 170
  · exact scan_block (f := row) (start := 160) (len := 10) part160 (by omega) h
  by_cases i : n < 180
  · exact scan_block (f := row) (start := 170) (len := 10) part170 (by omega) i
  by_cases j : n < 190
  · exact scan_block (f := row) (start := 180) (len := 10) part180 (by omega) j
  by_cases k : n < 200
  · exact scan_block (f := row) (start := 190) (len := 10) part190 (by omega) k
  by_cases l : n < 210
  · exact scan_block (f := row) (start := 200) (len := 10) part200 (by omega) l
  by_cases m : n < 220
  · exact scan_block (f := row) (start := 210) (len := 10) part210 (by omega) m
  by_cases p : n < 230
  · exact scan_block (f := row) (start := 220) (len := 10) part220 (by omega) p
  by_cases q : n < 240
  · exact scan_block (f := row) (start := 230) (len := 10) part230 (by omega) q
  by_cases r : n < 250
  · exact scan_block (f := row) (start := 240) (len := 10) part240 (by omega) r
  by_cases s : n < 260
  · exact scan_block (f := row) (start := 250) (len := 10) part250 (by omega) s
  by_cases t : n < 270
  · exact scan_block (f := row) (start := 260) (len := 10) part260 (by omega) t
  by_cases u : n < 280
  · exact scan_block (f := row) (start := 270) (len := 10) part270 (by omega) u
  by_cases v : n < 290
  · exact scan_block (f := row) (start := 280) (len := 10) part280 (by omega) v
  exact scan_block (f := row) (start := 290) (len := 10) part290 (by omega) (by omega)

end Conjectures.Erdos272.Middle.LargeHeightPrimeFastAll
