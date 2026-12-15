module

public import LeanNext.FixedBridge

/-!
Proposition lg:high, fixed pair below the threshold in paper/tex/large.tex.
One comparison per board, with no upper restriction on the first
minimum beyond those inherent in Witness.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeRange
open WorstPoint
open StarIntervalTable (scan scan_block)
noncomputable section

def threshold (n : ℕ) :=
  if n ≤ 113 then 13 else if n ≤ 129 then 14 else if n ≤ 177 then 15
  else if n ≤ 194 then 16 else if n ≤ 273 then 18 else 19

def row (n : ℕ) := FixedBridge.test n (threshold n) (threshold n)

section
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

private theorem a : scan (fun i => row (100+i)) 50 = true := by decide +kernel
private theorem b : scan (fun i => row (150+i)) 50 = true := by decide +kernel
private theorem d : scan (fun i => row (200+i)) 50 = true := by decide +kernel
private theorem e : scan (fun i => row (250+i)) 50 = true := by decide +kernel

end

variable {n : ℕ} {F : Family} {c x : ℤ} {W Y : Block}

theorem check (hn : 100 ≤ n) (hu : n ≤ 299) : row n = true := by
  by_cases i : n < 150
  · exact scan_block (f := row) (start := 100) (len := 50) a hn i
  by_cases j : n < 200
  · exact scan_block (f := row) (start := 150) (len := 50) b (by omega) j
  by_cases k : n < 250
  · exact scan_block (f := row) (start := 200) (len := 50) d (by omega) k
  exact scan_block (f := row) (start := 250) (len := 50) e (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : threshold n ≤ Y.card) :
    F.card ≤ szabo n := by
  have size : 10 ≤ threshold n ∧ threshold n ≤ 19 := by
    unfold threshold
    split_ifs <;> omega
  exact FixedBridge.checked w r hu (by omega) (by omega) hk size.1 hk (check hn hu)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : 19 ≤ Y.card) :
    F.card ≤ szabo n := by
  apply bound w r hn hu
  unfold threshold
  split_ifs <;> omega

end
end Conjectures.Erdos272.Middle.FixedBridgeRange
