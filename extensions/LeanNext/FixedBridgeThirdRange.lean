module

public import LeanNext.FixedBridgeBill

/-!
Proposition lg:high, direct fixed-pair threshold in paper/tex/large.tex.
The third-grid support is used at the full integral tariff for every
board. All comparisons depend only on n.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeThirdRange
open WorstPoint
open StarIntervalTable (scan scan_block)
noncomputable section

def threshold (n : ℕ) :=
  if n ≤ 112 then 12 else if n ≤ 123 then 13 else if n ≤ 146 then 14
  else if n ≤ 184 then 15 else if n ≤ 213 then 16 else 18

def row (n : ℕ) :=
  let k := threshold n
  FixedBridgeBill.passes n k (LargeHeightLookup.price k) (LargeHeightLookup.rebate n k)

section
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

private theorem a : scan (fun i => row (100+i)) 50 = true := by decide +kernel
private theorem b : scan (fun i => row (150+i)) 50 = true := by decide +kernel
private theorem d : scan (fun i => row (200+i)) 50 = true := by decide +kernel
private theorem e : scan (fun i => row (250+i)) 35 = true := by decide +kernel

end

variable {n : ℕ} {F : Family} {c x : ℤ} {W Y : Block}

theorem check (hn : 100 ≤ n) (hu : n ≤ 284) : row n = true := by
  by_cases i : n < 150
  · exact scan_block (f := row) (start := 100) (len := 50) a hn i
  by_cases j : n < 200
  · exact scan_block (f := row) (start := 150) (len := 50) b (by omega) j
  by_cases k : n < 250
  · exact scan_block (f := row) (start := 200) (len := 50) d (by omega) k
  exact scan_block (f := row) (start := 250) (len := 35) e (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 284) (hk : threshold n ≤ Y.card) :
    F.card ≤ szabo n := by
  have size : 10 ≤ threshold n ∧ threshold n ≤ 18 := by
    unfold threshold
    split_ifs <;> omega
  exact FixedBridgeBill.checked w r (by omega) (by omega) (by omega)
    hk size.1 hk (check hn hu)

end
end Conjectures.Erdos272.Middle.FixedBridgeThirdRange
