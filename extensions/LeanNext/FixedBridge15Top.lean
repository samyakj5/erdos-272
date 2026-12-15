module

public import LeanNext.FixedBridge15Full
public import LeanNext.FixedBridge15CrossCount
public import LeanNext.HeightFifteenThree

/-!
Equation lg:lines and the fixed-pair threshold in paper/tex/large.tex,
using the three full progression grids at multiplier 141. The doubled
step exclusions enter from board 234, with a sixth pair on board 260.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Top
open WorstPoint
open StarIntervalTable (scan scan_block)
open scoped Classical
noncomputable section

variable {n : ℕ} {F : Family} {W Y : Block} {c x : ℤ}

theorem strong : FixedBridge15Local.More 141 := by
  intro X P hp size gap boardX
  obtain ⟨base,full⟩ := GramBridge.fifteen hp size gap boardX
  exact ⟨by omega,full⟩

def amount (n : ℕ) :=
  if 234 ≤ n then FixedBridgeTiers.total n 15 - FixedBridge15Cross.saving n (n/13)
  else FixedBridgeTiers.total n 15

def row (n : ℕ) := FixedBridge15Full.row n 141 (amount n)

section
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

private theorem a : scan (fun i => row (218+i)) 25 = true := by decide +kernel
private theorem b : scan (fun i => row (243+i)) 26 = true := by decide +kernel

end

theorem check (hn : 218 ≤ n) (hu : n ≤ 268) : row n = true := by
  by_cases i : n < 243
  · exact scan_block (f := row) (start := 218) (len := 25) a hn i
  exact scan_block (f := row) (start := 243) (len := 26) b (by omega) (by omega)

theorem upper (w : Witness F n c W) (r : Second F c x Y) (hn : 218 ≤ n)
    (hu : n ≤ 268) (hk : 15 ≤ Y.card) : F.card ≤ szabo n := by
  refine FixedBridge15Full.checked strong (by decide) le_rfl w r (by omega) (by omega)
    hk (check hn hu) ?_
  intro top
  have sub := FixedBridge.sub F c 15
  have bad := FixedBridge.bad F c 15
  have big := FixedBridge.large w r hk
  rw [amount]
  split
  next low => exact FixedBridge15Cross.count w top low (by omega) sub bad big
  exact FixedBridgeTiers.family w top (by decide : 6 ≤ 15) sub bad big

def threshold (n : ℕ) :=
  if n ≤ 268 then min 15 (FixedBridge16.threshold n) else FixedBridge16.threshold n

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : threshold n ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases high : 268 < n
  · rw [threshold,ite_eq_right (by omega : ¬ n ≤ 268)] at hk
    exact FixedBridge16Top.bound w r hn hu hk
  rw [threshold,ite_eq_left (by omega : n ≤ 268)] at hk
  by_cases low : n ≤ 184
  · have cutoff : FixedBridge16.threshold n ≤ 15 := by
      unfold FixedBridge16.threshold FixedBridgeThirdRange.threshold
      split_ifs <;> omega
    rw [min_eq_right cutoff] at hk
    exact FixedBridge16Top.bound w r hn hu hk
  have size : 15 ≤ Y.card := by
    have cutoff : 15 ≤ FixedBridge16.threshold n := by
      unfold FixedBridge16.threshold FixedBridgeThirdRange.threshold
      split_ifs <;> omega
    exact (le_min le_rfl cutoff).trans hk
  by_cases early : n ≤ 217
  · exact FixedBridge15Full.early w r (by omega) early size
  exact upper w r (by omega) (by omega) size

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 268) (hk : 15 ≤ Y.card) :
    F.card ≤ szabo n := by
  apply bound w r hn (by omega)
  rw [threshold,ite_eq_left hu]
  exact (min_le_left ..).trans hk

end
end Conjectures.Erdos272.Middle.FixedBridge15Top
