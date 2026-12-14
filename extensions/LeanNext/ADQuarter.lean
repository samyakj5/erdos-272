module

public import LeanNext.ADPhase
public import LeanNext.ADLowerDirect
public import LeanNext.ADLowEight
public import LeanNext.ADClipHigh
public import LeanNext.ADReachNext

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
The direct length cut handles heights through seven. At eight and nine
use the endpoint bounds, then the weighted estimates for middle and
large heights. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADQuarter
open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 130 ≤ n
  · exact ADPhase.bound w r hk upper hu
  have top : n ≤ 129 := by omega
  by_cases low : W.card ≤ 7
  · apply ADLowerDirect.bound w r hk (by omega) hu
    rwa [ADLowerDirect.cutoff,ite_eq_left (show 116 ≤ n by omega)]
  by_cases eight : W.card = 8
  · exact ADLowEight.bound w r hk hn (by omega) eight
  by_cases nine : W.card = 9
  · exact ADWidth.nine w r hk hn (by omega) nine
  by_cases mid : W.card ≤ 27
  · exact ADReachNext.bound w r hk hn top (by omega) mid
  exact ADClipHigh.bound w r hk (by omega) (by omega) (by omega)

theorem triples (hn : 124 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADQuarter
