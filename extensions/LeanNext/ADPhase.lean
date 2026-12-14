module

public import LeanNext.ADMosaic
public import LeanNext.ADPhaseHigh
public import LeanNext.ADWidth
public import LeanNext.ADReachMid

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
Heights eight and nine use short progressions. The remaining heights
above the direct cut use the weighted step bounds. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADPhase
open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 130 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 140 ≤ n
  · exact ADMosaic.bound w r hk upper hu
  have top : n ≤ 139 := by omega
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 7
  · exact UnequalEnd.unequal_three w r hk (by omega) (by omega) (by omega) hu
  by_cases eight : W.card = 8
  · exact ADWidth.eight w r hk (by omega) top eight
  by_cases nine : W.card = 9
  · exact ADWidth.nine w r hk (by omega) top nine
  by_cases mid : W.card ≤ 27
  · exact ADReachMid.bound w r hk hn top (by omega) mid
  exact ADPhaseHigh.bound w r hk (by omega) top (by omega)

theorem triples (hn : 130 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADPhase
