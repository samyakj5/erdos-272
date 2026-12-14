module

public import LeanNext.ADNext
public import LeanNext.ADMulti
public import LeanNext.ADNineGap

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
At height nine the board of size 141 uses the five-term placement
estimate. At larger heights apply the weighted estimates. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMosaic
open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 140 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 150 ≤ n
  · exact ADNext.bound w r hk upper hu
  have top : n ≤ 149 := by omega
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 8
  · exact UnequalEnd.unequal_three w r hk (by omega) (by omega) (by omega) hu
  by_cases nine : W.card = 9
  · by_cases gap : n = 141
    · subst n
      exact ADNineGap.bound w r hk nine
    exact ADLowerHigh.nine w r hk hn top nine gap
  by_cases mid : W.card ≤ 27
  · exact ADMulti.bound w r hk hn top (by omega) mid
  exact ADLowerHigh.bound w r hk hn top (by omega)

theorem triples (hn : 140 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADMosaic
