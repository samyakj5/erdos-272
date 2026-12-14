module

public import LeanNext.ADNine
public import LeanNext.ADBelow

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
The directed estimates on boards 150 through 159 are symmetric after
reflection. Combine them at the original worst point and second point. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNext
open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 150 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 160 ≤ n
  · exact ADFinal.bound w r hk upper hu
  have top : n ≤ 159 := by omega
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 8
  · exact UnequalEnd.unequal_three w r hk (by omega) (by omega) (by omega) hu
  by_cases nine : W.card = 9
  · exact ADNine.bound w r hk hn top nine
  by_cases mid : W.card ≤ 27
  · exact ADBelow.bound w r hk hn top (by omega) mid
  exact ADSharpHigh.bound w r hk hn top (by omega)

theorem triples (hn : 150 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADNext
