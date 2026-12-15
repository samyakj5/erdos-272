module

public import LeanNext.ADQuarter
public import LeanNext.ADSliver

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
Match the short and intermediate estimates at height ten and use the
full-interval exclusion for the remaining heights. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADThreshold
open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 116 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 124 ≤ n
  · exact ADQuarter.bound w r hk upper hu
  have top : n ≤ 123 := by omega
  by_cases low : W.card ≤ 7
  · apply ADLowerDirect.bound w r hk (by omega) hu
    rwa [ADLowerDirect.cutoff,ite_eq_left hn]
  by_cases mid : 10 ≤ W.card ∧ W.card ≤ 27
  · exact ADReachSmall.bound w r hk (by omega) top mid.1 mid.2
  exact ADSliver.bound w r hk hn top (by omega)

theorem triples (hn : 116 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADThreshold
