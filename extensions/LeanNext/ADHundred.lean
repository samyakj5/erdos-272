module

public import LeanNext.ADSixth
public import LeanNext.ADLittle
public import LeanNext.ADJoint

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
Join the triple estimates from 100 through 299 points. At 101 points
with minimum avoider size nine and both fifth and seventh steps
occupied, use the common-pivot estimate at width three. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADHundred
open Finset WorstPoint ReserveGrid
open ADSeries (Occupied)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n : ℕ} {c u : ℤ}

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 103) : F.card ≤ szabo n := by
  by_cases low : W.card ≤ 5
  · apply ADLowerDirect.bound w r hk hn (by omega)
    rwa [ADLowerDirect.cutoff,ite_eq_right (show ¬116 ≤ n by omega),
      ite_eq_right (show ¬104 ≤ n by omega)]
  by_cases six : W.card = 6
  · exact ADSixth.oriented w hr r hk hn hu six
  by_cases tiny : W.card ≤ 9
  · by_cases clean : n ≠ 101 ∨ W.card ≠ 9 ∨ ¬ Occupied F c 5 ∨ ¬ Occupied F c 7
    · exact ADLittle.oriented w hr r hk hn hu (by omega) tiny clean
    push Not at clean
    obtain ⟨en,eh,five,seven⟩ := clean
    exact ADJoint.from_width (span := 3) w hr r hk (by omega) (by omega) five seven
      (by rw [en,eh]; exact ADJoint.nine101)
  by_cases mid : W.card ≤ 27
  · exact ADNarrowBound.oriented w hr r hk hn (by omega) (by omega) mid
  exact ADMaxHigh.oriented w hr r hk hn (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases high : 104 ≤ n
  · exact ADEndBand.bound w r hk high hu
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn (by omega)
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn (by omega)
  rwa [reflect_card] at rev

theorem triples (hn : 100 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADHundred
