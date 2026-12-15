module

public import LeanNext.ADJointTree
public import LeanNext.ADLowerFour
public import LeanNext.ADDoubleFive
public import LeanNext.TripleFinish

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
On the lower boards, apply the two orientations to the same arithmetic
certificate. Direct geometric estimates cover the three small heights. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointApply
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h p : ℕ} {c u : ℤ}
  {C : ℕ → ℕ → ℕ} {D : ADNarrow.Chart}

theorem small (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 93) (hm : W.card ≤ 5) :
    F.card ≤ szabo n := by
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleFinish.equal_three w r eq hk (by omega) (by omega)
  by_cases four : W.card = 4
  · by_cases low : n ≤ 91
    · exact ADLowerFour.four w r hk hn low four
    exact UnequalEnd.height_four w r hk four (by omega) (by omega)
  exact ADLowerFive.five w r hk hn hu (by omega)

def First (n p : ℕ) :=
  ∀ {F : Family} {W : Block} {c : ℤ}, Witness F n c W → Right F c →
    6 ≤ W.card → ADSchedule.First F n c p

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 80 ≤ n) (hu : n ≤ 93) (step : First n p)
    (ready : ADCommonPrice.Ready D 49) (ok : ADJointScan.Valid D C)
    (rows : ∀ {h}, 6 ≤ h → h ≤ 1+n/2 → ADJointTree.row C p n h = true) :
    F.card ≤ szabo n := by
  by_cases low : W.card ≤ 5
  · exact small w r hk hn hu low
  have hm : 6 ≤ W.card := by omega
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact ADJointTree.oriented w hr r hk hn hu hm (step w hr hm) ready ok (rows hm)
  have rev := UnequalCentre.reverse_witness w
  have size : 6 ≤ (reflected n W).card := by simpa using hm
  have done := ADJointTree.oriented rev hr (UnequalCentre.reverse_second r n) (by simpa using hk)
    hn hu size (step rev hr size) ready ok (rows size)
  rwa [reflect_card] at done

end
end Conjectures.Erdos272.Middle.ADJointApply
