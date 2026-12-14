module

public import LeanNext.ADLowerConclusion
public import LeanNext.ADWideGraph
public import LeanNext.ADMidBlock
public import LeanNext.ADMidTable

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
The three graph comparisons close all second-minimum-three cases
for the next 56 board sizes, irrespective of the chosen orientation. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMidConclusion
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem estimate (w : Witness F n c W) (hr : Right F c)
    (hn : 160 ≤ n) (hu : n ≤ 219) (hm : 4+(n-92)/12 < W.card) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ADWide.expense n W.card := by
  obtain ⟨B,ho,hq,reserve⟩ := ADMidBlock.outside w hn hu hm
  exact ADWide.charge w hr (by omega) (by omega) ho hq reserve
    (fun _ hd => ADMidBlock.visits w hn hu hm hd)

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 164 ≤ n) (hu : n ≤ 219) (hm : 4+(n-92)/12 < W.card) :
    F.card ≤ szabo n := by
  by_contra! big
  have cost := estimate w hr (by omega) hu hm
  have checks : ADWideGraph.Checks n W.card (ADWide.expense n W.card) :=
    ADMidTable.paid hn hu hm (HeightConclusion.height w big)
  exact big.not_ge (ADWideGraph.bound w r hk (by omega) (by omega) (by omega) cost checks)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 164 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 220 ≤ n
  · exact ADLowerConclusion.bound w r hk upper hu
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 4+(n-92)/12
  · exact UnequalEnd.unequal_three w r hk (by omega) low (by omega) hu
  have hm : 4+(n-92)/12 < W.card := by omega
  have top : n ≤ 219 := by omega
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn top hm
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn top (by simpa using hm)
  rwa [reflect_card] at h'

theorem triples (hn : 164 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADMidConclusion
