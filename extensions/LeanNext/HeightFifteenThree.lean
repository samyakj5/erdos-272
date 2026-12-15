module

public import LeanNext.HeightFifteenThreeRates
public import LeanNext.HeightFifteenThreeGrid
public import LeanNext.HeightFifteenAlt
public import LeanNext.HeightFifteenShort

/-!
Proposition lg:high of paper/tex/large.tex. A fifteen-point row with
at least three omissions has price 144 outside the integral-label
exception in HeightSixteenLabels.Broad 11. The exceptional rows still
have price 123. For a long core we distinguish the cases by the number
of terms outside its residue class.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset TriplePrice
open scoped Classical
noncomputable section

theorem fifteen_strong {X P : Block} (hp : Longest X P) (size : X.card = 15)
    (more : P.card+3 ≤ X.card) (boardX : X ⊆ board 299) :
    123 ≤ (privateSet X).card ∧
      (¬ HeightSixteenLabels.Broad 11 X → 144 ≤ (privateSet X).card) := by
  by_cases short : P.card ≤ 10
  · have cost := HeightFifteenShort.strong hp size short
    exact ⟨by omega,fun _ => cost⟩
  have small : 11 ≤ P.card := by omega
  have large : P.card ≤ 12 := by omega
  have lp := hp.ap.line
  by_cases grid : ∀ z ∈ X, (step P:ℤ) ∣ z-lo P
  · refine ⟨HeightFifteenThreeGrid.cheap hp lp size small large boardX grid,?_⟩
    intro safe
    have cost := HeightFifteenThreeGrid.far hp lp size small large grid safe
    omega
  let U := HeightFifteenThreeWire.residue X (step P) (lo P)
  have sub : P ⊆ U := fun _ h => mem_filter.mpr ⟨hp.sub h,lp.divides (lo_mem lp.ne) h⟩
  have low := card_le_card sub
  have high : U.card < X.card := by
    by_contra! rev
    have eq := eq_of_subset_of_card_le (show U ⊆ X from filter_subset ..) rev
    exact grid (fun z hz => (mem_filter.mp (show z ∈ U by rwa [eq])).2)
  by_cases four : U.card = 11
  · have same : P = U := eq_of_subset_of_card_le sub (by omega)
    have wire (z : ℤ) (hz : z ∈ X) (dv : (step P:ℤ) ∣ z-lo P) : z ∈ P := by
      have hit : z ∈ U := mem_filter.mpr ⟨hz,dv⟩
      rwa [same]
    have cost := HeightFifteenAlt.strong_bound hp size (by omega) wire
    exact ⟨by omega,fun _ => by omega⟩
  have cost := HeightFifteenThreeRates.bound (U := U) (r := 15-U.card)
    hp size large rfl (by omega) (by omega) (by omega)
  exact ⟨by omega,fun _ => by omega⟩

theorem fifteen {X P : Block} (hp : Longest X P) (size : X.card = 15)
    (more : P.card+3 ≤ X.card) (boardX : X ⊆ board 299) :
    123 ≤ (privateSet X).card ∧
      (¬ HeightSixteenLabels.Broad 11 X → 141 ≤ (privateSet X).card) := by
  obtain ⟨base,high⟩ := fifteen_strong hp size more boardX
  exact ⟨base,fun safe => (by decide : 141 ≤ 144).trans (high safe)⟩

end
end Conjectures.Erdos272.Middle.GramBridge
