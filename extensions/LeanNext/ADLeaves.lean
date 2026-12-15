module

public import LeanNext.ADTerminal
public import LeanNext.ADSchedule
public import LeanNext.ADShortParity

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
Use the unblocked short-cell prices at steps four and five on the
exceptional leaves only. All other prices and the obstruction reserve
are unchanged. The argument checks the chart hypotheses separately
from the aggregate arithmetic and works in either orientation. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLeaves
open Finset WorstPoint ReserveGrid PairAggregate
open ADDepthCharge (Can)
open ADNarrow (Chart)
open ADParityChecks (white special four five)
open ADCommonPrice (Ready check)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n g k : ℕ} {c u : ℤ} {D H : Chart}

def cost (D H : Chart) := ADSchedule.amount D H 6540

structure Tables (D H : Chart) : Prop where
  medium : Ready D 49
  small : Ready H 32
  mediumOK : ∀ j, 46 ≤ j → j ≤ 49 → check D j = true
  smallOK : ∀ j, 9 ≤ j → j ≤ 32 → check H j = true
  specialOK : ∀ {h g k}, special h g k →
    ADShortParity.check H 23 h (white g k 4) (four h) = true ∧
    ADShortParity.check H 18 h (white g k 5) (five h) = true

theorem ordinary (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (hn : 94 ≤ n) (hu : n ≤ 99) (first : ADSchedule.First F n c 6540)
    (tables : Tables D H) (g : ℕ) (lo : 6 ≤ g) (hi : g ≤ 10) :
    Can F n c g (cost D H n W.card) := by
  intro B _ _
  exact ADSchedule.schedule w hr (by omega) hn hu lo hi first tables.medium tables.mediumOK
    tables.small tables.smallOK B

theorem improved (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (tables : Tables D H) (hi : g ≤ 10) (v : ADDepth.Valid F c g k)
    (s : special W.card g k) (eq : n = 94)
    (can : Can F n c g (cost D H n W.card)) :
    Can F n c g (ADTerminal.refineCost (cost D H n W.card) W.card) := by
  subst n
  intro B sub ho d act
  have range : B ⊆ Icc 2 g := by
    intro i h
    obtain ⟨lo,up,_⟩ := ADSeries.outside_obstruction (sub h)
    exact mem_Icc.mpr ⟨lo,up⟩
  have good (i : ℕ) : ADShortParity.Live B i (white g k i) := by
    intro j flag
    exact ADParityChecks.white_ok w (by omega) ho range v flag
  obtain ⟨atFour,atFive⟩ := tables.specialOK s
  by_cases a : d = 4
  · subst d
    rw [ADTerminal.refineCost,ite_eq_left rfl]
    exact ADShortParity.slotFront w hr hm B act tables.small (by decide) (good 4) atFour
  rw [ADTerminal.refineCost,ite_eq_right a]
  by_cases b : d = 5
  · subst d
    rw [ite_eq_left rfl]
    exact ADShortParity.slotFront w hr hm B act tables.small (by decide) (good 5) atFive
  rw [ite_eq_right b]
  exact can B sub ho d act

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 94 ≤ n) (hu : n ≤ 99) (hm : 6 ≤ W.card)
    (first : ADSchedule.First F n c 6540) (tables : Tables D H)
    (passed : ADTerminal.Passed (cost D H)) : F.card ≤ szabo n := by
  have can := ordinary w hr hm hn hu first tables
  refine ADTerminal.oriented w hr r hk hn hu hm can ?_ passed
  intro g k lo hi v s eq
  exact improved w hr hm tables hi v s eq (can g lo hi)

theorem bound {U : Chart} (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 94 ≤ n) (hu : n ≤ 99)
    (stepOne : Ready U 98) (fee : ADCommonPrice.flat U 98 6540 = true)
    (tables : Tables D H) (passed : ADTerminal.Passed (cost D H)) : F.card ≤ szabo n := by
  by_cases small : W.card ≤ 5
  · exact ADTerminal.low w r hk hn hu small
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w hr r hk hn hu (by omega)
      (ADSchedule.first_of_flat w hr stepOne (by omega) fee) tables passed
  have rev := UnequalCentre.reverse_witness w
  have size : 6 ≤ (reflected n W).card := by simpa using (show 6 ≤ W.card by omega)
  have done := oriented rev hr (UnequalCentre.reverse_second r n) (by simpa using hk)
    hn hu size (ADSchedule.first_of_flat rev hr stepOne (by omega) fee) tables passed
  rwa [reflect_card] at done

end
end Conjectures.Erdos272.Middle.ADLeaves
