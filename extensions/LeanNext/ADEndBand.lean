module

public import LeanNext.ADSpan
public import LeanNext.ADExtended
public import LeanNext.ADSeventh
public import LeanNext.ADNarrowBound

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
An aligned visitor at step seven forces all short through progressions
to reach a positive multiple of seven. In its absence use the longer
obstruction reserve with its full excess. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADEndBand
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n a b : ℕ} {c u : ℤ}

def direct (n h a b : ℕ) : Prop :=
  ADPin.test n h a b = true ∨ ADWidth.test n h h a b = true

instance (n h a b : ℕ) : Decidable (direct n h a b) := by unfold direct; infer_instance

theorem from_direct (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hm : 5 ≤ W.card) (room : 2*W.card+6 ≤ n)
    (ha : ADSeries.Occupied F c a) (hb : ADSeries.Occupied F c b)
    (pass : direct n W.card a b) : F.card ≤ szabo n := by
  rcases pass with pin|width
  · exact ADExtended.pin w hr r hk hm room ha hb pin
  exact ADExtended.width w hr r hk hn hm ha hb (by omega : 3 ≤ W.card) le_rfl width

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem rows : ∀ n ∈ Icc 104 107, ∀ h ∈ Icc 7 9, direct n h 7 7 :=
  by decide +kernel

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 104 ≤ n) (hu : n ≤ 107) : F.card ≤ szabo n := by
  by_cases low : W.card ≤ 6
  · apply ADLowerDirect.bound w r hk (by omega) (by omega)
    rwa [ADLowerDirect.cutoff,ite_eq_right (show ¬116 ≤ n by omega),ite_eq_left (show 104 ≤ n by omega)]
  by_cases tiny : W.card ≤ 9
  · by_cases occ : ADSeries.Occupied F c 7
    · exact from_direct w hr r hk (by omega) (by omega) (by omega) occ occ
        (rows n (mem_Icc.mpr ⟨hn,hu⟩) W.card (mem_Icc.mpr ⟨by omega,tiny⟩))
    refine ADSeventh.oriented w hr r hk hn hu (by omega) tiny ?_
    intro d hd
    have := mem_Icc.mp hd
    rwa [show d = 7 by omega]
  by_cases mid : W.card ≤ 27
  · by_cases upper : 107 ≤ n
    · exact ADResidualBound.oriented w hr r hk upper (by omega) (by omega) mid
    exact ADNarrowBound.oriented w hr r hk (by omega) (by omega) (by omega) mid
  exact ADMaxHigh.oriented w hr r hk (by omega) (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 104 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases high : 108 ≤ n
  · exact ADSpan.bound w r hk high hu
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn (by omega)
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn (by omega)
  rwa [reflect_card] at rev

theorem triples (hn : 104 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADEndBand
