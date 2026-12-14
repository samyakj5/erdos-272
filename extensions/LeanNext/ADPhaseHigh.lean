module

public import LeanNext.ADRange
public import LeanNext.ADMulti

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
At heights 28 through 31 on boards of size 129 and 130, interpolate
the two mixed rates before taking the cheaper step cost. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADPhaseHigh
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {n h : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

private def test (n h : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate 7 ((n-1)/d)) n
  ADSharpHigh.test n h (base+ADFinal.total (ADMulti.price n h 7) n) (n-(h-(39-h)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem checked : ∀ n ∈ Icc 129 130, ∀ h ∈ Icc 28 31, test n h = true := by
  decide +kernel

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 129 ≤ n) (hu : n ≤ 139) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_cases done : (StarEarly.active F c).Nonempty → ADRange.cutoff n ≤ W.card
  · exact ADRange.oriented w hr r hk (by omega) hu hm done
  push Not at done
  obtain ⟨act,short⟩ := done
  rw [ADRange.cutoff] at short
  have small : n ≤ 130 := by
    by_contra! h
    rw [ite_eq_left (show 131 ≤ n by omega)] at short
    omega
  rw [ite_eq_right (show ¬131 ≤ n by omega),ite_eq_left (show 128 ≤ n by omega)] at short
  have ok := checked n (mem_Icc.mpr ⟨hn,small⟩) W.card (mem_Icc.mpr ⟨hm,by omega⟩)
  simp only [test,ADFinal.total_eq] at ok
  have valid : ADMulti.Valid F c 7 := by
    refine .inr ⟨by decide,act,?_⟩
    intro hi
    have := (mem_Icc.mp (mem_filter.mp hi).1).2
    omega
  obtain ⟨B,ho,hq,reserve⟩ := ADRange.outside w (by omega) hu hm
  have bill : 100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ADMulti.expense n W.card 7 := by
    refine ADMultiCharge.aggregateAt (ADMulti.rate 7) w (by omega) (ADMulti.price n W.card 7)
      ho hq reserve (fun _ hd => ADMulti.slot w hr (by omega) (by omega) (by omega) valid B hd) ?_
    intro i hi
    rw [ADRange.no_tail w hu hm hi,mul_zero]
    exact Nat.zero_le _
  exact ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
    bill (ADHeight.cap w (by omega) (by omega)) (by omega) (ADSharpHigh.test_ok ok)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 129 ≤ n) (hu : n ≤ 139) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADPhaseHigh
