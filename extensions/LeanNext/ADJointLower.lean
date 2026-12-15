module

public import LeanNext.ADJointShift
public import LeanNext.ADJointRates
public import LeanNext.ADJointCrossLow
public import LeanNext.ADJointApply
public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma lem:pairs-graph.
Split according to the longest step-one visitor. A short visitor family
earns the correction at both corners. A long visitor reduces the first
cross class, allowing the same reduction of the effective charge. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointLower
open Finset WorstPoint ReserveGrid
open CoverGraph (Price avoidRows)
open ADJointRates (span fee charge)
open ADLowerCosts (price)
open ADCommonData (chart98 chart49)
open ADJointData (amount)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h p t : ℕ} {c u : ℤ}

def row (n h : ℕ) :=
  ADJointShift.row amount (charge h) n h (price n h)

def band (n low len : ℕ) := scan (fun j => row n (low+j)) len

theorem band_ok {low len : ℕ} (ok : band n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row n h = true :=
  scan_block (f := row n) ok hl hu

theorem first_le (step : ADSchedule.First F n c p) (ht : p ≤ t) : ADSchedule.First F n c t := by
  intro B act
  obtain ⟨R,board,edges,h⟩ := step B act
  exact ⟨R,board,edges,by omega⟩

set_option maxHeartbeats 1300000 in
theorem choice (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 85 ≤ n) (hu : n ≤ 89) (hm : 6 ≤ W.card)
    (cap : Price ((board n).erase c) (avoidRows F c) (price n W.card))
    (enough : 2 ≤ price n W.card) (one : ADCommonPrice.Ready chart98 98) :
    ∃ t, ADSchedule.First F n c t ∧
      ADJointShift.Shift F c n W.card (price n W.card) (charge W.card) t := by
  have broad := ADJointFirst.first w hr hm (by omega) one
  by_cases tall : 25 < W.card
  · rw [ADJointRates.upper tall]
    exact ⟨6340,broad,le_rfl,.inl rfl⟩
  have conditions := ADJointRates.holds (by omega : 80 ≤ n) hu hm (by omega) (.inl hn)
  unfold ADJointRates.conditions at conditions
  obtain ⟨lo,hi,cut,lower,upper,middle,last,root⟩ := conditions
  let L := W.card+span W.card
  by_cases short : ∀ S ∈ visitors F c 1, S.card ≤ L
  · have ok := ADJointRates.checked lo hi
    have step := ADJointLimit.first w hr one (by omega) ok (by unfold L; omega : W.card ≤ L)
      le_rfl short
    exact ⟨_,first_le step lower,le_rfl,.inl rfl⟩
  push Not at short
  obtain ⟨I,hi',long⟩ := short
  have hit := ADJointCrossLow.cross w r hk (by omega) (by omega) hu cap enough hi' long cut
  simp only [UnequalHigh.pair_eq] at root
  refine ⟨6340,broad,upper,.inr ⟨?_,root⟩⟩
  unfold L at hit
  omega

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 85 ≤ n) (hu : n ≤ 89) (hm : 6 ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49)
    (ok : ADJointScan.Valid chart49 amount)
    (test : W.card ≤ 1+n/2 → row n W.card = true) : F.card ≤ szabo n := by
  by_contra! big
  have top := HeightConclusion.height w big
  have cap := ADLowerCosts.price_ok w (by omega) hm
  have enough : 2 ≤ price n W.card := by unfold price; split_ifs <;> omega
  obtain ⟨t,step,save⟩ := choice w hr r hk hn hu hm cap enough one
  have sched := ADJointTree.can w hr hm (by omega) step mid ok
  exact big.not_ge (ADJointShift.of_row w hr r hk (by omega) (by omega) (by omega)
    cap enough sched save (test top))

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 85 ≤ n) (hu : n ≤ 89)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49)
    (ok : ADJointScan.Valid chart49 amount)
    (rows : ∀ {h}, 6 ≤ h → h ≤ 1+n/2 → row n h = true) : F.card ≤ szabo n := by
  by_cases low : W.card ≤ 5
  · exact ADJointApply.small w r hk (by omega) (by omega) low
  have hm : 6 ≤ W.card := by omega
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w hr r hk hn hu hm one mid ok (rows hm)
  have rev := UnequalCentre.reverse_witness w
  have size : 6 ≤ (reflected n W).card := by simpa using hm
  have done := oriented rev hr (UnequalCentre.reverse_second r n) (by simpa using hk)
    hn hu size one mid ok (rows size)
  rwa [reflect_card] at done

end
end Conjectures.Erdos272.Middle.ADJointLower
