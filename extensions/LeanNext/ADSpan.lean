module

public import LeanNext.ADBase
public import LeanNext.ADMaxHigh
public import LeanNext.ADBottom
public import LeanNext.ADPinAt

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
At height seven on 109 points the remaining pattern is resolved by
step three. Its presence allows a common-pivot count against step four.
Otherwise, remove the unused mixed price before the comparison. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSpan
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n i : ℕ} {c u : ℤ}

def skip (n h i d : ℕ) := if d = i then 0 else ADBottom.cap n h d

theorem omit_step (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 113)
    (hm : 6 ≤ W.card) (miss : i ∉ StarEarly.active F c) :
    ADMarker.Mixed F n c (skip n W.card i) := by
  intro B d act
  have ne : d ≠ i := fun e => miss (e ▸ act)
  rw [skip,ite_eq_right ne]
  exact ADBottom.mixed w hr hn hu hm B d act

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

private theorem paid : ADMarker.test 109 7 4 4 (skip 109 7 3) (109-4) = true :=
  by decide +kernel

private theorem common : ADPinAt.testWidth 109 7 3 4 24 = true := by decide +kernel

end

theorem seven (w : Witness F 109 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : W.card = 7) : F.card ≤ szabo 109 := by
  by_contra! big
  obtain ⟨four,five,six⟩ := ADBottom.split_seven w hr r hk hm big
  by_cases three : 3 ∈ StarEarly.active F c
  · exact big.not_ge (ADPinAt.from_width (span := 24) w hr r hk (by omega) (by omega)
      three four (by rw [hm]; exact common))
  have bound : ∀ d ∈ StarEarly.active F c, d ≤ 4 := by
    intro d hd
    have top := (mem_Icc.mp (mem_filter.mp hd).1).2
    have not5 : d ≠ 5 := fun e => five (e ▸ hd)
    have not6 : d ≠ 6 := fun e => six (e ▸ hd)
    omega
  exact big.not_ge (ADMarker.from_test w hr r hk (by decide) (by decide) (by omega)
    (.inr four) bound (omit_step w hr (by decide) (by decide) (by omega) three)
    (CoreDivisors.price_lt w (by omega)) (by decide) (by rw [hm]; exact paid))

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 108 ≤ n) (hu : n ≤ 113) : F.card ≤ szabo n := by
  by_cases low : W.card ≤ 6
  · apply ADLowerDirect.bound w r hk (by omega) (by omega)
    rwa [ADLowerDirect.cutoff,ite_eq_right (show ¬116 ≤ n by omega),ite_eq_left (show 104 ≤ n by omega)]
  by_cases tiny : W.card ≤ 9
  · by_cases exc : n = 109 ∧ W.card = 7
    · obtain ⟨rfl,hm⟩ := exc
      exact seven w hr r hk hm
    exact ADBottom.oriented w hr r hk hn hu (by omega) tiny (by omega)
  by_cases mid : W.card ≤ 27
  · exact ADResidualBound.oriented w hr r hk (by omega) hu (by omega) mid
  exact ADMaxHigh.oriented w hr r hk (by omega) hu (by omega)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 108 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases high : 114 ≤ n
  · exact ADBase.bound w r hk high hu
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn (by omega)
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn (by omega)
  rwa [reflect_card] at rev

theorem triples (hn : 108 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADSpan
