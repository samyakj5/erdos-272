module

public import LeanNext.ADOuter
public import LeanNext.ADWidth

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
At height eight, a full set of active steps forces short progressions
to meet a distant point of the grid. Otherwise use the two actual
obstruction moduli and the price discount from three missing steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowEight
open Finset WorstPoint ReserveGrid
open ADSmall (reduced expense)
open ADWidth (test from_test)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n k : ℕ} {c u : ℤ}

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 139)
    (hm : 8 ≤ W.card) (v : ADMulti.Valid F c k)
    (a : 5 ∉ StarEarly.active F c) (b : 6 ∉ StarEarly.active F c) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADOuter.outside w hn hu hm
  refine ADMultiCharge.aggregateAt (ADMulti.rate k) w (by omega) (reduced n W.card k)
    ho hq reserve ?_ ?_
  · intro i hi
    have p := ADMulti.slot w hr (by omega) (by omega) (by omega) v B hi
    by_cases h : i ∈ StarEarly.active F c
    · have ne : ¬(i = 5 ∨ i = 6) := by
        rintro (rfl|rfl)
        · exact a h
        exact b h
      rwa [reduced,ite_eq_right ne]
    rw [ite_eq_right h] at p ⊢
    exact p
  intro i hi
  rw [reduced,ite_eq_right (by omega : ¬(i=5 ∨ i=6)),
    ADMulti.price,ite_eq_right (by omega : ¬i≤6)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

private def check (n k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate k ((n-1)/d)) n
  ADSharpHigh.test n 8 (base + ADFinal.total (reduced n 8 k) n) (n-4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem checked : ∀ i ∈ range 4, check (124+i) 0 = true ∧ check (124+i) 3 = true ∧
    check (124+i) 4 = true := by decide +kernel

theorem no_three_or_four (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 127) (hm : W.card = 8)
    (a : 5 ∉ StarEarly.active F c) (b : 6 ∉ StarEarly.active F c)
    (miss : 3 ∉ StarEarly.active F c ∨ 4 ∉ StarEarly.active F c) :
    F.card ≤ szabo n := by
  have pass := checked (n-124) (mem_range.mpr (by omega))
  rw [show 124+(n-124) = n by omega] at pass
  have close {i : ℕ} (val : ADMulti.Valid F c i) (ok : check n i = true) :
      F.card ≤ szabo n := by
    have cost := charge w hr (by omega) (by omega) (by omega) val a b
    rw [hm] at cost
    simp only [check,ADFinal.total_eq] at ok
    refine ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
      cost (CoreDivisors.price_lt w (by omega)) (by omega) ?_
    rw [hm]
    exact ADSharpHigh.test_ok ok
  by_cases active : (StarEarly.active F c).Nonempty
  case neg => exact close (.inl ⟨rfl,active⟩) pass.1
  rcases miss with h|h
  · exact close (.inr ⟨by decide,active,h⟩) pass.2.1
  exact close (.inr ⟨by decide,active,h⟩) pass.2.2

private def row (n : ℕ) : Bool :=
  test n 8 8 5 5 && (test n 8 8 6 6 && test n 8 8 3 4)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem direct : ∀ i ∈ range 4, row (124+i) = true := by decide +kernel

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 127) (hm : W.card = 8) :
    F.card ≤ szabo n := by
  have pass := direct (n-124) (mem_range.mpr (by omega))
  rw [show 124+(n-124)=n by omega] at pass
  simp only [row,Bool.and_eq_true] at pass
  have use_pair {i j : ℕ} (hi : i ∈ StarEarly.active F c) (hj : j ∈ StarEarly.active F c)
      (test_ok : test n 8 8 i j = true) : F.card ≤ szabo n := by
    apply from_test (k := 8) w hr r hk (by omega) (by omega) hi hj (by decide) (by omega)
    rwa [hm]
  by_cases five : 5 ∈ StarEarly.active F c
  · exact use_pair five five pass.1
  by_cases six : 6 ∈ StarEarly.active F c
  · exact use_pair six six pass.2.1
  by_cases three : 3 ∈ StarEarly.active F c
  case neg => exact no_three_or_four w hr r hk hn hu hm five six (.inl three)
  by_cases four : 4 ∈ StarEarly.active F c
  · exact use_pair three four pass.2.2
  exact no_three_or_four w hr r hk hn hu hm five six (.inr four)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 139) (hm : W.card = 8) :
    F.card ≤ szabo n := by
  by_cases large : 128 ≤ n
  · exact ADWidth.eight w r hk large hu hm
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn (by omega) hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn (by omega) (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADLowEight
