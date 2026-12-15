module

public import LeanNext.ADSeries
public import LeanNext.ADBottom

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
Remove later steps from the visitor sum only when covered by the
extended obstruction reserve. Retain its excess in all three graph
comparisons, including when the first two obstructions overlap. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSeventh
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADSeries (Vacant)
open ADReachNext (Valid rate)
open ADResidualBound (Schedule)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k d g z : ℕ} {c u : ℤ} {W Y : Block} {C pay : ℕ → ℕ}

def fee (C : ℕ → ℕ) (n h k g d : ℕ) :=
  if 6 < d ∧ d ≤ g then 0 else ADResidualBound.extra C n h k d

def expense (C : ℕ → ℕ) (n h k g z : ℕ) :=
  (∑ i ∈ Icc 1 n, rate k i ((n-1)/i)) + (∑ i ∈ Icc 1 n, fee C n h k g i) + 5*z

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 299) (hm : 6 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k)
    (hg : 6 ≤ g) (room : g ≤ n) (vacant : Vacant F c g)
    (cap : ∀ d ∈ ADSeries.outside F c g, countAt F c d ≤ pay d)
    (test : ADSeries.fits n g z pay) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense C n W.card k g z := by
  obtain ⟨B,ho,hq,reserve⟩ := ADSeries.scaled w cap test
  refine ADSeries.aggregateIndexed (rate k) w hn hg room vacant (fee C n W.card k g)
    ho hq reserve ?_ ?_
  · intro i hi
    have pick := ADBottom.slot w hr hu hm schedule v B hi
    by_cases act : i ∈ StarEarly.active F c
    · have six := (mem_Icc.mp (mem_filter.mp act).1).2
      rwa [fee,ite_eq_right (show ¬(6 < i ∧ i ≤ g) by omega)]
    rw [ite_eq_right act] at pick ⊢
    exact pick
  intro i hi
  simp only [fee,ite_eq_right (show ¬(6 < i ∧ i ≤ g) by omega),
    ADResidualBound.extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def test (C : ℕ → ℕ) (n h k g z : ℕ) : Bool :=
  let base := ADFinal.total (fun i => rate k i ((n-1)/i)) n
  ADSharpHigh.test n h (base + ADFinal.total (fee C n h k g) n + 5*z)
    (n-ADReachSmall.saving h)

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 6 ≤ W.card)
    (size : W.card ≤ n-2) (schedule : Schedule F n c C) (v : Valid F c k)
    (hg : 6 ≤ g) (room : g ≤ n) (vacant : Vacant F c g)
    (cap : ∀ d ∈ ADSeries.outside F c g, countAt F c d ≤ pay d)
    (reserve : ADSeries.fits n g z pay) (ok : test C n W.card k g z = true) :
    F.card ≤ szabo n := by
  simp only [test,ADFinal.total_eq] at ok
  refine ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn (by omega) hm schedule v hg room vacant cap reserve)
    (ADReachSmall.clipped w (by omega) (by omega)) ?_ (ADSharpHigh.test_ok ok)
  unfold ADReachSmall.saving ADSharp.saving
  omega

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem rows : ∀ n ∈ Icc 104 107, ADSeries.fits n 7 225 (StarEarly.fee n 7) :=
  by decide +kernel

private theorem paid : ∀ n ∈ Icc 104 107, ∀ h ∈ Icc 7 9, ∀ k ∈ range 9,
    test (ADBottom.cap n h) n h k 7 225 = true ∨ ADBottom.entry n h k :=
  by decide +kernel

end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 104 ≤ n) (hu : n ≤ 107)
    (hm : 7 ≤ W.card) (top : W.card ≤ 9) (vacant : Vacant F c 7) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  have rangeN := mem_Icc.mpr ⟨hn,hu⟩
  rcases paid n rangeN W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi) with pass|easy
  · exact from_test w hr r hk (by omega) (by omega) (by omega) (by omega)
      (ADBottom.mixed w hr (by omega) (by omega) (by omega)) v (by decide) (by omega) vacant
      (fun _ hd => ADSmall.visit_price w hm (by decide) (mem_Icc.mp (mem_filter.mp hd).1).1)
      (rows n rangeN) pass
  exact ADBottom.from_entry w hr r hk (by omega) (by omega) (by omega) (by omega) v easy

end
end Conjectures.Erdos272.Middle.ADSeventh
