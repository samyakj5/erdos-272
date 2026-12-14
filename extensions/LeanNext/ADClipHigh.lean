module

public import LeanNext.ADClip
public import LeanNext.ADReachMid
public import LeanNext.ADPhaseHigh

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Use the complete-interval exclusion together with the mixed charge
for steps three through six below the height cut of ADRange. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipHigh
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

private def test (n h : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate 7 ((n-1)/d)) n
  ADSharpHigh.test n h (base+ADFinal.total (ADReachMid.price n h 7) n) (n-(h-(34-h)))

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem low : ∀ n ∈ Icc 122 124, ∀ h ∈ Icc 28 36, test n h = true := by
  decide +kernel
private theorem high : ∀ n ∈ Icc 125 128, ∀ h ∈ Icc 28 36, test n h = true := by
  decide +kernel
end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 122 ≤ n) (hu : n ≤ 128) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_cases done : (StarEarly.active F c).Nonempty → ADRange.cutoff n ≤ W.card
  · exact ADRange.oriented w hr r hk (by omega) (by omega) hm done
  push Not at done
  obtain ⟨act,short⟩ := done
  have ht : W.card ∈ Icc 28 36 := by
    rw [mem_Icc]
    unfold ADRange.cutoff at short
    split_ifs at short <;> omega
  have ok : test n W.card = true := by
    by_cases small : n ≤ 124
    · exact low n (mem_Icc.mpr ⟨hn,small⟩) W.card ht
    exact high n (mem_Icc.mpr ⟨by omega,hu⟩) W.card ht
  simp only [test,ADFinal.total_eq] at ok
  have valid : ADMulti.Valid F c 7 := by
    refine .inr ⟨by decide,act,?_⟩
    intro hi
    have := (mem_Icc.mp (mem_filter.mp hi).1).2
    omega
  have tight : ADReachMid.Tight F n c :=
    fun B _ active hd => ADMixedTight.slot w hr (by omega) (by omega) (by omega) B active hd
  obtain ⟨B,ho,hq,reserve⟩ := ADRange.outside w (by omega) (by omega) hm
  have bill : 100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ADReachMid.expense n W.card 7 := by
    refine ADMultiCharge.aggregateAt (ADMulti.rate 7) w (by omega) (ADReachMid.price n W.card 7)
      ho hq reserve (fun _ hd =>
        ADReachMid.slot w hr (by omega) (by omega) (by omega) tight valid B hd) ?_
    intro i hi
    rw [ADRange.no_tail w (by omega) hm hi,mul_zero]
    exact Nat.zero_le _
  have upper := (mem_Icc.mp ht).2
  exact ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
    bill (ADClip.cap w (by omega) (by omega)) (by omega) (ADSharpHigh.test_ok ok)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 122 ≤ n) (hu : n ≤ 139) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_cases large : 129 ≤ n
  · exact ADPhaseHigh.bound w r hk large hu hm
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn (by omega) hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn (by omega) (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADClipHigh
