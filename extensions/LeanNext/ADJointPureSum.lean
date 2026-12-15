module

public import LeanNext.ADJointPure
public import LeanNext.ADDepthCharge

/-!
On an empty mixed-step mask, sum the pure rates over all steps. The
surcharge is paid at most once for each regular triple through the
centre. The graph estimate can then bound the regular and crooked
triples together.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointPureSum
open Finset WorstPoint ReserveGrid StarNegative
open ADSeries (outside)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n g z : ℕ} {c : ℤ}

def total (n : ℕ) := ADFinal.total (fun d => ADJointPure.fee ((n-1)/d)) n

theorem tiny_sum (F : Family) (n : ℕ) (c : ℤ) :
    (∑ d ∈ Icc 1 n, ADJointPure.tiny F c d) ≤ (smallProgressions F 4).card := by
  unfold ADJointPure.tiny
  apply count_disjoint (fun d => (roots F c d).filter fun S => S.card = 3)
  · intro d _ S hs
    obtain ⟨hr,sz⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨(mem_byStep.mp (roots_sub _ _ _ hr)).1,by omega⟩
  intro d _ e _ S hd he
  have ld := (mem_byStep.mp (roots_sub _ _ _ (mem_filter.mp hd).1)).2
  have le := (mem_byStep.mp (roots_sub _ _ _ (mem_filter.mp he).1)).2
  exact ld.symm.trans le

theorem charge (w : Witness F n c W) (hu : n ≤ 87) (hm : 3 ≤ W.card)
    (room : g ≤ n) (v : ADDepth.Valid F c g 0)
    (ok : ADSeries.fits n g z (ADDepthCharge.pay n W.card 0))
    (late : ∀ d, g < d → d ≤ n → StarEarly.fee n W.card d = 0) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + (total n + 15*(smallProgressions F 4).card + 5*z) := by
  have off (d : ℕ) : d ∉ ADFront.mixed F c g := by
    intro hd
    have impossible : 0 < (0:ℕ) := v.1.mpr ⟨d,hd⟩
    exact lt_irrefl _ impossible
  have cap : ∀ d ∈ outside F c g, countAt F c d ≤ ADDepthCharge.pay n W.card 0 d := by
    intro d hd
    have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
    have no : ¬ ADDepth.flagged 0 d := fun h => lt_irrefl _ h.1
    rw [ADDepthCharge.pay,ite_eq_right no]
    exact StarEarly.visit_fee w hm pos
  obtain ⟨B,_,ho,hq,reserve⟩ := ADDepthCharge.scaled w cap ok
  have tail (d : ℕ) (hd : g < d) : 115*countAt F c d ≤ 0 := by
    have fee : StarEarly.fee n W.card d = 0 := by
      by_cases inside : d ≤ n
      · exact late d hd inside
      rw [StarEarly.fee,Nat.div_eq_of_lt (by omega : n-1 < d),capacity,
        ite_eq_left (by omega : 0+1 < W.card)]
    have := StarEarly.visit_fee w hm (by omega : 0 < d)
    omega
  have bill := ADFront.aggregateIndexed
    (fun d k => ADJointPure.fee k + 15*ADJointPure.tiny F c d)
    w room (fun _ => 0) ho hq reserve
    (fun d hd => by
      rw [ite_eq_right (off d)]
      exact ADJointPure.slot w hu B hd (off d)) tail
  simp only [sum_add_distrib,← mul_sum,sum_const_zero,add_zero] at bill
  rw [total,ADFinal.total_eq]
  have := tiny_sum F n c
  omega

end
end Conjectures.Erdos272.Middle.ADJointPureSum
