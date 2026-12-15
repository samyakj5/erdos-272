module

public import LeanNext.SmallBridgeFirst

/-! Aggregate the stronger first-step charge once across all
unblocked grids, then remove the orientation assumption. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeFirst
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open LargeHeightAnySharp (throughRate)
open SmallBridgeReserve (amount)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n d : ℕ} {W : Block} {c : ℤ} {B : Finset ℕ}

private theorem tails {P : ℕ → ℕ} (hn : 100 ≤ n)
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    115*(∑ d ∈ Icc 1 n, countAt F c d) + (∑ d ∈ StarEarly.active F c, P d) ≤
      115*early F c + ∑ d ∈ Icc 1 n, P d := by
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ StarEarly.active F c then P d else 0) ≤
        115*(if d ≤ 6 then countAt F c d else 0) + P d := by
    by_cases h : d ≤ 6
    · rw [ite_eq_left h]
      split <;> omega
    have inactive : d ∉ StarEarly.active F c := fun ha => h (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right h]
    have := tail d (by omega)
    omega
  have incl : StarEarly.active F c ⊆ Icc 1 n := by
    intro i hi
    have := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr (by omega)
  have six : (Icc 1 n).filter (fun i => i ≤ 6) = Icc 1 6 := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have sum := sum_le_sum all
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl,← sum_filter,six] at sum
  exact sum

set_option maxHeartbeats 1600000 in
theorem aggregateAt (rate : ℕ → ℕ) (w : Witness F n c W) (hn : 100 ≤ n) (P : ℕ → ℕ)
    (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (pick : ∀ d : ℕ, 0 < d →
      Plus rate F n c B d (if d ∈ StarEarly.active F c then P d else 0))
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card + 5*(ordinary F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, rate ((n-1)/i)) + ∑ i ∈ Icc 1 n, P i) + 36000 := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card + (if d = 1 then 5*(ordinary F).card else 0) ≤
        100*R.card + rate ((n-1)/d) + (if d ∈ StarEarly.active F c then P d else 0) + (if d = 1 then 36000 else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := pick d (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := StarEarly.active_live w hn ho
  have sums := sum_le_sum (s := live n B) fun i hi => (h i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at sums
  rw [ADLowCharge.selected_sum sub (countAt F c),ADLowCharge.selected_sum sub P] at sums
  have first : 1 ∈ live n B := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,?_⟩
    rintro ⟨k,hk,hd⟩
    obtain ⟨S,_,_,bad⟩ := ho k hk
    rw [Nat.eq_one_of_dvd_one hd,Nat.cast_one] at bad
    exact bad (one_dvd _)
  simp only [sum_ite_eq',ite_eq_left first] at sums
  have roots_eq : (∑ i ∈ live n B, (roots F c i).card) = ∑ i ∈ Icc 1 n, (roots F c i).card := by
    apply sum_subset (filter_subset ..)
    intro i hi absent
    have block : Blocked B i := by
      by_contra hbad
      exact absent (mem_filter.mpr ⟨hi,hbad⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho block ht).2 hc
  rw [roots_eq] at sums
  have pure : (∑ i ∈ live n B, rate ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, rate ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [hq,source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have later := tails hn tail
  have split := StarEarly.split_early F c
  unfold countAt at sums later split reserve
  omega


def Charge (F : Family) (n : ℕ) (c : ℤ) (E : ℕ) : Prop :=
  100*(crooked (through F c)).card + 115*(regular F).card + 5*(ordinary F).card ≤
    100*(n-1).choose 2 + E + 36000

theorem oriented (w : Witness F n c W) (hr : Right F c)
    (hn : 220 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (hh : W.card ≤ 27) :
    Charge F n c (SmallBridgeReserve.expense n W.card) := by
  obtain ⟨B,ho,hq,reserve⟩ := SmallBridgeZones.reserve_outside w hn hu hm
  let flag := decide (StarEarly.active F c).Nonempty
  have mark : flag = true ↔ (StarEarly.active F c).Nonempty := by simp [flag]
  have cost := aggregateAt (throughRate flag) w (by omega) (LargeHeightAnySharp.extra n W.card flag)
    ho hq reserve (fun _ hd => slot w hr hn hu hm hh B hd mark) (by
      intro i hi
      simp only [LargeHeightAnySharp.extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
      exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega)))
  have close : ∑ d ∈ Icc 1 19, LargeHeightAnySharp.extra n W.card flag d =
      ∑ d ∈ Icc 1 n, LargeHeightAnySharp.extra n W.card flag d := by
    apply sum_subset
    · intro i hi
      have := mem_Icc.mp hi
      exact mem_Icc.mpr (by omega)
    intro i hi absent
    have low := (mem_Icc.mp hi).1
    have big : 19 < i := by
      by_contra! bad
      exact absent (mem_Icc.mpr ⟨low,bad⟩)
    have width : (n-1)/i < 15 :=
      (Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega)
    simp only [LargeHeightAnySharp.extra,ite_eq_right (show ¬ i ≤ 6 by omega),StarEarly.fee,capacity,
      ite_eq_left (show (n-1)/i+1 < W.card by omega),Nat.zero_div,Nat.mul_zero]
  have total : amount n W.card flag ≤ SmallBridgeReserve.expense n W.card := by
    unfold SmallBridgeReserve.expense
    cases flag
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [amount,ADFinal.total_eq,ADFinal.total_eq,close] at total
  exact cost.trans (Nat.add_le_add_right (Nat.add_le_add_left total _) _)

theorem estimate (w : Witness F n c W) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) : Charge F n c (SmallBridgeReserve.expense n W.card) := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w hr hn hu hm hh
  have cost := oriented (UnequalCentre.reverse_witness w) hr hn hu (by simpa using hm) (by simpa using hh)
  have rev (S : Block) : AP (reflected n S) ↔ AP S := by
    refine ⟨fun a => ?_,fun a => (a.line.reverse n).ap⟩
    simpa using (a.line.reverse n).ap
  have rr : regular (reflect n F) = reflect n (regular F) := by
    ext S
    simp only [mem_regular,mem_reflect,reflected_card,rev]
  have rc : crooked (through (reflect n F) (mirror n c)) =
      reflect n (crooked (through F c)) := by
    ext S
    simp only [mem_crooked,mem_through,mem_reflect,mem_reflected,rev]
  have one : ordinary (reflect n F) = reflect n (ordinary F) := by
    ext S
    simp only [ordinary,mem_byStep,mem_reflect,mem_regular,reflected_card,rev]
    constructor
    · rintro ⟨⟨a,b,t⟩,step⟩
      refine ⟨⟨a,b,t⟩,?_⟩
      have hs := (b.line.reverse n).step_eq (by rw [reflected_card]; omega)
      exact hs.trans step
    rintro ⟨⟨a,b,t⟩,step⟩
    have hs := (b.line.reverse n).step_eq (by rw [reflected_card]; omega)
    exact ⟨⟨a,b,t⟩,hs.symm.trans step⟩
  unfold Charge at cost
  rw [rc,rr,one,reflect_card,reflect_card,reflect_card,reflected_card] at cost
  exact cost

end
end Conjectures.Erdos272.Middle.SmallBridgeFirst
