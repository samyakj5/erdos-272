module

public import LeanNext.SmallBridgeBlock

/-! Charge a mixed window or the full visitor count at steps seven
to ten. All pure grids retain their previous price. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeExtend
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open LargeHeightAnySharp (throughRate)
open SmallBridgeFirst (Charge)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n d : ℕ} {W : Block} {c : ℤ} {B : Finset ℕ}

def extra (n h : ℕ) (flag : Bool) (d : ℕ) :=
  if d ≤ 6 then LargeHeightAnySharp.extra n h flag d
  else if d ≤ 10 then min (ADMixedTwo.cost ((n-1)/d)) (115*StarEarly.fee n h d)
  else 115*StarEarly.fee n h d

def amount (n h : ℕ) (flag : Bool) :=
  ADFinal.total (fun d => throughRate flag ((n-1)/d)) n + ADFinal.total (extra n h flag) 19

def outlay (n h : ℕ) := max (amount n h false) (amount n h true)

def Plus (rate : ℕ → ℕ) (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ activeSet F c then countAt F c d else 0) +
      100*(PairCells.assigned F c B d R).card + (if d = 1 then 5*(ordinary F).card else 0) ≤
      100*R.card + rate ((n-1)/d) + a + (if d = 1 then 36000 else 0)

set_option maxHeartbeats 1200000 in
theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) (B : Finset ℕ) (hd : 0 < d) {flag : Bool}
    (mark : flag = true ↔ (StarEarly.active F c).Nonempty) :
    Plus (throughRate flag) F n c B d
      (if d ∈ activeSet F c then extra n W.card flag d else 0) := by
  have old := SmallBridgeFirst.slot w hr hn hu hm hh B hd mark
  by_cases sm : d ≤ 6
  · have eq : d ∈ activeSet F c ↔ d ∈ StarEarly.active F c := by
      simp only [activeSet,StarEarly.active,mem_filter,mem_Icc,sm,
        show d ≤ 10 by omega]
    simpa only [Plus,SmallBridgeFirst.Plus,eq,extra,ite_eq_left sm] using old
  have no : d ∉ StarEarly.active F c := fun h => sm (mem_Icc.mp (mem_filter.mp h).1).2
  have ne : d ≠ 1 := by omega
  obtain ⟨R,sub,label,pay⟩ := old
  simp only [ite_eq_right no,ite_eq_right ne] at pay
  by_cases act : d ∈ activeSet F c
  case neg =>
    refine ⟨R,sub,label,?_⟩
    simp only [ite_eq_right act,ite_eq_right ne]
    exact pay
  obtain ⟨range,ha,hv⟩ := mem_filter.mp act
  have ten := (mem_Icc.mp range).2
  rw [ite_eq_left act,extra,ite_eq_right sm,ite_eq_left ten]
  rcases le_total (115*StarEarly.fee n W.card d) (ADMixedTwo.cost ((n-1)/d)) with le|le
  · rw [min_eq_right le]
    refine ⟨R,sub,label,?_⟩
    simp only [ite_eq_left act,ite_eq_right ne]
    have le' := StarEarly.visit_fee w (by omega) hd
    omega
  rw [min_eq_left le]
  have width : (n-1)/d ≤ 69 := by
    have := (Nat.div_lt_iff_lt_mul hd).mpr (by omega : n-1 < 70*d)
    omega
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    PairWindow.aligned_window w.good w.inside w.point hd ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd ha window l r
  have hp := price.trans (ADMixedTwo.corrected_bound feasible (by omega) (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt,ite_eq_right ne,ite_eq_right ne]
  unfold PairWindow.contribution PairCells.rowsAt at hp
  omega

private theorem tails {P : ℕ → ℕ} (hn : 100 ≤ n)
    (tail : ∀ i, 10 < i → 115*countAt F c i ≤ P i) :
    115*(∑ d ∈ Icc 1 n, countAt F c d) + (∑ d ∈ activeSet F c, P d) ≤
      115*earlyCount F c + ∑ d ∈ Icc 1 n, P d := by
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ activeSet F c then P d else 0) ≤
        115*(if d ≤ 10 then countAt F c d else 0) + P d := by
    by_cases h : d ≤ 10
    · rw [ite_eq_left h]
      split <;> omega
    have inactive : d ∉ activeSet F c := fun ha => h (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right h]
    have := tail d (by omega)
    omega
  have incl : activeSet F c ⊆ Icc 1 n := by
    intro i hi
    have := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr (by omega)
  have six : (Icc 1 n).filter (fun i => i ≤ 10) = Icc 1 10 := by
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
    (reserve : 115*(∑ i ∈ outsideSet F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (pick : ∀ d : ℕ, 0 < d →
      Plus rate F n c B d (if d ∈ activeSet F c then P d else 0))
    (tail : ∀ i, 10 < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card + 5*(ordinary F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, rate ((n-1)/i)) + ∑ i ∈ Icc 1 n, P i) + 36000 := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ activeSet F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card + (if d = 1 then 5*(ordinary F).card else 0) ≤
        100*R.card + rate ((n-1)/d) + (if d ∈ activeSet F c then P d else 0) + (if d = 1 then 36000 else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := pick d (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := active_live w hn ho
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
  have split := split_early F c
  unfold countAt at sums later split reserve
  omega


theorem oriented (w : Witness F n c W) (hr : Right F c)
    (hn : 220 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (hh : W.card ≤ 27) :
    Charge F n c (outlay n W.card) := by
  obtain ⟨B,ho,hq,reserve⟩ := reserve_outside w hn hu hm
  let flag := decide (StarEarly.active F c).Nonempty
  have mark : flag = true ↔ (StarEarly.active F c).Nonempty := by simp [flag]
  have cost := aggregateAt (throughRate flag) w (by omega) (extra n W.card flag)
    ho hq reserve (fun _ hd => slot w hr hn hu hm hh B hd mark) (by
      intro i hi
      simp only [extra,ite_eq_right (show ¬ i ≤ 6 by omega),ite_eq_right (show ¬ i ≤ 10 by omega)]
      exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega)))
  have close : ∑ d ∈ Icc 1 19, extra n W.card flag d =
      ∑ d ∈ Icc 1 n, extra n W.card flag d := by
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
    simp only [extra,ite_eq_right (show ¬ i ≤ 6 by omega),ite_eq_right (show ¬ i ≤ 10 by omega),StarEarly.fee,capacity,
      ite_eq_left (show (n-1)/i+1 < W.card by omega),Nat.zero_div,Nat.mul_zero]
  have total : amount n W.card flag ≤ outlay n W.card := by
    unfold outlay
    cases flag
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [amount,ADFinal.total_eq,ADFinal.total_eq,close] at total
  exact cost.trans (Nat.add_le_add_right (Nat.add_le_add_left total _) _)

theorem estimate (w : Witness F n c W) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) : Charge F n c (outlay n W.card) := by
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
end Conjectures.Erdos272.Middle.SmallBridgeExtend
