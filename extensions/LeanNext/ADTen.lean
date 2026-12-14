module

public import LeanNext.ADMidConclusion

/-!
Proposition prop:pairs-long, paper/tex/pairs.tex, the graph alternatives
of eq:pairs-two at height ten on boards 160 through 163. At steps four
through six start with the 22 to 20 mixed price. After multiplying by
five, pay the remaining five units per row from the capacity for all
progressions of length at least three at that step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTen
open Finset WorstPoint ReserveGrid PairAggregate StarNegative UnequalHigh
open scoped BigOperators Classical
noncomputable section

variable {n d : ℕ} {F : Family} {W Y : Block} {c u : ℤ} {B : Finset ℕ}

/-- Extra payment over the universal through price. -/
def price (n d : ℕ) : ℕ :=
  if d ≤ 6 then
    (if d ≤ 3 then 12200 else 8325 + 5*StarEarly.fee n 3 d) - ADPure.rate ((n-1)/d)
  else 115*StarEarly.fee n 10 d

def expense (n : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, ADPure.rate ((n-1)/d)) + ∑ d ∈ Icc 1 n, price n d

private theorem all_rows (w : Witness F n c W) (hd : 0 < d) :
    (roots F c d).card + countAt F c d ≤ StarEarly.fee n 3 d := by
  have eq : longProgressions F 3 d = byStep (regular F) d := by
    unfold longProgressions
    exact filter_true_of_mem (fun _ hi => (mem_regular.mp (mem_byStep.mp hi).1).2.2)
  have bound := step_capacity w (by decide : 2 ≤ 3) hd
  rw [eq] at bound
  rw [countAt,visitors_roots,StarEarly.fee]
  omega

private theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 160 ≤ n)
    (hu : n ≤ 163) (B : Finset ℕ) (hd : 0 < d) :
    ADWide.Slot F n c B d (if d ∈ StarEarly.active F c then price n d else 0) := by
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact ADWide.through_price w (by omega) B hd (fun h => (act h).elim)
  have h6 := (mem_Icc.mp (mem_filter.mp act).1).2
  rw [ite_eq_left act,price,ite_eq_left h6]
  by_cases h3 : d ≤ 3
  · rw [ite_eq_left h3]
    obtain ⟨R,sub,label,hp⟩ := ADLowerCharge.mixed_price w hr (by omega) B (fun _ => 0) act
    rw [ite_eq_left act,ite_eq_left act] at hp
    dsimp only at hp
    refine ⟨R,sub,label,?_⟩
    rw [ite_eq_left act]
    omega
  rw [ite_eq_right h3]
  obtain ⟨R,sub,label,hp⟩ := ADLowCharge.mixed_price w hr (by omega) (by omega) B act
  rw [ite_eq_left act,ite_eq_left act,ADLowCharge.occupied_rate (n := n) (by omega) h6] at hp
  have rows := all_rows w hd
  refine ⟨R,sub,label,?_⟩
  rw [ite_eq_left act]
  omega

/-- Later steps need no divisibility test. Their price includes
the entire capacity for avoiding progressions. -/
private theorem tails (w : Witness F n c W) (hn : 160 ≤ n) (hm : W.card = 10) :
    115*(∑ d ∈ Icc 1 n, countAt F c d) +
        (∑ d ∈ StarEarly.active F c, price n d) ≤
      115*early F c + ∑ d ∈ Icc 1 n, price n d := by
  have all (d : ℕ) (hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ StarEarly.active F c then price n d else 0) ≤
        115*(if d ≤ 6 then countAt F c d else 0) + price n d := by
    by_cases h : d ≤ 6
    · rw [ite_eq_left h]
      split <;> omega
    have inactive : d ∉ StarEarly.active F c := fun ha => h (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right h,price,ite_eq_right h]
    have bound := StarEarly.visit_fee w (by omega) (mem_Icc.mp hd).1
    rw [hm] at bound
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

private theorem roots_total (w : Witness F n c W) (ho : Witnessed F c B) :
    (∑ i ∈ live n B, (roots F c i).card) = ∑ i ∈ Icc 1 n, (roots F c i).card := by
  apply sum_subset (filter_subset ..)
  intro i hi hn
  have block : Blocked B i := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hi,h⟩)
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨S,hS⟩
  obtain ⟨ht,hc⟩ := mem_through.mp hS
  exact (PairBlockers.blocked_row w.good ho block ht).2 hc

set_option maxHeartbeats 800000 in
theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 160 ≤ n)
    (hu : n ≤ 163) (hm : W.card = 10) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n := by
  obtain ⟨B,ho,hq,reserve⟩ := ADMidBlock.outside w hn (by omega) (by omega)
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + ADPure.rate ((n-1)/d) +
          (if d ∈ StarEarly.active F c then price n d else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := slot w hr hn hu B (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := StarEarly.active_live w (by omega) ho
  have sums := sum_le_sum (s := live n B) fun i hi => (h i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at sums
  rw [ADLowCharge.selected_sum sub (countAt F c),
    ADLowCharge.selected_sum sub (price n),roots_total w ho] at sums
  have pure : (∑ i ∈ live n B, ADPure.rate ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, ADPure.rate ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [hq,source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have later := tails w hn hm
  have split := StarEarly.split_early F c
  unfold countAt at sums later split reserve
  unfold expense
  omega

private def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total n i + (ADPure.rate ((n-1)/(i+1)) + price n (i+1))

private theorem total_eq (n i : ℕ) :
    total n i = ∑ d ∈ Icc 1 i, (ADPure.rate ((n-1)/d) + price n d) := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [total,ih,sum_Icc_succ_top (by omega)]

private def test (n : ℕ) : Bool :=
  let E := total n n
  let j := pairCount (n-1-10)
  let l := pairCount (n-1)
  let top := 230*(n+(n-1)/4)
  decide (2*(E+115*lowBound n) < top + 15*(2*j)) &&
   (decide (2*(E+115*middleBound n) < top + 15*max (2*j) (l-edgeLimit n-exceptional n)) &&
    decide (2*(E+115*lastBound n) < top + 15*max (2*j) (l-10-exceptional n)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem checks (hn : 160 ≤ n) (hu : n ≤ 163) : ADWideGraph.Checks n 10 (expense n) := by
  have pass : test n = true := by
    rcases (show n=160 ∨ n=161 ∨ n=162 ∨ n=163 by omega) with rfl|rfl|rfl|rfl <;>
      decide +kernel
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,total_eq,sum_add_distrib,pair_eq] at pass
  exact pass

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 160 ≤ n) (hu : n ≤ 163) (hm : W.card = 10) :
    F.card ≤ szabo n := by
  have cost := charge w hr hn hu hm
  apply ADWideGraph.bound w r hk (by omega) (by omega) (by omega) cost
  rw [hm]
  exact checks hn hu

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 160 ≤ n) (hu : n ≤ 163) (hm : W.card = 10) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have bound' := oriented (UnequalCentre.reverse_witness w) h
    (UnequalCentre.reverse_second r n) (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at bound'

end
end Conjectures.Erdos272.Middle.ADTen
