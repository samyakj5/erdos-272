module

public import LeanNext.ADLowerTree

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
eq:pairs-budget. Charge the exceptions with a positive quota against
the obstruction reserve before collecting the regular steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADThirdLedger
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph
open ADSeries (outside)
open ADFront (mixed Slot mixed_live split_early)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n g z : ℕ} {c : ℤ} {B : Finset ℕ}

set_option maxHeartbeats 1200000 in
theorem aggregateIndexed (Q : ℕ → ℕ → ℕ) (w : Witness F n c W) (room : g ≤ n)
    (P : ℕ → ℕ) (ho : Witnessed F c B)
    (reserve : 115*(∑ i ∈ outside F c g, countAt F c i) + 100*quota n c B ≤
      100*(blockPool n c B).card + 5*z)
    (pick : ∀ d : ℕ, 0 < d → Slot (Q d) F n c B g d
      (if d ∈ mixed F c g then P d else 0))
    (tail : ∀ i, g < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, Q i ((n-1)/i)) + (∑ i ∈ Icc 1 n, P i) + 5*z) := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ mixed F c g then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + Q d ((n-1)/d) + (if d ∈ mixed F c g then P d else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := pick d (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := mixed_live w room ho
  have sums := sum_le_sum (s := live n B) fun i hi => (h i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at sums
  rw [ADLowCharge.selected_sum sub (countAt F c),ADLowCharge.selected_sum sub P] at sums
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
  have pure : (∑ i ∈ live n B, Q i ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, Q i ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ mixed F c g then P d else 0) ≤
        115*(if d ≤ g then countAt F c d else 0) + P d := by
    by_cases hd : d ≤ g
    · rw [ite_eq_left hd]
      split <;> omega
    have inactive : d ∉ mixed F c g := fun ha =>
      hd (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right hd]
    have := tail d (by omega)
    omega
  have incl : mixed F c g ⊆ Icc 1 n := sub.trans (filter_subset ..)
  have six : (Icc 1 n).filter (fun i => i ≤ g) = Icc 1 g := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have later := sum_le_sum all
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl,← sum_filter,six] at later
  have split := split_early F c g
  unfold countAt at sums later split reserve
  omega

end
end Conjectures.Erdos272.Middle.ADThirdLedger
