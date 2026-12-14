module

public import LeanNext.ADMultiGate

/-! paper/tex/pairs.tex, eq:pairs-budget and eq:pairs-two. A common
direction for one aligned visitor improves the through reservation at
all steps, including steps without visitors. Keep the aggregation
valid for any schedule of through and mixed costs. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMultiCharge
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {n d : ℕ} {F : Family} {W : Block} {c : ℤ} {B : Finset ℕ}

def SlotAt (rate : ℕ → ℕ) (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
        100*(PairCells.assigned F c B d R).card ≤
      100*R.card + rate ((n-1)/d) + a

abbrev Slot := SlotAt ADMultiGate.rate

theorem through_price (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (active : (StarEarly.active F c).Nonempty) (B : Finset ℕ) (hd : 0 < d)
    {a : ℕ} (cover : d ∈ StarEarly.active F c → 115*countAt F c d ≤ a) :
    Slot F n c B d a := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hi : (n-1)/d ≤ 298 := (Nat.div_le_self _ _).trans (by omega)
  have hp := ADMultiGate.right_price hg (ADMultiGate.positive w hr active hd) span hi
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [he,card_empty,card_image_of_injective _ (pair_inj c hd),← (roots_slice F c d).count]
  split
  next h => have := cover h; omega
  omega

theorem mixed_price (w : Witness F n c W) (hr : Right F c)
    (hu : n ≤ 299) (B : Finset ℕ) (he : d ∈ StarEarly.active F c) :
    Slot F n c B d (12200-ADMultiGate.rate ((n-1)/d)) := by
  obtain ⟨R,hR,label,hp⟩ := ADLowerCharge.mixed_price w hr hu B (fun _ => 0) he
  rw [ite_eq_left he,ite_eq_left he] at hp
  dsimp only at hp
  refine ⟨R,hR,label,?_⟩
  rw [ite_eq_left he]
  omega

/-- Any schedule paying the full visitor fee past step six can be
summed without a cutoff on the nonzero steps. -/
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

set_option maxHeartbeats 800000 in
/-- Sum a through rate and any schedule of extra charges satisfying
the individual slots and the visitor condition. -/
theorem aggregateAt (rate : ℕ → ℕ) (w : Witness F n c W) (hn : 100 ≤ n) (P : ℕ → ℕ)
    (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (pick : ∀ d : ℕ, 0 < d →
      SlotAt rate F n c B d (if d ∈ StarEarly.active F c then P d else 0))
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, rate ((n-1)/i)) + ∑ i ∈ Icc 1 n, P i) := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + rate ((n-1)/d) + (if d ∈ StarEarly.active F c then P d else 0) := by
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

theorem aggregate (w : Witness F n c W) (hn : 100 ≤ n) (P : ℕ → ℕ)
    (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (pick : ∀ d : ℕ, 0 < d →
      Slot F n c B d (if d ∈ StarEarly.active F c then P d else 0))
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, ADMultiGate.rate ((n-1)/i)) + ∑ i ∈ Icc 1 n, P i) :=
  aggregateAt ADMultiGate.rate w hn P ho hq reserve pick tail

end
end Conjectures.Erdos272.Middle.ADMultiCharge
