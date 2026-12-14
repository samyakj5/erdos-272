module

public import LeanNext.ADBlock

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and equation eq:pairs-two.
At sizes 220 through 259 keep the weight 120 for the blocked visitors
and use a smaller tail allowance of floor(5n/2). The price and both
one-zone and two-zone comparisons are those of LeanNext.ADBlock.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerBlock
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADBlock (total total_eq fit visit_price)
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n d : ℕ} {c : ℤ}

def rowOK (n : ℕ) : Prop :=
  total n 7 17 ≤ 5*n/2 ∧ fit n 2 ∧ fit n 3 ∧ fit n 4 ∧ fit n 5 ∧ fit n 6

instance (n : ℕ) : Decidable (rowOK n) := by unfold rowOK; infer_instance

section
set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

theorem rows_checked : ∀ i ∈ range 40, rowOK (220+i) := by decide +kernel

end

theorem parameters (hl : 220 ≤ n) (hu : n ≤ 259) :
    total n 7 17 ≤ 5*n/2 ∧ ∀ i, 2 ≤ i → i ≤ 6 → fit n i := by
  have ok := rows_checked (n-220) (mem_range.mpr (by omega))
  rw [show 220+(n-220) = n by omega] at ok
  obtain ⟨ht,h2,h3,h4,h5,h6⟩ := ok
  refine ⟨ht, ?_⟩
  intro i lo hi
  interval_cases i <;> assumption

noncomputable section

private theorem band_bound {A : Finset ℕ} {a b : ℕ} (w : Witness F n c W)
    (hm : 4+(n-92)/12 < W.card) (pos : 0 < a) (hs : A ⊆ Ico a b) :
    (∑ i ∈ A, countAt F c i) ≤ total n a b := by
  rw [total_eq]
  exact (sum_le_sum fun i hi => visit_price w hm
    (lt_of_lt_of_le pos (mem_Ico.mp (hs hi)).1)).trans (sum_le_sum_of_subset hs)

/-- Selection of the blocked steps uses no numerical height cutoff once
the five local price comparisons have been proved. -/
theorem select (w : Witness F n c W) (hm : 4+(n-92)/12 < W.card)
    (test : ∀ i, 2 ≤ i → i ≤ 6 → fit n i) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      120 * (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤
        100 * (blockPool n c B).card := by
  let A := StarEarly.outside F c
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, fun _ h => (notMem_empty _ h).elim, no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : StarEarly.outside F c = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  obtain ⟨two,six,_⟩ := StarEarly.outside_obstruction hi
  have pos : 0 < i := by omega
  have rangeA : A ⊆ Ico i 7 := fun j hj =>
    mem_Ico.mpr ⟨least j hj, Nat.lt_succ_of_le (StarEarly.outside_obstruction hj).2.1⟩
  obtain ⟨single,both⟩ := test i two six
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (StarEarly.outside_obstruction (hs h)).2.2
  by_cases nextStep : i+1 ∈ A
  · have hs : ({i,i+1} : Finset ℕ) ⊆ A :=
      insert_subset hi (singleton_subset_iff.mpr nextStep)
    refine ⟨{i,i+1}, witnessed _ hs, no_quota Subset.rfl n c, ?_⟩
    have cost := band_bound w hm pos rangeA
    have := double_pool w.point two six
    dsimp only [A] at cost
    omega
  have sub : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
  refine ⟨{i}, witnessed _ (singleton_subset_iff.mpr hi), no_quota sub n c, ?_⟩
  have rem : A.erase i ⊆ Ico (i+2) 7 := by
    intro j hj
    obtain ⟨ne,jmem⟩ := mem_erase.mp hj
    have skip : j ≠ i+1 := fun eq => nextStep (eq ▸ jmem)
    have := mem_Ico.mp (rangeA jmem)
    exact mem_Ico.mpr (by omega)
  have full := Nat.add_le_add (visit_price w hm pos) (band_bound w hm (by omega : 0 < i+2) rem)
  rw [add_sum_erase _ _ hi] at full
  dsimp only [A] at full
  have lowBound := lower_zone w.point pos
  have zoneBound : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
    card_le_card (zone_pool (by simp))
  omega

theorem reserve_outside (w : Witness F n c W) (hl : 220 ≤ n) (hu : n ≤ 259)
    (hm : 4+(n-92)/12 < W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      120 * (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤
        100 * (blockPool n c B).card :=
  select w hm (parameters hl hu).2

/-- The step limit is below 17 already at the minimum permitted height.
If there is any visitor after step six, its length forces the first arm
of the conditional allowance. -/
theorem tail (w : Witness F n c W) (hl : 220 ≤ n) (hu : n ≤ 259)
    (hm : 4+(n-92)/12 < W.card) :
    (∑ i ∈ Icc 1 n, countAt F c i) ≤
      early F c + (if W.card ≤ 1+(n-1)/7 then 5*n/2 else 0) := by
  have divisor : 0 < W.card - 1 := by omega
  have cutoff : PairBlockers.limit n W.card < 17 := by
    rw [PairBlockers.limit, Nat.div_lt_iff_lt_mul divisor]
    omega
  let J := (Icc 1 n).filter fun i => ¬ i ≤ 6
  let A := J.filter fun i => 0 < countAt F c i
  have eq : (∑ i ∈ A, countAt F c i) = ∑ i ∈ J, countAt F c i := by
    apply sum_subset (filter_subset ..)
    intro i hi nn
    by_contra ne
    exact nn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero ne⟩)
  have limits (i : ℕ) (hi : i ∈ A) : i ∈ Ico 7 17 ∧ W.card ≤ 1+(n-1)/7 := by
    obtain ⟨hj,pos⟩ := mem_filter.mp hi
    have lo := (mem_filter.mp hj).2
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c i).card from pos)
    obtain ⟨atStep,miss⟩ := mem_avoids.mp hs
    obtain ⟨reg,st⟩ := mem_byStep.mp atStep
    have bound := PairBlockers.visitor_step w.inside w.lower w.two (mem_avoids.mpr ⟨reg,miss⟩)
    rw [st] at bound
    have seven : 7 ≤ PairBlockers.limit n W.card := le_trans (by omega : 7 ≤ i) bound
    rw [PairBlockers.limit] at seven
    have width := (Nat.le_div_iff_mul_le divisor).mp seven
    exact ⟨mem_Ico.mpr ⟨by omega,lt_of_le_of_lt bound cutoff⟩,by omega⟩
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (fun i => i ≤ 6), ← eq]
  apply Nat.add_le_add
  · apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi,small⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,small⟩
  by_cases he : A.Nonempty
  · obtain ⟨i,hi⟩ := he
    rw [ite_eq_left (limits i hi).2]
    have sub : A ⊆ Ico 7 17 := fun j hj => (limits j hj).1
    exact (band_bound w hm (by decide : 0 < 7) sub).trans (parameters hl hu).1
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
  exact Nat.zero_le _

end
end Conjectures.Erdos272.Middle.ADLowerBlock
