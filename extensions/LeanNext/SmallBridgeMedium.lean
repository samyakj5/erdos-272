module

public import LeanNext.SmallBridgeEarly

/-! A board-dependent lower bound through height fifteen gives
the same obstruction estimate up to step ten. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeMedium
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open SmallBridgeExtend (activeSet outsideSet outside_obstruction double_extended pair_quota)
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n d : ℕ} {c : ℤ} {B : Finset ℕ}

def boundary (n : ℕ) := if n ≤ 198 then 12 else if n ≤ 225 then 13 else if n ≤ 252 then 14 else 15

theorem floor12 (n : ℕ) : 12 ≤ boundary n := by unfold boundary; split_ifs <;> decide

def price (n i : ℕ) := WorstPoint.capacity (boundary n) ((n-1)/i) / 4

def seriesAt (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => seriesAt n a j + price n (a+j)

def total (n a b : ℕ) := seriesAt n a (b-a)

theorem total_eq (n a b : ℕ) : total n a b = ∑ i ∈ Ico a b, price n i := by
  have seq (j : ℕ) : seriesAt n a j = ∑ i ∈ Ico a (a+j), price n i := by
    induction j with
    | zero => simp [seriesAt]
    | succ j ih => rw [seriesAt, ← Nat.add_assoc, sum_Ico_succ_top (by omega), ih]
  unfold total
  by_cases le : a ≤ b
  · rw [seq, Nat.add_sub_of_le le]
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a), seriesAt,
    Ico_eq_empty_of_le (by omega : b ≤ a), sum_empty]

def fit (n d : ℕ) : Prop :=
  23 * (price n d + total n (d+3) 11) ≤ 10 * low n d ∧
  23 * (price n d + total n (d+1) 11) + 10 * upper n (Nat.lcm d (d+1)) ≤
    10 * (low n d + low n (d+1)) ∧
  23 * (price n d + total n (d+2) 11) + 10 * upper n (Nat.lcm d (d+2)) ≤
    10 * (low n d + low n (d+2))

instance (n d : ℕ) : Decidable (fit n d) := by unfold fit; infer_instance

def rowOK (n : ℕ) : Prop :=
  fit n 2 ∧ fit n 3 ∧ fit n 4 ∧ fit n 5 ∧ fit n 6 ∧ fit n 7 ∧ fit n 8 ∧ fit n 9 ∧ fit n 10

instance (n : ℕ) : Decidable (rowOK n) := by unfold rowOK; infer_instance

section
set_option maxRecDepth 4000
set_option maxHeartbeats 120000000

theorem rows_checked : ∀ i ∈ range 105, rowOK (150+i) := by decide +kernel

end

theorem parameters (hl : 150 ≤ n) (hu : n ≤ 254) :
    ∀ i, 2 ≤ i → i ≤ 10 → fit n i := by
  have ok := rows_checked (n-150) (mem_range.mpr (by omega))
  rw [show 150+(n-150) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ok
  intro i lo hi
  interval_cases i <;> assumption


noncomputable section

theorem visit_price (w : Witness F n c W) (hm : (boundary n) ≤ W.card)
    (hd : 0 < d) : countAt F c d ≤ price n d := by
  have sub : visitors F c d ⊆ longProgressions F (boundary n) d := by
    intro S hs
    obtain ⟨reg,miss⟩ := mem_avoids.mp hs
    have := w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d reg,miss⟩)
    exact mem_filter.mpr ⟨reg, by omega⟩
  apply (card_le_card sub).trans
  unfold price
  have := step_capacity w (show 2 ≤ boundary n by have := floor12 n; omega) hd
  omega

private theorem charge {A : Finset ℕ} (w : Witness F n c W)
    (hm : boundary n ≤ W.card) (hs : A ⊆ outsideSet F c)
    (start : ∀ i ∈ A, d ≤ i) : (∑ i ∈ A, countAt F c i) ≤ total n d 11 := by
  have range' (i : ℕ) (hi : i ∈ A) := mem_Icc.mp (mem_filter.mp (hs hi)).1
  rw [total_eq]
  refine (sum_le_sum fun i hi => visit_price w hm (range' i hi).1).trans ?_
  exact sum_le_sum_of_subset (show A ⊆ Ico d 11 from fun i hi =>
    mem_Ico.mpr ⟨start i hi, Nat.lt_succ_of_le (range' i hi).2⟩)

set_option maxHeartbeats 2000000 in
theorem reserve_outside (w : Witness F n c W) (hl : 150 ≤ n) (hu : n ≤ 254)
    (hm : boundary n ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115 * (∑ i ∈ outsideSet F c, countAt F c i) ≤
        100 * (blockPool n c B).card := by
  let A := outsideSet F c
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, fun _ h => (notMem_empty _ h).elim, no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : outsideSet F c = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  have start (j : ℕ) (hj : j ∈ A) : i ≤ j := least j hj
  obtain ⟨two,six,_⟩ := outside_obstruction hi
  obtain ⟨single,one,twoStep⟩ := parameters hl hu i two six
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (outside_obstruction (hs h)).2.2
  have pos : 0 < i := by omega
  have after (j : ℕ) (hj : j ∈ A.erase i) : i < j := by
    have := start j (mem_erase.mp hj).2
    have := (mem_erase.mp hj).1
    omega
  have pay (j : ℕ) (low : ∀ u ∈ A.erase i, j ≤ u) :
      (∑ u ∈ outsideSet F c, countAt F c u) ≤ price n i + total n j 11 := by
    have rest := charge w hm (erase_subset i A) low
    have full := Nat.add_le_add (visit_price w hm pos) rest
    rw [add_sum_erase _ _ hi] at full
    exact full
  by_cases skip : ∀ j ∈ A.erase i, i+3 ≤ j
  · have sub : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
    refine ⟨{i}, witnessed _ (singleton_subset_iff.mpr hi), no_quota sub n c, ?_⟩
    have visits := pay _ skip
    have lowBound := lower_zone w.point pos
    have zoneBound : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
      card_le_card (zone_pool (by simp))
    omega
  push Not at skip
  obtain ⟨u,hu',lt⟩ := skip
  obtain ⟨j,hj,minimal⟩ := exists_min_image (A.erase i) id ⟨u,hu'⟩
  have jl := after j hj
  have ju : j < i+3 := (show j ≤ u from minimal u hu').trans_lt lt
  have hs : ({i,j} : Finset ℕ) ⊆ A :=
    insert_subset hi (singleton_subset_iff.mpr (mem_erase.mp hj).2)
  refine ⟨{i,j}, witnessed _ hs, pair_quota Subset.rfl n c, ?_⟩
  have visits := pay j (fun t ht => minimal t ht)
  have link := double_extended w.point pos (by omega : 0 < j)
  obtain h|h : j = i+1 ∨ j = i+2 := by omega
  all_goals subst j; omega



end
end Conjectures.Erdos272.Middle.SmallBridgeMedium
