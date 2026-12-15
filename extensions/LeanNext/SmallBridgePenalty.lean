module

public import LeanNext.SmallBridgeWindow

/-! Below the uniform obstruction thresholds, keep the worst
shortfall explicitly. The first two obstructed steps still control
all ten initial visiting steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgePenalty
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open SmallBridgeExtend (activeSet outsideSet outside_obstruction double_extended pair_quota)
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n d : ℕ} {c : ℤ} {B : Finset ℕ}

open StarEarly (fee visit_fee)
noncomputable section

def seriesAt (n h a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => seriesAt n h a j + fee n h (a+j)

def total (n h a b : ℕ) := seriesAt n h a (b-a)

theorem total_eq (n h a b : ℕ) : total n h a b = ∑ i ∈ Ico a b, fee n h i := by
  have seq (j : ℕ) : seriesAt n h a j = ∑ i ∈ Ico a (a+j), fee n h i := by
    induction j with
    | zero => simp [seriesAt]
    | succ j ih => rw [seriesAt, ← Nat.add_assoc, sum_Ico_succ_top (by omega), ih]
  unfold total
  by_cases le : a ≤ b
  · rw [seq, Nat.add_sub_of_le le]
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a), seriesAt,
    Ico_eq_empty_of_le (by omega : b ≤ a), sum_empty]


def shortfall (n h i : ℕ) :=
  let t := fee n h i
  let pair := fun j => 23*(t+total n h j 11)+10*upper n (Nat.lcm i j)-10*(low n i+low n j)
  max (23*(t+total n h (i+3) 11)-10*low n i) (max (pair (i+1)) (pair (i+2)))

def worst (n h : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (worst n h j) (shortfall n h (j+2))

def penalty (n h : ℕ) := 5*worst n h 9

theorem shortfall_le (n h i j : ℕ) (lo : 2 ≤ i) (hi : i ≤ j+1) :
    shortfall n h i ≤ worst n h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [worst]
    by_cases eq : i = j+2
    · rw [eq]
      exact le_max_right ..
    exact le_trans (ih (by omega)) (le_max_left ..)

theorem parameters (n h i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 10) :
    23*(fee n h i+total n h (i+3) 11) ≤ 10*low n i+worst n h 9 ∧
    23*(fee n h i+total n h (i+1) 11)+10*upper n (Nat.lcm i (i+1)) ≤
        10*(low n i+low n (i+1))+worst n h 9 ∧
    23*(fee n h i+total n h (i+2) 11)+10*upper n (Nat.lcm i (i+2)) ≤
        10*(low n i+low n (i+2))+worst n h 9 := by
  have h0 := shortfall_le n h i 9 lo hi
  simp only [shortfall,max_le_iff] at h0
  omega

private theorem charge {A : Finset ℕ} (w : Witness F n c W)
    (hm : 3 ≤ W.card) (hs : A ⊆ outsideSet F c)
    (start : ∀ i ∈ A, d ≤ i) : (∑ i ∈ A, countAt F c i) ≤ total n W.card d 11 := by
  have range' (i : ℕ) (hi : i ∈ A) := mem_Icc.mp (mem_filter.mp (hs hi)).1
  rw [total_eq]
  refine (sum_le_sum fun i hi => visit_fee w hm (range' i hi).1).trans ?_
  exact sum_le_sum_of_subset (show A ⊆ Ico d 11 from fun i hi =>
    mem_Ico.mpr ⟨start i hi, Nat.lt_succ_of_le (range' i hi).2⟩)

set_option maxHeartbeats 2000000 in
theorem reserve_outside (w : Witness F n c W)
    (hm : 3 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115 * (∑ i ∈ outsideSet F c, countAt F c i) ≤
        100 * (blockPool n c B).card + penalty n W.card := by
  unfold penalty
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
  obtain ⟨single,one,twoStep⟩ := parameters n W.card i two six
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (outside_obstruction (hs h)).2.2
  have pos : 0 < i := by omega
  have after (j : ℕ) (hj : j ∈ A.erase i) : i < j := by
    have := start j (mem_erase.mp hj).2
    have := (mem_erase.mp hj).1
    omega
  have pay (j : ℕ) (low : ∀ u ∈ A.erase i, j ≤ u) :
      (∑ u ∈ outsideSet F c, countAt F c u) ≤ fee n W.card i + total n W.card j 11 := by
    have rest := charge w hm (erase_subset i A) low
    have full := Nat.add_le_add (visit_fee w hm pos) rest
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
end Conjectures.Erdos272.Middle.SmallBridgePenalty
