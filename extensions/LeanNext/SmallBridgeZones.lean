module

public import LeanNext.StarEarly

/-! The early obstruction estimate with height sixteen at multiplier 115.
Only the first six steps enter the reservation. The later tail is paid
separately, so no bound by three times the board size is required. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeZones
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n d : ℕ} {c : ℤ}

def price (n i : ℕ) := WorstPoint.capacity 16 ((n-1)/i) / 4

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

/-- In the first test the next step is absent. In the second, the two
reserved zones overlap only in the multiples of d(d+1). The zone sizes
in StarNegative count twice the corresponding number of pairs. -/
def fit (n d : ℕ) : Prop :=
  23 * (price n d + total n (d+2) 7) ≤ 10 * low n d ∧
  23 * total n d 7 + 10 * upper n (d*(d+1)) ≤ 10 * (low n d + low n (d+1))

instance (n d : ℕ) : Decidable (fit n d) := by unfold fit; infer_instance

def rowOK (n : ℕ) : Prop :=
  fit n 2 ∧ fit n 3 ∧ fit n 4 ∧ fit n 5 ∧ fit n 6

instance (n : ℕ) : Decidable (rowOK n) := by unfold rowOK; infer_instance

section
set_option maxRecDepth 4000
set_option maxHeartbeats 12000000

theorem rows_checked : ∀ i ∈ range 80, rowOK (220+i) := by decide +kernel

end

theorem parameters (hl : 220 ≤ n) (hu : n ≤ 299) :
    ∀ i, 2 ≤ i → i ≤ 6 → fit n i := by
  have ok := rows_checked (n-220) (mem_range.mpr (by omega))
  rw [show 220+(n-220) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6⟩ := ok
  intro i lo hi
  interval_cases i <;> assumption

noncomputable section

theorem visit_price (w : Witness F n c W) (hm : 16 ≤ W.card)
    (hd : 0 < d) : countAt F c d ≤ price n d := by
  have sub : visitors F c d ⊆ longProgressions F 16 d := by
    intro S hs
    obtain ⟨reg,miss⟩ := mem_avoids.mp hs
    have := w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d reg,miss⟩)
    exact mem_filter.mpr ⟨reg, by omega⟩
  apply (card_le_card sub).trans
  unfold price
  have := step_capacity w (show 2 ≤ 16 by omega) hd
  omega

private theorem charge {A : Finset ℕ} (w : Witness F n c W)
    (hm : 16 ≤ W.card) (hs : A ⊆ StarEarly.outside F c)
    (start : ∀ i ∈ A, d ≤ i) : (∑ i ∈ A, countAt F c i) ≤ total n d 7 := by
  have range' (i : ℕ) (hi : i ∈ A) := mem_Icc.mp (mem_filter.mp (hs hi)).1
  rw [total_eq]
  refine (sum_le_sum fun i hi => visit_price w hm (range' i hi).1).trans ?_
  exact sum_le_sum_of_subset (show A ⊆ Ico d 7 from fun i hi =>
    mem_Ico.mpr ⟨start i hi, Nat.lt_succ_of_le (range' i hi).2⟩)

theorem reserve_outside (w : Witness F n c W) (hl : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115 * (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤
        100 * (blockPool n c B).card := by
  let A := StarEarly.outside F c
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, fun _ h => (notMem_empty _ h).elim, no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : StarEarly.outside F c = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  have start (j : ℕ) (hj : j ∈ A) : i ≤ j := least j hj
  obtain ⟨two,six,_⟩ := StarEarly.outside_obstruction hi
  obtain ⟨single,both⟩ := parameters hl hu i two six
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (StarEarly.outside_obstruction (hs h)).2.2
  by_cases nextStep : i+1 ∈ A
  · have hs : ({i,i+1} : Finset ℕ) ⊆ A :=
      insert_subset hi (singleton_subset_iff.mpr nextStep)
    refine ⟨{i,i+1}, witnessed _ hs, no_quota Subset.rfl n c, ?_⟩
    have visitorsBound := charge w hm Subset.rfl start
    have := double_pool w.point two six
    omega
  have sub : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
  refine ⟨{i}, witnessed _ (singleton_subset_iff.mpr hi), no_quota sub n c, ?_⟩
  have rest := charge (d := i+2) w hm (erase_subset i A) (by
    intro j hj
    obtain ⟨ne,jmem⟩ := mem_erase.mp hj
    have skip : j ≠ i+1 := fun eq => nextStep (eq ▸ jmem)
    have := start j jmem
    omega)
  have pos : 0 < i := by omega
  have full := Nat.add_le_add (visit_price w hm pos) rest
  rw [add_sum_erase _ _ hi] at full
  dsimp only [A] at full
  have lowBound := lower_zone w.point pos
  have zoneBound : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
    card_le_card (zone_pool (by simp))
  omega


end
end Conjectures.Erdos272.Middle.SmallBridgeZones
