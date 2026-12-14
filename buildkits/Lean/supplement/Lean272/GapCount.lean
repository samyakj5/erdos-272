module

public import Conjectures.Erdos272.ReduceSecond

/-! Arithmetic of the denominator lemma, for arbitrary finite block indices.
The progression-to-pair injection and the classification of least hulls
are separate combinatorial inputs. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GapCount
open Finset
open scoped BigOperators

/-- Pair capacity of a balanced partition of m positions into j blocks. -/
def A (m j : ℕ) : ℕ := j * (m / j).choose 2 + m % j * (m / j)

private theorem choose_next (s : ℕ) : (s + 1).choose 2 = s + s.choose 2 := by
  have h := Nat.choose_succ_succ s 1
  rw [Nat.choose_one_right] at h
  exact h

/-- Euclidean decomposition, with no hypothesis about the order of the blocks. -/
theorem sum_choose_two {ι : Type*} {I : Finset ι} {f : ι → ℕ} {m j : ℕ}
    (hcard : I.card = j) (htot : (∑ i ∈ I, f i) = m)
    (hsize : ∀ i ∈ I, f i = m / j ∨ f i = m / j + 1) :
    (∑ i ∈ I, (f i).choose 2) = A m j := by
  have hsum :
      (∑ i ∈ I, ((f i).choose 2 + (m / j) * (m / j))) =
        ∑ i ∈ I, ((m / j).choose 2 + f i * (m / j)) := by
    apply sum_congr rfl
    intro i hi
    rcases hsize i hi with h | h
    · rw [h]
    · rw [h, choose_next]
      ring
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, hcard, ← sum_mul, htot] at hsum
  have hdiv : m * (m / j) = j * (m / j * (m / j)) + m % j * (m / j) := by
    calc
      _ = (j * (m / j) + m % j) * (m / j) :=
        congrArg (fun x => x * (m / j)) (Nat.div_add_mod m j).symm
      _ = _ := by ring
  rw [hdiv] at hsum
  unfold A
  omega

/-- The pair total depends only on m and j if the widths differ by at most one. -/
theorem balanced_count {ι : Type*} {I : Finset ι} {f : ι → ℕ} {m j : ℕ}
    (hj : 0 < j) (hcard : I.card = j) (htot : (∑ i ∈ I, f i) = m)
    (hbal : ∀ i ∈ I, ∀ k ∈ I, f i ≤ f k + 1) :
    (∑ i ∈ I, (f i).choose 2) = A m j := by
  refine sum_choose_two hcard htot ?_
  intro i hi
  have hlo : (∑ _k ∈ I, (f i - 1)) ≤ ∑ k ∈ I, f k := by
    apply sum_le_sum
    intro k hk
    have := hbal i hi k hk
    omega
  have hhi : (∑ k ∈ I, f k) < ∑ _k ∈ I, (f i + 1) := by
    apply sum_lt_sum
    · intro k hk
      exact hbal k hk i hi
    · exact ⟨i, hi, Nat.lt_succ_self _⟩
  rw [sum_const, smul_eq_mul, hcard, htot, mul_comm] at hlo
  rw [sum_const, smul_eq_mul, hcard, htot, mul_comm] at hhi
  have := (Nat.le_div_iff_mul_le hj).mpr hlo
  have := (Nat.div_lt_iff_lt_mul hj).mpr hhi
  omega

/-- The standard ordered partition places the longer blocks first. -/
def width (m j i : ℕ) : ℕ := m / j + if i < m % j then 1 else 0

theorem width_sum (m : ℕ) {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ range j, width m j i) = m := by
  have he : (range j).filter (fun i => i < m % j) = range (m % j) := by
    ext i
    rw [mem_filter, mem_range, mem_range]
    have := Nat.mod_lt m hj
    omega
  unfold width
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_boole,
    Nat.cast_id, he, card_range, Nat.div_add_mod]

theorem width_pairs (m : ℕ) {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ range j, (width m j i).choose 2) = A m j := by
  refine sum_choose_two (card_range j) (width_sum m hj) ?_
  intro i _
  unfold width
  split <;> omega

/-- With s slots and offset b, remove the first step and translate the
remaining steps by one. This also accounts for a last step with zero starts. -/
theorem step_sum_aux (j b s : ℕ) :
    (∑ i ∈ range s, (j * s + b - (i + 1) * j)) = j * s.choose 2 + b * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have shift (i : ℕ) (_hi : i ∈ range s) :
        j * (s + 1) + b - (i + 1 + 1) * j = j * s + b - (i + 1) * j := by
      rw [Nat.mul_succ j s, Nat.succ_mul (i + 1) j]
      omega
    have first : j * (s + 1) + b - (0 + 1) * j = j * s + b := by
      rw [Nat.mul_succ j s, zero_add, one_mul]
      omega
    rw [sum_range_succ', sum_congr rfl shift, ih, first, choose_next]
    ring

theorem step_sum (m j : ℕ) :
    (∑ i ∈ range (m / j), (m - (i + 1) * j)) = A m j := by
  have h := step_sum_aux j (m % j) (m / j)
  rw [Nat.div_add_mod] at h
  exact h

/-- For positive j the indicated interval is exactly the set of positive
steps d with d * j ≤ m. The number of starting points is m - d * j. -/
theorem positive_step_sum (m j : ℕ) :
    (∑ d ∈ Icc 1 (m / j), (m - d * j)) = A m j := by
  rw [← step_sum]
  symm
  apply sum_bij (fun i _ => i + 1)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ k _ h
    exact Nat.succ.inj h
  · intro d hd
    rw [mem_Icc] at hd
    exact ⟨d - 1, mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- A common larger step limit may be used when summing several lengths. -/
theorem padded_step_sum {m j r : ℕ} (hj : 0 < j) (hr : m / j ≤ r) :
    (∑ d ∈ Icc 1 r, (m - d * j)) = A m j := by
  rw [← positive_step_sum]
  symm
  apply sum_subset (Icc_subset_Icc le_rfl hr)
  intro d hd hnot
  rw [mem_Icc] at hd hnot
  have hlt : m / j < d := by omega
  exact Nat.sub_eq_zero_of_le ((Nat.div_lt_iff_lt_mul hj).mp hlt).le

/-- This uses the injection only in the form of an upper bound on each
gap count. In the denominator identity the weights are Euler totients. -/
theorem weighted_deficit {m : ℕ} (w count : ℕ → ℕ)
    (h : ∀ j ∈ Ico 2 m, count j ≤ A m j) :
    (∑ j ∈ Ico 2 m, w j * A m j) - (∑ j ∈ Ico 2 m, w j * count j) =
      ∑ j ∈ Ico 2 m, w j * (A m j - count j) := by
  have he : (∑ j ∈ Ico 2 m, w j * A m j) =
      (∑ j ∈ Ico 2 m, w j * (A m j - count j)) +
        (∑ j ∈ Ico 2 m, w j * count j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← mul_add, Nat.sub_add_cancel (h j hj)]
  rw [he, Nat.add_sub_cancel]

theorem weighted_tail {m L : ℕ} (w count : ℕ → ℕ)
    (hL : 2 ≤ L) (h : ∀ j ∈ Ico 2 m, count j ≤ A m j)
    (hvanish : ∀ j ∈ Ico L m, count j = 0) :
    (∑ j ∈ Ico L m, w j * A m j) ≤
      (∑ j ∈ Ico 2 m, w j * A m j) - (∑ j ∈ Ico 2 m, w j * count j) := by
  rw [weighted_deficit w count h]
  have hsub : Ico L m ⊆ Ico 2 m := by
    intro j hj
    exact mem_Ico.mpr ⟨hL.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro j hj
  rw [hvanish j hj, Nat.sub_zero]

end Conjectures.Erdos272.Middle.GapCount
