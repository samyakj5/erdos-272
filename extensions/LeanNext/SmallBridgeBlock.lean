module

public import LeanNext.SmallBridgeBoost

/-! Insert additional visiting steps in the obstruction estimate.
The first one or two obstructed steps fund the remaining visitors. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeExtend
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open SmallBridgeZones (price total total_eq visit_price)
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n d : ℕ} {c : ℤ} {B : Finset ℕ}

/-- The later obstruction need not be consecutive. Its common pool
with step d uses the least common multiple. -/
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

theorem rows_checked : ∀ i ∈ range 80, rowOK (220+i) := by decide +kernel

end

theorem parameters (hl : 220 ≤ n) (hu : n ≤ 299) :
    ∀ i, 2 ≤ i → i ≤ 10 → fit n i := by
  have ok := rows_checked (n-220) (mem_range.mpr (by omega))
  rw [show 220+(n-220) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ok
  intro i lo hi
  interval_cases i <;> assumption


noncomputable section

def earlyCount (F : Family) (c : ℤ) := ∑ i ∈ Icc 1 10, countAt F c i

def activeSet (F : Family) (c : ℤ) : Finset ℕ :=
  (Icc 1 10).filter fun d => Aligned F c d ∧ 0 < countAt F c d

def outsideSet (F : Family) (c : ℤ) : Finset ℕ :=
  (Icc 1 10).filter fun d => ¬ Aligned F c d ∧ 0 < countAt F c d

theorem split_early (F : Family) (c : ℤ) :
    (∑ i ∈ activeSet F c, countAt F c i) + (∑ i ∈ outsideSet F c, countAt F c i) = earlyCount F c := by
  let A := (Icc 1 10).filter fun i => 0 < countAt F c i
  have ha : activeSet F c = A.filter (Aligned F c) := by
    ext i
    simp only [activeSet, A, mem_filter]
    tauto
  have hb : outsideSet F c = A.filter fun i => ¬ Aligned F c i := by
    ext i
    simp only [outsideSet, A, mem_filter]
    tauto
  rw [ha, hb, sum_filter_add_sum_filter_not]
  apply sum_subset (filter_subset ..)
  intro i hi hn
  by_contra h
  exact hn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)

theorem outside_obstruction (hd : d ∈ outsideSet F c) :
    2 ≤ d ∧ d ≤ 10 ∧ Obstructed F c d := by
  obtain ⟨hr, ha, _⟩ := mem_filter.mp hd
  obtain ⟨hl, hu⟩ := mem_Icc.mp hr
  unfold Aligned at ha
  push Not at ha
  obtain ⟨S, hs, hmiss⟩ := ha
  have hne : d ≠ 1 := by rintro rfl; simp [OnGrid] at hmiss
  obtain ⟨ht, hstep⟩ := mem_byStep.mp hs
  exact ⟨by omega, hu, S, ht, by rw [hstep], hmiss⟩

theorem active_live (w : Witness F n c W) (hl : 100 ≤ n) (ho : Witnessed F c B) :
    activeSet F c ⊆ live n B := by
  intro i hi
  obtain ⟨hr, ha, hp⟩ := mem_filter.mp hi
  obtain ⟨h1, hcut⟩ := mem_Icc.mp hr
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, by omega⟩, ?_⟩
  intro hb
  obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (visitors F c i).card from hp)
  have hv := (mem_avoids.mp hs).1
  exact (PairBlockers.blocked_row w.good ho hb hv).1 (ha S hv)

theorem intersection {i j : ℕ} (n : ℕ) (c : ℤ) :
    leg n c i j = zone n c (Nat.lcm i j) := by
  ext x
  simp only [leg,zone,mem_filter,Int.natCast_dvd]
  exact and_congr_right fun _ =>
    ⟨fun e => Nat.lcm_dvd e.1 e.2,
      fun e => ⟨dvd_trans (Nat.dvd_lcm_left ..) e,dvd_trans (Nat.dvd_lcm_right ..) e⟩⟩

theorem double_extended {j : ℕ} (hc : c ∈ board n) (hd : 0 < d) (hj : 0 < j) :
    low n d + low n j ≤
      2 * (blockPool n c {d,j}).card + upper n (Nat.lcm d j) := by
  have hl := lower_zone hc hd
  have hr := lower_zone hc hj
  have hu := upper_zone hc (Nat.lcm_pos hd hj)
  have hsub : pairs (zone n c d) ∪ pairs (zone n c j) ⊆ blockPool n c {d,j} :=
    union_subset (zone_pool (by simp)) (zone_pool (by simp))
  have h := card_union_add_card_inter (pairs (zone n c d)) (pairs (zone n c j))
  rw [← leg_pairs, intersection] at h
  have := card_le_card hsub
  omega

theorem pair_quota {q : ℕ} (hs : B ⊆ {d, q}) (n : ℕ) (c : ℤ) : quota n c B = 0 := by
  unfold quota
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro i hi
  obtain ⟨hi, hij⟩ := mem_filter.mp hi
  obtain ⟨hj, hjk⟩ := mem_filter.mp hj
  have h1 := hs hi
  have h2 := hs hk
  have h3 := hs hj
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  omega

private theorem charge {A : Finset ℕ} (w : Witness F n c W)
    (hm : 16 ≤ W.card) (hs : A ⊆ outsideSet F c)
    (start : ∀ i ∈ A, d ≤ i) : (∑ i ∈ A, countAt F c i) ≤ total n d 11 := by
  have range' (i : ℕ) (hi : i ∈ A) := mem_Icc.mp (mem_filter.mp (hs hi)).1
  rw [total_eq]
  refine (sum_le_sum fun i hi => visit_price w hm (range' i hi).1).trans ?_
  exact sum_le_sum_of_subset (show A ⊆ Ico d 11 from fun i hi =>
    mem_Ico.mpr ⟨start i hi, Nat.lt_succ_of_le (range' i hi).2⟩)

set_option maxHeartbeats 2000000 in
theorem reserve_outside (w : Witness F n c W) (hl : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) :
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
end Conjectures.Erdos272.Middle.SmallBridgeExtend
