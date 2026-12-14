module

public import LeanNext.StarNegative
public import LeanNext.StarLeaves

/-!
paper/tex/pairs.tex, Proposition pairs-pre, (eq:pairs-budget), and
the two flags at lines 657–675. A refinement for boards 100 through
299. The first two consecutive obstructions pay for the unaligned
visiting rows through step six, even with aligned visitors present.
Only the occupied aligned grids through six need mixed prices in
the resulting sufficient test. Visiting rows at later steps are
charged in full, and the through rows use the pure rate throughout.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarEarly
open Finset WorstPoint ReserveGrid PairAggregate StarNumerics StarNegative
open scoped Classical BigOperators
noncomputable section

variable {n d i σ : ℕ} {F : Family} {W : Block} {c : ℤ} {B : Finset ℕ}

def active (F : Family) (c : ℤ) : Finset ℕ :=
  (Icc 1 6).filter fun d => Aligned F c d ∧ 0 < countAt F c d

def outside (F : Family) (c : ℤ) : Finset ℕ :=
  (Icc 1 6).filter fun d => ¬ Aligned F c d ∧ 0 < countAt F c d

theorem split_early (F : Family) (c : ℤ) :
    (∑ i ∈ active F c, countAt F c i) + (∑ i ∈ outside F c, countAt F c i) = early F c := by
  let A := (Icc 1 6).filter fun i => 0 < countAt F c i
  have ha : active F c = A.filter (Aligned F c) := by
    ext i
    simp only [active, A, mem_filter]
    tauto
  have hb : outside F c = A.filter fun i => ¬ Aligned F c i := by
    ext i
    simp only [outside, A, mem_filter]
    tauto
  rw [ha, hb, sum_filter_add_sum_filter_not]
  apply sum_subset (filter_subset ..)
  intro i hi hn
  by_contra h
  exact hn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)

theorem outside_obstruction (hd : d ∈ outside F c) :
    2 ≤ d ∧ d ≤ 6 ∧ Obstructed F c d := by
  obtain ⟨hr, ha, _⟩ := mem_filter.mp hd
  obtain ⟨hl, hu⟩ := mem_Icc.mp hr
  unfold Aligned at ha
  push Not at ha
  obtain ⟨S, hs, hmiss⟩ := ha
  have hne : d ≠ 1 := by rintro rfl; simp [OnGrid] at hmiss
  obtain ⟨ht, hstep⟩ := mem_byStep.mp hs
  exact ⟨by omega, hu, S, ht, by rw [hstep], hmiss⟩

private theorem charge_band {A : Finset ℕ} (w : Witness F n c W) (hl : 100 ≤ n)
    (hm : threshold n < W.card) (hsub : A ⊆ outside F c)
    (hb : ∀ i ∈ A, d ≤ i) : (∑ i ∈ A, countAt F c i) ≤ band n d 7 := by
  have h1 : 1 ≤ threshold n := by unfold threshold; split <;> omega
  have hr (i : ℕ) (hi : i ∈ A) := mem_Icc.mp (mem_filter.mp (hsub hi)).1
  rw [band_eq]
  refine (sum_le_sum fun i hi => visit_bound w hm h1 (hr i hi).1).trans ?_
  exact sum_le_sum_of_subset (show A ⊆ Ico d 7 from fun i hi =>
    mem_Ico.mpr ⟨hb i hi, Nat.lt_succ_of_le (hr i hi).2⟩)

/-- We can ignore all aligned steps when selecting the first
obstruction. No assumption is made on the later steps. -/
theorem reserve_outside (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hm : threshold n < W.card) :
    ∃ B : Finset ℕ, ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ B ⊆ {k,k+1} ∧ (B.Nonempty → k ∈ B) ∧
      Witnessed F c B ∧ quota n c B = 0 ∧ B ⊆ outside F c ∧
      21 * (∑ i ∈ outside F c, countAt F c i) ≤ 20 * (blockPool n c B).card := by
  let A := outside F c
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, 2, le_rfl, by decide, empty_subset _, by simp,
      fun _ hi => (notMem_empty _ hi).elim, no_quota (d := 2) (empty_subset _) n c,
      empty_subset _, ?_⟩
    have he' : outside F c = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [he', sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨d, hd, hmin⟩ := exists_min_image A id he
  have hmin' (i : ℕ) (hi : i ∈ A) : d ≤ i := hmin i hi
  obtain ⟨hd2, hd6, _⟩ := outside_obstruction hd
  obtain ⟨hc1, hc2⟩ := (row_bounds hl hu).2.2.2 d hd2 hd6
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ hi => (outside_obstruction (hs hi)).2.2
  by_cases hnext : d+1 ∈ A
  · have hs : ({d,d+1} : Finset ℕ) ⊆ A :=
      insert_subset hd (singleton_subset_iff.mpr hnext)
    refine ⟨{d,d+1}, d, hd2, hd6, Subset.rfl, fun _ => mem_insert_self ..,
      witnessed _ hs, no_quota Subset.rfl n c, hs, ?_⟩
    have hv := charge_band w hl hm Subset.rfl hmin'
    have := double_pool w.point hd2 hd6
    omega
  have hs : ({d} : Finset ℕ) ⊆ A := singleton_subset_iff.mpr hd
  have hu' : ({d} : Finset ℕ) ⊆ {d, d+1} := singleton_subset_iff.mpr (by simp)
  refine ⟨{d}, d, hd2, hd6, hu', fun _ => mem_singleton_self d,
    witnessed _ hs, no_quota hu' n c, hs, ?_⟩
  have ht := charge_band (d := d+2) w hl hm (erase_subset d A) (by
    intro i hi
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    have hne' : i ≠ d+1 := by rintro rfl; contradiction
    have := hmin' i hi
    omega)
  have h1 : 1 ≤ threshold n := by unfold threshold; split <;> omega
  have hd1 : 0 < d := by omega
  have hv := Nat.add_le_add (visit_bound w hm h1 hd1) ht
  rw [add_sum_erase _ _ hd] at hv
  dsimp only [A] at hv
  have hzone := lower_zone w.point hd1
  have hp : (pairs (zone n c d)).card ≤ (blockPool n c {d}).card :=
    card_le_card (zone_pool (by simp))
  omega

theorem active_live (w : Witness F n c W) (hl : 100 ≤ n) (ho : Witnessed F c B) :
    active F c ⊆ live n B := by
  intro i hi
  obtain ⟨hr, ha, hp⟩ := mem_filter.mp hi
  obtain ⟨h1, h6⟩ := mem_Icc.mp hr
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, by omega⟩, ?_⟩
  intro hb
  obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (visitors F c i).card from hp)
  have hv := (mem_avoids.mp hs).1
  exact (PairBlockers.blocked_row w.good ho hb hv).1 (ha S hv)

/-- Excess over the universal through allowance at multiplier 105.
The pool can use the optional reservation or just the protected pairs. -/
def Priced (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    stepPrice F c B 105 d R ≤ 5 * (pureRate n d : ℤ) + a

theorem pure_price (w : Witness F n c W) (B : Finset ℕ) (hd : 0 < d) :
    Priced F n c B d (105 * countAt F c d) := by
  obtain ⟨l, r, hgrid, hwidth⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  refine ⟨_, hs.board, hs.label, ?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [stepPrice, he, card_empty, ← visitors_roots F c d,
    card_image_of_injective _ (pair_inj c hd), ← (roots_slice F c d).count]
  unfold countAt
  rcases hgrid with h | ⟨h, _, _⟩
  · have := pure_rate n d _ _ _ h hwidth
    omega
  rw [h, card_empty]
  omega

private theorem selected_sum {A : Finset ℕ} (hs : A ⊆ live n B) (f : ℕ → ℕ) :
    (∑ i ∈ live n B, if i ∈ A then f i else 0) = ∑ i ∈ A, f i := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]

set_option maxHeartbeats 700000 in
theorem selected_weight {A : Finset ℕ} {a : ℕ → ℕ} (w : Witness F n c W)
    (ho : Witnessed F c B) (hq : quota n c B = 0) (hs : A ⊆ live n B)
    (ha : ∀ i ∈ A, Priced F n c B i (a i)) :
    100 * (source F c).card + 105 * (regular F).card + 100 * (blockPool n c B).card +
        105 * (∑ i ∈ A, countAt F c i) ≤
      100 * (n - 1).choose 2 + 55 * n + 105 * (∑ i ∈ Icc 1 n, countAt F c i) +
        ∑ i ∈ A, a i := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      105 * (roots F c d).card + 105 * (if d ∈ A then countAt F c d else 0) +
          100 * (PairCells.assigned F c B d R).card ≤
        100 * R.card + 5 * pureRate n d + (if d ∈ A then a d else 0) := by
    by_cases hd : d ∈ live n B
    case neg => exact ⟨∅, fun h => (hd h).elim⟩
    by_cases hm : d ∈ A
    · obtain ⟨R, hR, hl, hp⟩ := ha d hm
      refine ⟨R, fun _ => ⟨hR, hl, ?_⟩⟩
      rw [ite_eq_left hm, ite_eq_left hm]
      rw [stepPrice, ← visitors_roots F c d] at hp
      unfold countAt
      omega
    obtain ⟨R, hR, hl, hp⟩ := pure_price w B (mem_Icc.mp (mem_filter.mp hd).1).1
    refine ⟨R, fun _ => ⟨hR, hl, ?_⟩⟩
    rw [ite_eq_right hm, ite_eq_right hm]
    rw [stepPrice, ← visitors_roots F c d, countAt] at hp
    omega
  choose K h using one
  have hk : Legal n c B K :=
    ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2.1⟩
  have hv := sum_le_sum (s := live n B) fun d hd => (h d hd).2.2
  simp only [sum_add_distrib, ← mul_sum] at hv
  rw [selected_sum hs (countAt F c), selected_sum hs a] at hv
  have he : (∑ d ∈ live n B, (roots F c d).card) =
      ∑ d ∈ Icc 1 n, (roots F c d).card := by
    apply sum_subset (filter_subset ..)
    intro d hd hn
    have hblock : Blocked B d := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hd, h⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S, hs⟩
    obtain ⟨ht, hc⟩ := mem_through.mp hs
    exact (PairBlockers.blocked_row w.good ho hblock ht).2 hc
  rw [he] at hv
  have hfee : (∑ d ∈ live n B, pureRate n d) ≤ ∑ d ∈ Icc 1 n, pureRate n d :=
    sum_le_sum_of_subset (filter_subset ..)
  have := pure_rate_total n
  have hg := global_count w.good w.inside w.point ho hk
  rw [hq] at hg
  have hr := steps_count w.inside
  simp_rw [← visitors_roots F c, sum_add_distrib] at hr
  unfold countAt at hv ⊢
  omega

/-- In a counterexample the selected steps must leave at least the
displayed deficit. The remaining visitors incur their full cost.
The reserved list is independent of the choice of steps and prices. -/
theorem deficit (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hm : threshold n < W.card)
    (hσ : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n)
    (big : szabo n < F.card) :
    ∃ B : Finset ℕ, ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ B ⊆ {k,k+1} ∧ (B.Nonempty → k ∈ B) ∧
      Witnessed F c B ∧ quota n c B = 0 ∧ B ⊆ outside F c ∧
      ∀ A ⊆ live n B, ∀ a : ℕ → ℕ, (∀ i ∈ A, Priced F n c B i (a i)) →
        105 * ((n - 1) / 4 + 1 + σ) + 5 * (n - 1 - W.card).choose 2 +
            105 * ((∑ i ∈ A, countAt F c i) + ∑ i ∈ outside F c, countAt F c i) ≤
          55 * n + 105 * (∑ i ∈ Icc 1 n, countAt F c i) + ∑ i ∈ A, a i := by
  obtain ⟨B, k, h2, h6, hk, hne, ho, hq, hsub, hp⟩ := reserve_outside w hl hu hm
  refine ⟨B, k, h2, h6, hk, hne, ho, hq, hsub, ?_⟩
  intro A hA a ha
  have hc := selected_weight w ho hq hA ha
  have hfamily := family_count hσ
  have hroot : (source F c).card + (n - 1 - W.card).choose 2 ≤ (n - 1).choose 2 :=
    PairRay.rooted w.good w.inside w.point w.misses
  have hbase := base_decomp w.point
  rw [links_card w.point, card_board] at hbase
  unfold szabo at big
  omega

/-- Only occupied aligned steps up to six require a mixed price.
The tail uses the actual visiting count and can be bounded separately. -/
theorem six_prices_list (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hm : threshold n < W.card)
    (hσ : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n)
    (big : szabo n < F.card) :
    ∃ B : Finset ℕ, ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ B ⊆ {k,k+1} ∧ (B.Nonempty → k ∈ B) ∧
      Witnessed F c B ∧ quota n c B = 0 ∧ B ⊆ outside F c ∧
      ∀ a : ℕ → ℕ, (∀ i ∈ active F c, Priced F n c B i (a i)) →
        105 * ((n - 1) / 4 + 1 + σ) + 5 * (n - 1 - W.card).choose 2 +
            105 * early F c ≤
          55 * n + 105 * (∑ i ∈ Icc 1 n, countAt F c i) + ∑ i ∈ active F c, a i := by
  obtain ⟨B, k, h2, h6, hk, hne, ho, hq, hs, h⟩ := deficit w hl hu hm hσ big
  refine ⟨B, k, h2, h6, hk, hne, ho, hq, hs, fun a ha => ?_⟩
  rw [← split_early]
  exact h _ (active_live w hl ho) a ha

/-- The quantitative obstruction to a counterexample when even the
aligned steps use only pure reservations. -/
theorem aligned_count (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hm : threshold n < W.card)
    (hσ : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n)
    (big : szabo n < F.card) :
    21 * ((n - 1) / 4 + 1 + σ) + (n - 1 - W.card).choose 2 + 21 * early F c ≤
      11 * n + 21 * (∑ i ∈ Icc 1 n, countAt F c i) +
        21 * (∑ i ∈ active F c, countAt F c i) := by
  obtain ⟨B, _, _, _, _, _, _, _, _, h⟩ := six_prices_list w hl hu hm hσ big
  have hv := h (fun i => 105 * countAt F c i)
    (fun i hi => pure_price w B (mem_Icc.mp (mem_filter.mp hi).1).1)
  rw [← mul_sum] at hv
  omega

/-- A large star counterexample must admit an aligned visiting
progression of step at most six, irrespective of later aligned steps. -/
theorem early_alignment (w : Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card) (hh : W.card ≤ 1 + n / 2)
    (hl : 100 ≤ n) (hu : n ≤ 299) (big : szabo n < F.card) :
    ∃ d, d ≤ 6 ∧ Aligned F c d ∧ (visitors F c d).Nonempty := by
  have hm : threshold n < W.card := by
    by_contra! h
    exact big.not_ge (small_star w high many hu h)
  have hsub : tiny F ⊆ tiny (through F c) := by
    intro S hs
    obtain ⟨hs, hsmall⟩ := mem_tiny.mp hs
    refine mem_tiny.mpr ⟨mem_through.mpr ⟨hs, ?_⟩, hsmall⟩
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨hs, h⟩)
    omega
  have hs := (ReducedPairs.rooted_pairs w.good w.inside w.point big many).2
  have hv := aligned_count w hl hu hm
    (show (tiny F).card + (crooked (avoids F c)).card + 1 ≤ n by
      have := card_le_card hsub
      omega) big
  have hb := visits_budget w hl hu hm hh
  have he : (active F c).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hv
    omega
  obtain ⟨d, hd⟩ := he
  obtain ⟨hr, ha, hp⟩ := mem_filter.mp hd
  exact ⟨d, (mem_Icc.mp hr).2, ha, card_pos.mp hp⟩

/-- Actual minimum length, before optimizing over possible boards. -/
def fee (n m d : ℕ) := WorstPoint.capacity m ((n-1)/d) / 4

def tail (n m g : ℕ) := ∑ i ∈ (Icc 7 18).filter (fun i => i ∣ g), StarEarly.fee n m i

theorem visit_fee (w : Witness F n c W) (hm : 3 ≤ W.card) (hd : 0 < d) :
    countAt F c d ≤ StarEarly.fee n W.card d := by
  have hs : visitors F c d ⊆ longProgressions F W.card d := by
    intro S he
    obtain ⟨ht, hn⟩ := mem_avoids.mp he
    exact mem_filter.mpr ⟨ht, w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d ht, hn⟩)⟩
  apply (card_le_card hs).trans
  unfold StarEarly.fee
  have := step_capacity w (show 2 ≤ W.card by omega) hd
  omega

/-- The terms after the six mixed slots run only over divisors of
the first gap in the common progression of the avoiders. -/
theorem tail_bound {g : ℕ} {x y : ℤ} (w : Witness F n c W)
    (hm : threshold n < W.card) (hl : 100 ≤ n) (hu : n ≤ 299)
    (marks : StarLeaves.Marks F n g c x y) :
    (∑ i ∈ Icc 1 n, countAt F c i) ≤ early F c + StarEarly.tail n W.card g := by
  let J := (Icc 1 n).filter fun i => ¬ i ≤ 6
  let A := J.filter fun i => 0 < countAt F c i
  have he : (∑ i ∈ A, countAt F c i) = ∑ i ∈ J, countAt F c i := by
    apply sum_subset (filter_subset ..)
    intro i hi hn
    by_contra h
    exact hn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)
  have hs : A ⊆ (Icc 7 18).filter (fun i => i ∣ g) := by
    intro i hi
    obtain ⟨hj, hp⟩ := mem_filter.mp hi
    have hlo := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (visits_short w hm hl hu hp).1⟩, ?_⟩
    obtain ⟨S, hv⟩ := card_pos.mp (show 0 < (visitors F c i).card from hp)
    obtain ⟨ht, hn⟩ := mem_avoids.mp hv
    exact marks.step (mem_avoids.mpr ⟨step_sub Subset.rfl i ht, hn⟩)
      (byStep_line (F := F) Subset.rfl ht)
  have high : 3 ≤ W.card := by unfold threshold at hm; split at hm <;> omega
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (fun i => i ≤ 6), ← he]
  apply Nat.add_le_add
  · apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, hi'⟩
  exact (sum_le_sum fun i hi =>
    visit_fee w high (show 0 < i from lt_of_lt_of_le (by decide : 0 < 7)
      (mem_Icc.mp (mem_filter.mp (hs hi)).1).1)).trans (sum_le_sum_of_subset hs)

end
end Conjectures.Erdos272.Middle.StarEarly
