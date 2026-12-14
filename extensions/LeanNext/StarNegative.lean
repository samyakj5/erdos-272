module

public import LeanNext.StarNumerics
public import Conjectures.Erdos272.ReserveGridPure
public import Conjectures.Erdos272.ReserveGridZoneCost

/-!
The negative flag of pairs.tex 657–675. At most two consecutive
obstruction moduli are needed here. The associated blocked pairs
pay for every regular avoider at steps two through six. Larger steps
use the interval capacity, and all rooted grids use the pure rate
at multiplier 105. This avoids enumerating blocker subsets.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarNegative
open Finset WorstPoint ReserveGrid PairAggregate StarNumerics
open scoped Classical BigOperators

variable {n m i d a b : ℕ} {F : Family} {W : Block} {c : ℤ} {B : Finset ℕ}

/-- Capacity of the visiting rows after the direct cut. -/
def fee (n d : ℕ) := WorstPoint.capacity (threshold n + 1) ((n - 1) / d) / 4

def series (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => series n a j + fee n (a + j)

def band (n a b : ℕ) := series n a (b - a)

/-- Twice the number of pairs from a pool of w offsets. -/
def twice (w : ℕ) := w * (w - 1)
def low (n d : ℕ) := twice (n / d - 1)
def upper (n d : ℕ) := twice ((n - 1) / d)

def localCheck (n d : ℕ) : Prop :=
  21 * (fee n d + band n (d+2) 7) ≤ 10 * low n d ∧
  21 * band n d 7 + 10 * upper n (d * (d+1)) ≤ 10 * (low n d + low n (d+1))

instance (n d : ℕ) : Decidable (localCheck n d) := by unfold localCheck; infer_instance

def row (n : ℕ) : Bool :=
  decide ((n - 1) / threshold n ≤ 18 ∧
    2 * (11 * n) < 42 * ((n - 1) / 4 + 2) + twice (n - 1 - (1 + n / 2)) ∧
    2 * (11 * n + 21 * band n 7 19) <
      42 * ((n - 1) / 4 + 2) + twice (n - 1 - (1 + (n - 1) / 7)) ∧
    localCheck n 2 ∧ localCheck n 3 ∧ localCheck n 4 ∧ localCheck n 5 ∧ localCheck n 6)

def rows (start : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => row (start + j) && rows start j

section
set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

theorem rows100 : rows 100 50 = true := by decide +kernel
theorem rows150 : rows 150 50 = true := by decide +kernel
theorem rows200 : rows 200 50 = true := by decide +kernel
theorem rows250 : rows 250 50 = true := by decide +kernel

end

theorem rows_sound {start j : ℕ} (h : rows start j = true)
    (hl : start ≤ n) (hu : n < start + j) : row n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [rows, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : n ≤ start + j) with he | he
    · exact he.symm ▸ h.1
    exact ih h.2 he

theorem row_checked (hl : 100 ≤ n) (hu : n ≤ 299) : row n = true := by
  by_cases h1 : n < 150
  · exact rows_sound rows100 hl h1
  by_cases h2 : n < 200
  · exact rows_sound rows150 (by omega) h2
  by_cases h3 : n < 250
  · exact rows_sound rows200 (by omega) h3
  exact rows_sound rows250 (by omega) (by omega)

theorem series_eq (n a j : ℕ) : series n a j = ∑ d ∈ Ico a (a + j), fee n d := by
  induction j with
  | zero => simp [series]
  | succ j ih => rw [series, ← Nat.add_assoc, sum_Ico_succ_top (by omega), ih]

theorem band_eq (n a b : ℕ) : band n a b = ∑ d ∈ Ico a b, fee n d := by
  unfold band
  by_cases h : a ≤ b
  · rw [series_eq, Nat.add_sub_of_le h]
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a), series, Ico_eq_empty_of_le (by omega : b ≤ a),
    sum_empty]

theorem twice_eq (w : ℕ) : twice w = 2 * w.choose 2 := by
  have h := pairs_card (board w)
  rw [card_pairs, card_board] at h
  rw [twice, Nat.mul_sub, Nat.mul_one]
  omega

theorem row_bounds (hl : 100 ≤ n) (hu : n ≤ 299) :
    (n - 1) / threshold n ≤ 18 ∧
    11 * n < 21 * ((n - 1) / 4 + 2) + (n - 1 - (1 + n / 2)).choose 2 ∧
    11 * n + 21 * band n 7 19 <
      21 * ((n - 1) / 4 + 2) + (n - 1 - (1 + (n - 1) / 7)).choose 2 ∧
    ∀ d, 2 ≤ d → d ≤ 6 → localCheck n d := by
  have h := row_checked hl hu
  unfold row at h
  obtain ⟨ht, h1, h2, p2, p3, p4, p5, p6⟩ := of_decide_eq_true h
  rw [twice_eq] at h1 h2
  refine ⟨ht, by omega, by omega, ?_⟩
  intro d hd hd'
  interval_cases d <;> assumption

noncomputable section

private theorem pred_le {x y : ℕ} (h : x < y + 2) : x - 1 ≤ y := by omega

theorem lower_zone (hc : c ∈ board n) (hd : 0 < d) :
    low n d ≤ 2 * (pairs (zone n c d)).card := by
  rw [low, twice_eq, card_pairs, zone_size hc hd]
  apply Nat.mul_le_mul_left
  apply Nat.choose_le_choose
  let l := (c - 1).toNat
  let r := ((n : ℤ) - c).toNat
  change n / d - 1 ≤ l / d + r / d
  have he : n - 1 = l + r := by
    have := mem_board.mp hc
    unfold l r
    omega
  have hh : n < (l/d + r/d + 2) * d := by
    have h1 := Nat.lt_mul_div_succ l hd
    have h2 := Nat.lt_mul_div_succ r hd
    rw [Nat.mul_comm, show l/d + r/d + 2 = l/d + 1 + (r/d + 1) by omega, Nat.mul_add]
    omega
  exact pred_le ((Nat.div_lt_iff_lt_mul hd).mpr hh)

theorem upper_zone (hc : c ∈ board n) (hd : 0 < d) :
    2 * (pairs (zone n c d)).card ≤ upper n d := by
  rw [upper, twice_eq, card_pairs]
  apply Nat.mul_le_mul_left
  apply Nat.choose_le_choose
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.mul_comm]
  exact (zone_raw hc hd).1

theorem double_pool (hc : c ∈ board n) (h2 : 2 ≤ d) (h6 : d ≤ 6) :
    low n d + low n (d+1) ≤
      2 * (blockPool n c {d, d+1}).card + upper n (d * (d+1)) := by
  have hcop : Nat.Coprime d (d+1) := by interval_cases d <;> decide
  have hd : 0 < d := by omega
  have hl := lower_zone hc hd
  have hd' : 0 < d + 1 := by omega
  have hr := lower_zone hc hd'
  have hu := upper_zone hc (Nat.mul_pos hd hd')
  have hsub : pairs (zone n c d) ∪ pairs (zone n c (d+1)) ⊆ blockPool n c {d,d+1} :=
    union_subset (zone_pool (by simp)) (zone_pool (by simp))
  have h := card_union_add_card_inter (pairs (zone n c d)) (pairs (zone n c (d+1)))
  rw [← leg_pairs, leg_eq n c hcop] at h
  have := card_le_card hsub
  omega

/-- A list of at most two consecutive obstructions incurs no triple charge. -/
theorem no_quota (hs : B ⊆ {d, d+1}) (n : ℕ) (c : ℤ) : quota n c B = 0 := by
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
  simp only [mem_insert, mem_singleton] at h1 h2
  omega

def Negative (F : Family) (c : ℤ) : Prop :=
  ¬ ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty

def countAt (F : Family) (c : ℤ) (d : ℕ) : ℕ := (visitors F c d).card

theorem occupied (hn : Negative F c) (hd : 0 < countAt F c d) :
    2 ≤ d ∧ Obstructed F c d := by
  have ha : ¬ Aligned F c d := fun ha => hn ⟨d, ha, card_pos.mp hd⟩
  unfold Aligned at ha
  push Not at ha
  obtain ⟨S, hs, hmiss⟩ := ha
  have hp := (byStep_line (F := F) Subset.rfl hs).pos
  have hne : d ≠ 1 := by rintro rfl; simp [OnGrid] at hmiss
  obtain ⟨hr, hstep⟩ := mem_byStep.mp hs
  exact ⟨by omega, S, hr, by rw [hstep], hmiss⟩

theorem visit_bound (w : Witness F n c W) (hm : threshold n < W.card)
    (h1 : 1 ≤ threshold n) (hd : 0 < d) : countAt F c d ≤ fee n d := by
  have hs : visitors F c d ⊆ longProgressions F (threshold n + 1) d := by
    intro S he
    obtain ⟨ht, hn⟩ := mem_avoids.mp he
    have := w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d ht, hn⟩)
    exact mem_filter.mpr ⟨ht, by omega⟩
  apply (card_le_card hs).trans
  unfold fee
  have := step_capacity w (show 2 ≤ threshold n + 1 by omega) hd
  omega

private theorem cover {A C : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ A, 0 < f i → i ∈ C ∧ f i ≤ g i) :
    (∑ i ∈ A, f i) ≤ ∑ i ∈ C, g i := by
  let D := A.filter fun i => 0 < f i
  have he : (∑ i ∈ D, f i) = ∑ i ∈ A, f i := by
    apply sum_subset (filter_subset ..)
    intro i hi hn
    by_contra hne
    exact hn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hne⟩)
  have ha : ∀ i ∈ D, i ∈ C ∧ f i ≤ g i := fun i hi =>
    h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [← he]
  exact (sum_le_sum fun i hi => (ha i hi).2).trans
    (sum_le_sum_of_subset (show D ⊆ C from fun _ hi => (ha _ hi).1))

def early (F : Family) (c : ℤ) : ℕ := ∑ i ∈ Icc 1 6, countAt F c i

/-- Reserve the first occupied index below seven and also its successor
if occupied. The saving on these one or two grids covers all early rows. -/
theorem early_reserve (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hm : threshold n < W.card) (hn : Negative F c) :
    ∃ B, Witnessed F c B ∧ quota n c B = 0 ∧
      21 * early F c ≤ 20 * (blockPool n c B).card := by
  have h1 : 1 ≤ threshold n := by unfold threshold; split <;> omega
  let A := (Icc 1 6).filter fun i => 0 < countAt F c i
  by_cases he : A.Nonempty
  case neg =>
    have hz : early F c = 0 := by
      apply sum_eq_zero
      intro i hi
      by_contra h
      exact he ⟨i, mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩⟩
    exact ⟨∅, fun _ hi => (notMem_empty _ hi).elim, no_quota (d := 2) (empty_subset _) n c,
      by rw [hz, mul_zero]; exact Nat.zero_le _⟩
  obtain ⟨d, hd, hmin⟩ := exists_min_image A id he
  obtain ⟨hmem, hpos⟩ := mem_filter.mp hd
  obtain ⟨hd1, hd6⟩ := mem_Icc.mp hmem
  obtain ⟨hd2, ho⟩ := occupied hn hpos
  obtain ⟨hc1, hc2⟩ := (row_bounds hl hu).2.2.2 d hd2 hd6
  have hmin' (i : ℕ) (hi : i ∈ Icc 1 6) (h : 0 < countAt F c i) : d ≤ i :=
    hmin i (mem_filter.mpr ⟨hi, h⟩)
  by_cases hnext : 0 < countAt F c (d + 1)
  · have hob : Witnessed F c {d, d+1} := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ho
      exact (occupied hn hnext).2
    refine ⟨{d, d+1}, hob, no_quota Subset.rfl n c, ?_⟩
    have hv : early F c ≤ band n d 7 := by
      rw [band_eq]
      apply cover
      intro i hi h
      exact ⟨mem_Ico.mpr ⟨hmin' i hi h, Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩,
        visit_bound w hm h1 (mem_Icc.mp hi).1⟩
    have := double_pool w.point hd2 hd6
    omega
  have hob : Witnessed F c {d} := by
    intro i hi
    rwa [mem_singleton.mp hi]
  have hsub : ({d} : Finset ℕ) ⊆ {d, d+1} := singleton_subset_iff.mpr (by simp)
  refine ⟨{d}, hob, no_quota hsub n c, ?_⟩
  have hv : early F c ≤ fee n d + band n (d+2) 7 := by
    have htail : (∑ i ∈ (Icc 1 6).erase d, countAt F c i) ≤ band n (d+2) 7 := by
      rw [band_eq]
      apply cover
      intro i hi h
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have := hmin' i hi h
      have hne' : i ≠ d + 1 := by rintro rfl; exact hnext h
      exact ⟨mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩,
        visit_bound w hm h1 (mem_Icc.mp hi).1⟩
    unfold early
    rw [← add_sum_erase _ _ hmem]
    exact Nat.add_le_add (visit_bound w hm h1 hd1) htail
  have hzone := lower_zone w.point hd1
  have hp : (pairs (zone n c d)).card ≤ (blockPool n c {d}).card :=
    card_le_card (zone_pool (by simp))
  omega

theorem visits_short (w : Witness F n c W) (hm : threshold n < W.card)
    (hl : 100 ≤ n) (hu : n ≤ 299) (hpos : 0 < countAt F c d) :
    d ≤ 18 ∧ d * (W.card - 1) ≤ n - 1 := by
  obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (visitors F c d).card from hpos)
  obtain ⟨ht, hn⟩ := mem_avoids.mp hs
  have hv := w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d ht, hn⟩)
  have hline := byStep_line (F := F) Subset.rfl ht
  have hw := (hline.bounds (w.inside (step_sub Subset.rfl d ht))).2.2
  have hmul : d * (W.card - 1) ≤ n - 1 := by
    have := Nat.mul_le_mul_right d (Nat.sub_le_sub_right hv 1)
    rw [Nat.mul_comm]
    omega
  have h1 : 0 < threshold n := by unfold threshold; split <;> omega
  refine ⟨le_trans ?_ (row_bounds hl hu).1, hmul⟩
  exact (Nat.le_div_iff_mul_le h1).mpr ((Nat.mul_le_mul_left d (by omega)).trans hmul)

theorem visits_budget (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hm : threshold n < W.card) (hh : W.card ≤ 1 + n / 2) :
    11 * n + 21 * (∑ i ∈ Icc 1 n, countAt F c i) <
      21 * early F c + (21 * ((n-1)/4 + 2) + (n - 1 - W.card).choose 2) := by
  let I := Icc 1 n
  let J := I.filter fun i => ¬ i ≤ 6
  have he : (∑ i ∈ I, countAt F c i) ≤ early F c + ∑ i ∈ J, countAt F c i := by
    rw [← sum_filter_add_sum_filter_not I (fun i => i ≤ 6)]
    refine Nat.add_le_add ?_ le_rfl
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, hi'⟩
  change 11 * n + 21 * (∑ i ∈ I, countAt F c i) < _
  obtain ⟨_, hlow, htail, _⟩ := row_bounds hl hu
  by_cases h : W.card ≤ 1 + (n - 1) / 7
  · have hb : (∑ i ∈ J, countAt F c i) ≤ band n 7 19 := by
      rw [band_eq]
      apply cover
      intro i hi hpos
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      have := (visits_short w hm hl hu hpos).1
      have h1 : 1 ≤ threshold n := by unfold threshold; split <;> omega
      exact ⟨mem_Ico.mpr ⟨by omega, by omega⟩, visit_bound w hm h1 (mem_Icc.mp hi).1⟩
    have := Nat.choose_le_choose 2 (Nat.sub_le_sub_left h (n-1))
    omega
  have hz : (∑ i ∈ J, countAt F c i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    by_contra hne
    have hd := (visits_short w hm hl hu (Nat.pos_of_ne_zero hne)).2
    have hz := (Nat.mul_le_mul_right (W.card-1) (show 7 ≤ i by omega)).trans hd
    omega
  have := Nat.choose_le_choose 2 (Nat.sub_le_sub_left hh (n-1))
  omega

theorem through_reservations (w : Witness F n c W) (ho : Witnessed F c B) :
    ∃ K : ℕ → Pool, Legal n c B K ∧
      (∀ d ∈ live n B, PairCells.assigned F c B d (K d) = ∅) ∧
      21 * (∑ d ∈ Icc 1 n, (roots F c d).card) ≤
        20 * (∑ d ∈ live n B, (K d).card) + 11 * n := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      PairCells.assigned F c B d R = ∅ ∧
      21 * (roots F c d).card ≤ 20 * R.card + pureRate n d := by
    obtain ⟨l, r, hgrid, hwidth⟩ := root_bounds w.inside w.point d
    refine ⟨(bills (cells (roots F c d) c d) l r).image (expandPair c d), ?_⟩
    intro hd
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hs := pure_slot w.good w.inside c hd' l r
    refine ⟨hs.board, hs.label,
      Subset.antisymm (PairCells.assigned_sub hs) (empty_subset _), ?_⟩
    rw [card_image_of_injective _ (pair_inj c hd'), ← (roots_slice F c d).count]
    rcases hgrid with h | ⟨h, _, _⟩
    · exact pure_rate n d _ _ _ h hwidth
    rw [h, card_empty, mul_zero]
    exact Nat.zero_le _
  choose K h using one
  refine ⟨K, ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2.1⟩,
    fun d hd => (h d hd).2.2.1, ?_⟩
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
  have hv := sum_le_sum (s := live n B) fun d hd => (h d hd).2.2.2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, he] at hv
  have hfee : (∑ d ∈ live n B, pureRate n d) ≤ ∑ d ∈ Icc 1 n, pureRate n d :=
    sum_le_sum_of_subset (filter_subset ..)
  have := pure_rate_total n
  omega

/-- A bound at weights 20 and 21 for any list of witnessed divisors
with no triple charge. It remains valid if some aligned avoiders exist. -/
theorem weighted_through (w : Witness F n c W) (ho : Witnessed F c B)
    (hq : quota n c B = 0) :
    20 * (source F c).card + 21 * (regular F).card + 20 * (blockPool n c B).card ≤
      20 * (n - 1).choose 2 + 11 * n + 21 * (∑ d ∈ Icc 1 n, countAt F c d) := by
  obtain ⟨K, hk, he, hpay⟩ := through_reservations w ho
  have hc := global_count w.good w.inside w.point ho hk
  have hz : (∑ d ∈ live n B, (PairCells.assigned F c B d (K d)).card) = 0 :=
    sum_eq_zero fun d hd => by rw [he d hd, card_empty]
  rw [hz, hq] at hc
  have hs := steps_count w.inside
  simp_rw [← visitors_roots F c, sum_add_distrib] at hs
  unfold countAt
  omega

/-- For a star of at least two pairs this is the full negative-flag
case on the stated boards. No numerical hypothesis remains. -/
theorem negative (w : Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hn : Negative F c) : F.card ≤ szabo n := by
  by_contra! big
  have hm : threshold n < W.card := by
    by_contra! h
    exact big.not_ge (small_star w high many hu h)
  have hmany := many.trans (tiny_count w.good w.inside (through_sub F c) (star_through F c))
  have hr := ReducedPairs.regular_required w.good w.inside w.point big hmany
  obtain ⟨T, ht⟩ := card_pos.mp (show 0 < (regular (avoids F c)).card by omega)
  obtain ⟨ht, hap, hsize⟩ := mem_regular.mp ht
  obtain ⟨ht, hct⟩ := mem_avoids.mp ht
  have hav : (avoids (regular F) c).Nonempty :=
    ⟨T, mem_avoids.mpr ⟨mem_regular.mpr ⟨ht, hap, hsize⟩, hct⟩⟩
  have hh : W.card ≤ 1 + n / 2 := le_of_not_gt fun h =>
    hn (PairBlockers.positive_flag w.inside w.lower hav h)
  obtain ⟨B, ho, hq, hp⟩ := early_reserve w hl hu hm hn
  have hbudget := visits_budget w hl hu hm hh
  have hc := weighted_through w ho hq
  have hsub : tiny F ⊆ tiny (through F c) := by
    intro S hs
    obtain ⟨hs, hsmall⟩ := mem_tiny.mp hs
    refine mem_tiny.mpr ⟨mem_through.mpr ⟨hs, ?_⟩, hsmall⟩
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨hs, h⟩)
    omega
  have hs := (ReducedPairs.rooted_pairs w.good w.inside w.point big many).2
  have hfamily := family_count
    (show (tiny F).card + (crooked (avoids F c)).card + 1 ≤ n by
      have := card_le_card hsub
      omega)
  have hroot : (source F c).card + (n - 1 - W.card).choose 2 ≤ (n - 1).choose 2 :=
    PairRay.rooted w.good w.inside w.point w.misses
  have hbase := base_decomp w.point
  rw [links_card w.point, card_board] at hbase
  unfold szabo at big
  omega

end
end Conjectures.Erdos272.Middle.StarNegative
