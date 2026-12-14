module

public import LeanNext.PairAggregate
public import Conjectures.Erdos272.ReduceRegular24Area
public import Mathlib.Data.Nat.Factorization.Induction

/-!
The prime-power obstruction list M from pairs.tex 316–325 and 657–665.
The family fixes one list independent of the weights. Its members are
bounded, pairwise coprime prime powers, and their product divides every
gap between common leaves. All claims hold without a fixed step cutoff.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairBlockers
open Finset ReserveGrid PairAggregate
open scoped Classical BigOperators
noncomputable section

variable {n m d i j t σ : ℕ} {F : Family} {B : Finset ℕ} {c x y : ℤ} {S W : Block}

def Power (i : ℕ) : Prop := ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ i = p ^ k

theorem power_factor {z : ℕ} (hd : 0 < d) (hn : ¬ d ∣ z) :
    ∃ i, Power i ∧ i ∣ d ∧ ¬ i ∣ z := by
  induction d using Nat.recOnPrimePow with
  | zero => omega
  | one => exact (hn (one_dvd _)).elim
  | prime_pow_mul a p k hp hpa hk ih =>
    by_cases h : p ^ k ∣ z
    · have hna : ¬ a ∣ z := fun ha =>
        hn (((hp.coprime_iff_not_dvd.mpr hpa).pow_left k).mul_dvd_of_dvd_of_dvd h ha)
      obtain ⟨i, hi, hia, hiz⟩ := ih (Nat.pos_of_mul_pos_left hd) hna
      exact ⟨i, hi, dvd_mul_of_dvd_right hia _, hiz⟩
    exact ⟨p ^ k, ⟨p, k, hp, hk, rfl⟩, dvd_mul_right _ _, h⟩

theorem power_coprime (hi : Power i) (hj : Power j) (hij : ¬ i ∣ j) (hji : ¬ j ∣ i) :
    Nat.Coprime i j := by
  obtain ⟨p, k, hp, _, rfl⟩ := hi
  obtain ⟨q, l, hq, _, rfl⟩ := hj
  have hne : p ≠ q := by
    rintro rfl
    rcases le_total k l with h | h
    · exact hij ⟨p ^ (l - k), by rw [← pow_add, Nat.add_sub_of_le h]⟩
    exact hji ⟨p ^ (k - l), by rw [← pow_add, Nat.add_sub_of_le h]⟩
  exact (((Nat.coprime_primes hp hq).mpr hne).pow_left k).pow_right l

def limit (n m : ℕ) := (n - 1) / (m - 1)

def obstructing (F : Family) (c : ℤ) (t : ℕ) : Finset ℕ :=
  (Icc 2 t).filter fun i => Power i ∧ Obstructed F c i

/-- Retain only the first obstructing power of each prime. -/
def minimal (F : Family) (c : ℤ) (t : ℕ) : Finset ℕ :=
  (obstructing F c t).filter fun i => ∀ j ∈ obstructing F c t, j ∣ i → i ≤ j

structure Candidate (t : ℕ) (B : Finset ℕ) : Prop where
  range : ∀ i ∈ B, 2 ≤ i ∧ i ≤ t
  power : ∀ i ∈ B, Power i
  coprime : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Nat.Coprime i j

theorem witnessed (F : Family) (c : ℤ) (t : ℕ) : Witnessed F c (minimal F c t) :=
  fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2.2

theorem candidate (F : Family) (c : ℤ) (t : ℕ) : Candidate t (minimal F c t) := by
  have hp : ∀ i ∈ minimal F c t, Power i :=
    fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2.1
  refine ⟨fun _ hi => mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1, hp, ?_⟩
  intro i hi j hj he
  apply power_coprime (hp i hi) (hp j hj)
  · intro hd
    have hji := (mem_filter.mp hj).2 i (mem_filter.mp hi).1 hd
    have hj' := mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1
    exact he (le_antisymm (Nat.le_of_dvd (by omega) hd) hji)
  intro hd
  have hij := (mem_filter.mp hi).2 j (mem_filter.mp hj).1 hd
  have hi' := mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1
  exact he (le_antisymm hij (Nat.le_of_dvd (by omega) hd))

theorem visitor_step (hb : Inside n F) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (h2 : 2 ≤ m) (hs : S ∈ avoids (regular F) c) : step S ≤ limit n m := by
  obtain ⟨hr, hc⟩ := mem_avoids.mp hs
  obtain ⟨hsf, hap, _⟩ := mem_regular.mp hr
  have hsize := hm S (mem_avoids.mpr ⟨hsf, hc⟩)
  have hw := (hap.line.bounds (hb hsf)).2.2
  have hmul := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right hsize 1)
  apply (Nat.le_div_iff_mul_le (show 0 < m - 1 by omega)).mpr
  rw [Nat.mul_comm]
  omega

theorem obstruction_blocks (ho : Obstructed F c d) (hd : 0 < d) (ht : d ≤ t) :
    Blocked (minimal F c t) d := by
  obtain ⟨S, hs, hstep, hn⟩ := ho
  obtain ⟨i, hi, hid, hiz⟩ := power_factor (z := (lo S - c).natAbs) hd
    (fun h => hn (Int.natCast_dvd.mpr h))
  have hlo : 2 ≤ i := by
    have := Nat.pos_of_dvd_of_pos hid hd
    have h1 : i ≠ 1 := by rintro rfl; exact hiz (one_dvd _)
    omega
  have hio : i ∈ obstructing F c t := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hlo, (Nat.le_of_dvd hd hid).trans ht⟩, hi, S, hs,
      dvd_trans hid hstep, fun h => hiz (Int.natCast_dvd.mp h)⟩
  let D := (obstructing F c t).filter fun j => j ∣ d
  have hne : D.Nonempty := ⟨i, mem_filter.mpr ⟨hio, hid⟩⟩
  obtain ⟨k, hk, hmin⟩ := exists_min_image D id hne
  obtain ⟨hko, hkd⟩ := mem_filter.mp hk
  refine ⟨k, mem_filter.mpr ⟨hko, ?_⟩, hkd⟩
  exact fun j hj hjk => hmin j (mem_filter.mpr ⟨hj, dvd_trans hjk hkd⟩)

/-- Every unaligned step is blocked by one of the listed powers. -/
theorem unaligned_blocked (hf : Good F) (hb : Inside n F)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (h2 : 2 ≤ m) (ha : ¬ Aligned F c d) :
    Blocked (minimal F c (limit n m)) d := by
  have h := ha
  unfold Aligned at h
  push Not at h
  obtain ⟨S, hs, hn⟩ := h
  obtain ⟨hr, hstep⟩ := mem_byStep.mp hs
  have ht := visitor_step hb hm h2 (mem_avoids.mpr ⟨hr, not_aligned hf ha hs⟩)
  rw [hstep] at ht
  exact obstruction_blocks ⟨S, hr, by rw [hstep], hn⟩
    (byStep_line (F := F) Subset.rfl hs).pos ht

theorem live_aligned (hf : Good F) (hb : Inside n F)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (h2 : 2 ≤ m) :
    ∀ d ∈ live n (minimal F c (limit n m)), Aligned F c d := by
  intro d hd
  by_contra h
  exact (mem_filter.mp hd).2 (unaligned_blocked hf hb hm h2 h)

/-- Conversely, at a blocked step every regular row avoids the
centre and is unaligned. This direction works for any witnessed list. -/
theorem blocked_row (hf : Good F) (ho : Witnessed F c B)
    (hd : Blocked B d) (hs : S ∈ byStep (regular F) d) : ¬ OnGrid S c d ∧ c ∉ S := by
  obtain ⟨i, hi, hid⟩ := hd
  obtain ⟨T, ht, hw⟩ := (ho i hi).witness
  have L := byStep_line (F := F) Subset.rfl hs
  obtain ⟨x, hx, hx'⟩ := hf.hits (step_sub Subset.rfl _ hs) ht L.ne
  have hn : ¬ OnGrid S c d := fun h =>
    hw x hx' (dvd_trans (Int.natCast_dvd_natCast.mpr hid) (h.divides L hx))
  exact ⟨hn, fun hc => hn (L.divides hc (lo_mem L.ne))⟩

/-- The negative flag requires a nonempty list if regular avoiders exist. -/
theorem negative_flag (hf : Good F) (hb : Inside n F) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (h2 : 2 ≤ m) (hne : (avoids (regular F) c).Nonempty)
    (hn : ¬ ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty) :
    (minimal F c (limit n m)).Nonempty := by
  obtain ⟨S, hs⟩ := hne
  obtain ⟨hr, hc⟩ := mem_avoids.mp hs
  have hna : ¬ Aligned F c (step S) := fun ha =>
    hn ⟨step S, ha, S, mem_avoids.mpr ⟨mem_byStep.mpr ⟨hr, rfl⟩, hc⟩⟩
  obtain ⟨i, hi, _⟩ := unaligned_blocked hf hb hm h2 hna
  exact ⟨i, hi⟩

theorem positive_flag (hb : Inside n F) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (hne : (avoids (regular F) c).Nonempty) (hhigh : 1 + n / 2 < m) :
    ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty := by
  obtain ⟨S, hs⟩ := hne
  obtain ⟨hr, hc⟩ := mem_avoids.mp hs
  obtain ⟨hsf, hap, _⟩ := mem_regular.mp hr
  have hw := (hap.line.bounds (hb hsf)).2.2
  have hsize := hm S (mem_avoids.mpr ⟨hsf, hc⟩)
  have hd : step S = 1 := by
    have := hap.line.pos
    by_contra h
    have := Nat.mul_le_mul_left (S.card - 1) (show 2 ≤ step S by omega)
    omega
  exact ⟨1, fun _ _ => by simp [OnGrid], S, mem_avoids.mpr ⟨mem_byStep.mpr ⟨hr, hd⟩, hc⟩⟩

private theorem coprime_prod (h : ∀ i ∈ B, Nat.Coprime j i) :
    Nat.Coprime j (∏ i ∈ B, i) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul_right (ih fun a ha => h a (mem_insert_of_mem ha))

private theorem prod_divides {z : ℕ} (h : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Nat.Coprime i j)
    (hd : ∀ i ∈ B, i ∣ z) : (∏ i ∈ B, i) ∣ z := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [prod_insert hi]
    have hc : Nat.Coprime i (∏ j ∈ B, j) := by
      apply coprime_prod
      intro j hj
      exact h i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    apply hc.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self ..))
    exact ih (fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (fun a ha => hd a (mem_insert_of_mem ha))

theorem leaf_gap (ho : Witnessed F c B) (ht : Candidate t B)
    (hx : x ∈ available F c n) (hy : y ∈ available F c n) :
    (∏ i ∈ B, i) ∣ (y - x).natAbs := by
  apply prod_divides ht.coprime
  intro i hi
  obtain ⟨S, hs, hd, hn⟩ := ho i hi
  obtain ⟨hsf, hap, _⟩ := mem_regular.mp hs
  have hdiv := Int.natCast_dvd_natCast.mpr hd
  have hc : c ∉ S := fun h => hn (dvd_trans hdiv (hap.line.divides h (lo_mem hap.ne)))
  have hv := mem_avoids.mpr ⟨hsf, hc⟩
  exact Int.natCast_dvd.mp (dvd_trans hdiv
    (hap.line.divides ((mem_available.mp hx).2 S hv) ((mem_available.mp hy).2 S hv)))

/-- The product restriction of pairs.tex 665 holds for any two
distinct available leaves, including ones whose pairs are absent. -/
theorem product_limit (hf : Good F) (hb : Inside n F) (ho : Witnessed F c B)
    (ht : Candidate t B) (hs : 2 ≤ (tiny (through F c)).card) :
    (∏ i ∈ B, i) ≤ n - 1 := by
  have hmany : 1 < (available F c n).card :=
    hs.trans (tiny_count hf hb (through_sub F c) (star_through F c))
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hmany
  have h1 := mem_board.mp (mem_available.mp hx).1
  have h2 := mem_board.mp (mem_available.mp hy).1
  exact (Nat.le_of_dvd (show 0 < (y - x).natAbs by omega)
    (leaf_gap ho ht hx hy)).trans (by omega)

/-- The count V on blocked steps uses the minimum m even when
the regular rows through the centre can be shorter. -/
def blockedCap (n m : ℕ) (B : Finset ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 n).filter (Blocked B), WorstPoint.capacity m ((n - 1) / d) / 4

theorem blocked_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (h1 : 1 ≤ m) (ho : Witnessed F c B) :
    blockedRows F n B ≤ blockedCap n m B := by
  unfold blockedRows blockedCap
  apply sum_le_sum
  intro d hd
  obtain ⟨hd, hblock⟩ := mem_filter.mp hd
  by_cases he : (byStep (regular F) d).Nonempty
  · obtain ⟨a, ha⟩ := byStep_anchor hf Subset.rfl he
    have hb' : Inside ((n - 1) + 1) (byStep (regular F) d) := by
      rw [Nat.sub_add_cancel (show 1 ≤ n by have := mem_board.mp hc; omega)]
      exact hb.sub (step_sub Subset.rfl _)
    have h := WorstPoint.pivot_length ha hb' (mem_Icc.mp hd).1 h1
      (fun S hs => hm S (mem_avoids.mpr
        ⟨step_sub Subset.rfl d hs, (blocked_row hf ho hblock hs).2⟩))
    omega
  rw [not_nonempty_iff_eq_empty.mp he, card_empty]
  exact Nat.zero_le _

def overhead (n m u : ℕ) (c : ℤ) (B : Finset ℕ) : ℤ :=
  100 * ((quota n c B : ℤ) - (blockPool n c B).card) + (u : ℤ) * blockedCap n m B

/-- The test is now independent of F. The only parameters from the
family are the centre, the minimum, the tiny-row count and the saving σ. -/
def Checks (n m s σ : ℕ) (c : ℤ) : Prop :=
  ∀ B, Candidate (limit n m) B → (2 ≤ s → (∏ i ∈ B, i) ≤ n - 1) →
    ∀ P : ℤ, 1 ≤ P → P ≤ (n : ℤ) - c - m + 1 →
      ∃ u : ℕ, 100 ≤ u ∧ ∃ cap : ℕ → ℤ,
        (∀ d ∈ live n B, StepBound n m d u c P B (cap d)) ∧
        overhead n m u c B + (∑ d ∈ live n B, cap d) < target n m u σ

/-- Discharge all obstruction, step-alignment and blocked-row hypotheses
of the pivoted budget test using only the numerical ranges above. -/
theorem checks_suffice (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hw : W ∈ avoids F c) (h3 : 3 ≤ W.card)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hσ : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (hr : Right F c) (hex : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty)
    (checks : Checks n W.card (tiny (through F c)).card σ c) :
    F.card ≤ szabo n := by
  have ho := witnessed F c (limit n W.card)
  have ht := candidate F c (limit n W.card)
  have ha := live_aligned hf hb hm (by omega)
  apply pivot_test hf hb hc hw h3 hm hσ hr hex ho ha
  intro P hP htop
  obtain ⟨u, hu, cap, hcap, hcost⟩ :=
    checks _ ht (product_limit hf hb ho ht) P hP htop
  refine ⟨u, hu, cap, hcap, lt_of_le_of_lt ?_ hcost⟩
  have h := blocked_bound hf hb hc hm (by omega) ho
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg u))) le_rfl

end
end Conjectures.Erdos272.Middle.PairBlockers
