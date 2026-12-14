module

public import LeanNext.ADMulti

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Use an arbitrary lower height for the blocked steps independently of
the first direct comparison. This permits the exact through rate at
height nine even when height eight needs a separate estimate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSmall
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n d k m q : ℕ} {c u : ℤ}

def total (n m a b : ℕ) := ∑ i ∈ Ico a b, StarEarly.fee n m i

def fits (q n m d : ℕ) : Prop :=
  q * (StarEarly.fee n m d + total n m (d+2) 7) ≤ 10 * low n d ∧
  q * total n m d 7 + 10 * upper n (d*(d+1)) ≤ 10 * (low n d + low n (d+1))

instance (q n m d : ℕ) : Decidable (fits q n m d) := by unfold fits; infer_instance

theorem visit_price (w : Witness F n c W) (hm : m ≤ W.card) (height : 2 ≤ m) (hd : 0 < d) :
    countAt F c d ≤ StarEarly.fee n m d := by
  have sub : visitors F c d ⊆ longProgressions F m d := by
    intro S hs
    obtain ⟨row,miss⟩ := mem_avoids.mp hs
    exact mem_filter.mpr ⟨row,hm.trans
      (w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d row,miss⟩))⟩
  apply (card_le_card sub).trans
  unfold StarEarly.fee
  have := step_capacity w height hd
  omega

theorem scaled (w : Witness F n c W) (hm : m ≤ W.card) (height : 2 ≤ m)
    (test : ∀ i, 2 ≤ i → i ≤ 6 → fits q n m i) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      q * (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 20 * (blockPool n c B).card := by
  have charge {A : Finset ℕ} {a : ℕ} (pos : 0 < a) (hs : A ⊆ Ico a 7) :
      (∑ i ∈ A, countAt F c i) ≤ total n m a 7 := by
    unfold total
    exact (sum_le_sum fun i hi => visit_price w hm height
      (lt_of_lt_of_le pos (mem_Ico.mp (hs hi)).1)).trans (sum_le_sum_of_subset hs)
  let A := StarEarly.outside F c
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (StarEarly.outside_obstruction (hs h)).2.2
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, witnessed _ (empty_subset _), no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : StarEarly.outside F c = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  obtain ⟨two,six,_⟩ := StarEarly.outside_obstruction hi
  have pos : 0 < i := by omega
  have rangeA : A ⊆ Ico i 7 := fun j hj =>
    mem_Ico.mpr ⟨least j hj, Nat.lt_succ_of_le (StarEarly.outside_obstruction hj).2.1⟩
  obtain ⟨single,both⟩ := test i two six
  by_cases step : i+1 ∈ A
  · have sub : ({i,i+1} : Finset ℕ) ⊆ A :=
      insert_subset hi (singleton_subset_iff.mpr step)
    refine ⟨{i,i+1}, witnessed _ sub, no_quota Subset.rfl n c, ?_⟩
    refine (Nat.mul_le_mul_left q (charge pos rangeA)).trans ?_
    have := double_pool w.point two six
    omega
  have sub : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
  refine ⟨{i}, witnessed _ (singleton_subset_iff.mpr hi), no_quota sub n c, ?_⟩
  have tail : A.erase i ⊆ Ico (i+2) 7 := by
    intro j hj
    obtain ⟨ne,jmem⟩ := mem_erase.mp hj
    have skip : j ≠ i+1 := fun eq => step (eq ▸ jmem)
    have := mem_Ico.mp (rangeA jmem)
    exact mem_Ico.mpr (by omega)
  have full := Nat.add_le_add (visit_price w hm height pos) (charge (by omega : 0 < i+2) tail)
  rw [add_sum_erase _ _ hi] at full
  refine ((Nat.mul_le_mul_left q full).trans single).trans ?_
  have near := lower_zone w.point pos
  have pool : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
    card_le_card (zone_pool (by simp))
  omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem paid : ∀ i ∈ range 16, ∀ d ∈ Icc 2 6, fits 23 (124+i) 9 d := by decide +kernel

theorem outside_nine (w : Witness F n c W) (hn : 124 ≤ n) (hu : n ≤ 139) (hm : 9 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  have check := paid (n-124) (mem_range.mpr (by omega))
  rw [show 124+(n-124) = n by omega] at check
  obtain ⟨B,ho,hq,cost⟩ := scaled (q := 23) w hm (by decide)
    (fun d lo hi => check d (mem_Icc.mpr ⟨lo,hi⟩))
  exact ⟨B,ho,hq,by omega⟩

theorem outside (w : Witness F n c W) (hn : 130 ≤ n) (hu : n ≤ 139) (hm : 9 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card :=
  outside_nine w (by omega) hu hm

def reduced (n h k d : ℕ) : ℕ :=
  if d = 5 ∨ d = 6 then 0 else ADMulti.price n h k d

def expense (n h k : ℕ) :=
  (∑ d ∈ Icc 1 n, ADMulti.rate k ((n-1)/d)) + ∑ d ∈ Icc 1 n, reduced n h k d

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 124 ≤ n) (hu : n ≤ 139)
    (hm : 9 ≤ W.card) (v : ADMulti.Valid F c k)
    (a : 5 ∉ StarEarly.active F c) (b : 6 ∉ StarEarly.active F c) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := outside_nine w hn hu hm
  refine ADMultiCharge.aggregateAt (ADMulti.rate k) w (by omega) (reduced n W.card k)
    ho hq reserve ?_ ?_
  · intro i hi
    have p := ADMulti.slot w hr (by omega) (by omega) (by omega) v B hi
    by_cases h : i ∈ StarEarly.active F c
    · have ne : ¬(i = 5 ∨ i = 6) := by
        rintro (rfl|rfl)
        · exact a h
        exact b h
      rwa [reduced,ite_eq_right ne]
    rw [ite_eq_right h] at p ⊢
    exact p
  intro i hi
  rw [reduced,ite_eq_right (by omega : ¬(i=5 ∨ i=6)),
    ADMulti.price,ite_eq_right (by omega : ¬i≤6)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

private def check (n k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate k ((n-1)/d)) n
  ADSharpHigh.test n 9 (base + ADFinal.total (reduced n 9 k) n) (n-4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem checked : ∀ i ∈ range 16, check (124+i) 0 = true ∧ check (124+i) 3 = true ∧
    check (124+i) 4 = true := by decide +kernel

theorem no_three_or_four (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 139) (hm : W.card = 9)
    (a : 5 ∉ StarEarly.active F c) (b : 6 ∉ StarEarly.active F c)
    (miss : 3 ∉ StarEarly.active F c ∨ 4 ∉ StarEarly.active F c) :
    F.card ≤ szabo n := by
  have pass := checked (n-124) (mem_range.mpr (by omega))
  rw [show 124+(n-124) = n by omega] at pass
  have close {i : ℕ} (val : ADMulti.Valid F c i) (ok : check n i = true) :
      F.card ≤ szabo n := by
    have cost := charge w hr hn hu (by omega) val a b
    rw [hm] at cost
    simp only [check,ADFinal.total_eq] at ok
    refine ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
      cost (CoreDivisors.price_lt w (by omega)) (by omega) ?_
    rw [hm]
    exact ADSharpHigh.test_ok ok
  by_cases active : (StarEarly.active F c).Nonempty
  case neg => exact close (.inl ⟨rfl,active⟩) pass.1
  rcases miss with h|h
  · exact close (.inr ⟨by decide,active,h⟩) pass.2.1
  exact close (.inr ⟨by decide,active,h⟩) pass.2.2

end
end Conjectures.Erdos272.Middle.ADSmall
