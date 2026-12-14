module

public import LeanNext.ADLowerBlock

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long, equation eq:pairs-two.
For the first six steps, price unaligned visitors at a general multiple
of 1/20 of a reserved pair. On 160 through 219 the multiplier 23 gives
weight 115 against 100. Higher steps retain the actual minimum length.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMidBlock
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADBlock (price total total_eq visit_price)
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n q : ℕ} {c : ℤ}

/-- If the next step after the first obstruction is absent, omit it.
Otherwise use both obstructing zones, discounting their overlap. -/
def fits (q n d : ℕ) : Prop :=
  q * (price n d + total n (d+2) 7) ≤ 10 * low n d ∧
  q * total n d 7 + 10 * upper n (d*(d+1)) ≤ 10 * (low n d + low n (d+1))

instance (q n d : ℕ) : Decidable (fits q n d) := by unfold fits; infer_instance

def rowOK (n : ℕ) : Prop :=
  fits 23 n 2 ∧ fits 23 n 3 ∧ fits 23 n 4 ∧ fits 23 n 5 ∧ fits 23 n 6

instance (n : ℕ) : Decidable (rowOK n) := by unfold rowOK; infer_instance

section
set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

theorem rows_checked : ∀ i ∈ range 60, rowOK (160+i) := by decide +kernel

end

theorem parameters (hn : 160 ≤ n) (hu : n ≤ 219) :
    ∀ i, 2 ≤ i → i ≤ 6 → fits 23 n i := by
  have ok := rows_checked (n-160) (mem_range.mpr (by omega))
  rw [show 160+(n-160) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6⟩ := ok
  intro i lo hi
  interval_cases i <;> assumption

noncomputable section

theorem scaled (w : Witness F n c W) (hm : 4+(n-92)/12 < W.card)
    (test : ∀ i, 2 ≤ i → i ≤ 6 → fits q n i) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      q * (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 20 * (blockPool n c B).card := by
  have charge {A : Finset ℕ} {a : ℕ} (pos : 0 < a) (hs : A ⊆ Ico a 7) :
      (∑ i ∈ A, countAt F c i) ≤ total n a 7 := by
    rw [total_eq]
    exact (sum_le_sum fun i hi => visit_price w hm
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
  have full := Nat.add_le_add (visit_price w hm pos) (charge (by omega : 0 < i+2) tail)
  rw [add_sum_erase _ _ hi] at full
  refine ((Nat.mul_le_mul_left q full).trans single).trans ?_
  have near := lower_zone w.point pos
  have pool : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
    card_le_card (zone_pool (by simp))
  omega

theorem outside (w : Witness F n c W) (hn : 160 ≤ n) (hu : n ≤ 219)
    (hm : 4+(n-92)/12 < W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115 * (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤
        100 * (blockPool n c B).card := by
  obtain ⟨B,hB,empty,paid⟩ := scaled w hm (parameters hn hu)
  exact ⟨B,hB,empty,by omega⟩

theorem visits (w : Witness F n c W) (hn : 160 ≤ n) (hu : n ≤ 219)
    (hm : 4+(n-92)/12 < W.card) {d : ℕ} (hd : 0 < d) :
    countAt F c d ≤ StarEarly.fee n W.card d ∧ (0 < countAt F c d → d ≤ 18) := by
  refine ⟨StarEarly.visit_fee w (by omega) hd, ?_⟩
  intro pos
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c d).card from pos)
  obtain ⟨atStep,miss⟩ := mem_avoids.mp hs
  obtain ⟨reg,st⟩ := mem_byStep.mp atStep
  have bound := PairBlockers.visitor_step w.inside w.lower w.two (mem_avoids.mpr ⟨reg,miss⟩)
  rw [st] at bound
  have cutoff : PairBlockers.limit n W.card < 19 := by
    rw [PairBlockers.limit, Nat.div_lt_iff_lt_mul (by omega : 0 < W.card-1)]
    omega
  omega

end
end Conjectures.Erdos272.Middle.ADMidBlock
