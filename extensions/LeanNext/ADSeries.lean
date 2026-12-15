module

public import LeanNext.ADReachNext
public import LeanNext.ADOuter

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
eq:pairs-budget. Let the obstruction reserve extend beyond the six
steps where mixed prices are used. Preserve the excess charged to
the family, and allow individual upper bounds for outside visitors. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSeries
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n d i g z : ℕ} {c : ℤ} {B : Finset ℕ}

def Occupied (F : Family) (c : ℤ) (d : ℕ) : Prop :=
  Aligned F c d ∧ 0 < countAt F c d

def Vacant (F : Family) (c : ℤ) (g : ℕ) : Prop :=
  ∀ d ∈ Icc 7 g, ¬ Occupied F c d

def outside (F : Family) (c : ℤ) (g : ℕ) : Finset ℕ :=
  (Icc 1 g).filter fun d => ¬ Aligned F c d ∧ 0 < countAt F c d

theorem split_early (hg : 6 ≤ g) (vacant : Vacant F c g) :
    (∑ i ∈ StarEarly.active F c, countAt F c i) + (∑ i ∈ outside F c g, countAt F c i) = ∑ i ∈ Icc 1 g, countAt F c i := by
  let A := (Icc 1 g).filter fun i => 0 < countAt F c i
  have ha : StarEarly.active F c = A.filter (Aligned F c) := by
    ext i
    simp only [StarEarly.active, A, mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨l,h⟩,al,pos⟩
      exact ⟨⟨⟨l,by omega⟩,pos⟩,al⟩
    rintro ⟨⟨⟨l,h⟩,pos⟩,al⟩
    have top : i ≤ 6 := by
      by_contra! big
      exact vacant i (mem_Icc.mpr (by omega)) ⟨al,pos⟩
    exact ⟨⟨l,top⟩,al,pos⟩
  have hb : outside F c g = A.filter fun i => ¬ Aligned F c i := by
    ext i
    simp only [outside, A, mem_filter]
    tauto
  rw [ha, hb, sum_filter_add_sum_filter_not]
  apply sum_subset (filter_subset ..)
  intro i hi hn
  by_contra h
  exact hn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)

theorem outside_obstruction (hd : d ∈ outside F c g) :
    2 ≤ d ∧ d ≤ g ∧ Obstructed F c d := by
  obtain ⟨hr, ha, _⟩ := mem_filter.mp hd
  obtain ⟨hl, hu⟩ := mem_Icc.mp hr
  unfold Aligned at ha
  push Not at ha
  obtain ⟨S, hs, hmiss⟩ := ha
  have hne : d ≠ 1 := by rintro rfl; simp [OnGrid] at hmiss
  obtain ⟨ht, hstep⟩ := mem_byStep.mp hs
  exact ⟨by omega, hu, S, ht, by rw [hstep], hmiss⟩

def fits (n g z : ℕ) (pay : ℕ → ℕ) : Prop :=
  ∀ i ∈ Icc 2 g, 23*pay i ≤ 10*low n i + z ∧
    ∀ j ∈ Icc (i+1) g,
      23*(pay i + ∑ d ∈ Icc j g, pay d) + 10*upper n (Nat.lcm i j) ≤
        10*(low n i + low n j) + z

instance (n g z : ℕ) (pay : ℕ → ℕ) : Decidable (fits n g z pay) := by
  unfold fits
  infer_instance

theorem scaled (w : Witness F n c W) {pay : ℕ → ℕ}
    (cap : ∀ d ∈ outside F c g, countAt F c d ≤ pay d) (test : fits n g z pay) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ outside F c g, countAt F c i) ≤ 100*(blockPool n c B).card + 5*z := by
  let A := outside F c g
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (outside_obstruction (hs h)).2.2
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, witnessed _ (empty_subset _), no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : outside F c g = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  obtain ⟨two,six,_⟩ := outside_obstruction hi
  obtain ⟨single,both⟩ := test i (mem_Icc.mpr ⟨two,six⟩)
  have pos : 0 < i := by omega
  have first := cap i hi
  by_cases more : (A.erase i).Nonempty
  case neg =>
    have one : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
    refine ⟨{i},witnessed _ (singleton_subset_iff.mpr hi),no_quota one n c,?_⟩
    have eq : (∑ d ∈ A, countAt F c d) = countAt F c i := by
      rw [← add_sum_erase _ _ hi,not_nonempty_iff_eq_empty.mp more,sum_empty,Nat.add_zero]
    rw [eq]
    have near := lower_zone w.point pos
    have pool1 : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
      card_le_card (zone_pool (by simp))
    omega
  obtain ⟨j,hj,nextLeast⟩ := exists_min_image (A.erase i) id more
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  have lt : i < j := lt_of_le_of_ne (least j mem) ne.symm
  have six' := (outside_obstruction mem).2.1
  have sub : ({i,j} : Finset ℕ) ⊆ A := insert_subset hi (singleton_subset_iff.mpr mem)
  refine ⟨{i,j},witnessed _ sub,ADOuter.free n c i j,?_⟩
  change 115*(∑ d ∈ A, countAt F c d) ≤ 100*(blockPool n c {i,j}).card + 5*z
  have tail : A.erase i ⊆ Icc j g := fun d hd =>
    mem_Icc.mpr ⟨nextLeast d hd,
      (outside_obstruction (mem_erase.mp hd).2).2.1⟩
  have cost : (∑ d ∈ A.erase i, countAt F c d) ≤ ∑ d ∈ Icc j g, pay d := by
    refine le_trans ?_ (sum_le_sum_of_subset tail)
    exact sum_le_sum (fun d hd => cap d (mem_erase.mp hd).2)
  have full := Nat.add_le_add first cost
  rw [add_sum_erase _ _ hi] at full
  have bill := both j (mem_Icc.mpr ⟨lt,six'⟩)
  have := ADOuter.pool w.point pos (show 0 < j by omega)
  omega

set_option maxHeartbeats 1200000 in
theorem aggregateIndexed (Q : ℕ → ℕ → ℕ) (w : Witness F n c W) (hn : 100 ≤ n)
    (hg : 6 ≤ g) (room : g ≤ n) (vacant : Vacant F c g)
    (P : ℕ → ℕ) (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ outside F c g, countAt F c i) ≤ 100*(blockPool n c B).card + 5*z)
    (pick : ∀ d : ℕ, 0 < d → ADMultiCharge.SlotAt (Q d) F n c B d
      (if d ∈ StarEarly.active F c then P d else 0))
    (tail : ∀ i, g < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, Q i ((n-1)/i)) + (∑ i ∈ Icc 1 n, P i) + 5*z) := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + Q d ((n-1)/d) + (if d ∈ StarEarly.active F c then P d else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := pick d (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := StarEarly.active_live w hn ho
  have sums := sum_le_sum (s := live n B) fun i hi => (h i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at sums
  rw [ADLowCharge.selected_sum sub (countAt F c),ADLowCharge.selected_sum sub P] at sums
  have roots_eq : (∑ i ∈ live n B, (roots F c i).card) = ∑ i ∈ Icc 1 n, (roots F c i).card := by
    apply sum_subset (filter_subset ..)
    intro i hi absent
    have block : Blocked B i := by
      by_contra hbad
      exact absent (mem_filter.mpr ⟨hi,hbad⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho block ht).2 hc
  rw [roots_eq] at sums
  have pure : (∑ i ∈ live n B, Q i ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, Q i ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [hq,source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ StarEarly.active F c then P d else 0) ≤
        115*(if d ≤ g then countAt F c d else 0) + P d := by
    by_cases hd : d ≤ g
    · rw [ite_eq_left hd]
      split <;> omega
    have inactive : d ∉ StarEarly.active F c := fun ha =>
      hd (le_trans (mem_Icc.mp (mem_filter.mp ha).1).2 hg)
    rw [ite_eq_right inactive,ite_eq_right hd]
    have := tail d (by omega)
    omega
  have incl : StarEarly.active F c ⊆ Icc 1 n := sub.trans (filter_subset ..)
  have six : (Icc 1 n).filter (fun i => i ≤ g) = Icc 1 g := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have later := sum_le_sum all
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl,← sum_filter,six] at later
  have split := split_early hg vacant
  unfold countAt at sums later split reserve
  omega

end
end Conjectures.Erdos272.Middle.ADSeries
