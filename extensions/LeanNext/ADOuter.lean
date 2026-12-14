module

public import LeanNext.ADSmall

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Reserve the first two actual obstruction steps, including when they
are nonconsecutive or noncoprime. The overlap has modulus their lcm.
No third obstruction is charged, so no triple correction is needed. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADOuter
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n i j m q : ℕ} {c : ℤ}

theorem overlap (n : ℕ) (c : ℤ) (i j : ℕ) :
    leg n c i j = zone n c (Nat.lcm i j) := by
  ext x
  simp only [leg,zone,mem_filter,Int.natCast_dvd]
  exact and_congr_right fun _ =>
    ⟨fun e => Nat.lcm_dvd e.1 e.2,fun e =>
      ⟨dvd_trans (Nat.dvd_lcm_left i j) e,dvd_trans (Nat.dvd_lcm_right i j) e⟩⟩

theorem pool (hc : c ∈ board n) (hi : 0 < i) (hj : 0 < j) :
    low n i + low n j ≤ 2*(blockPool n c {i,j}).card + upper n (Nat.lcm i j) := by
  have hl := lower_zone hc hi
  have hr := lower_zone hc hj
  have hu := upper_zone hc (Nat.lcm_pos hi hj)
  have sub : pairs (zone n c i) ∪ pairs (zone n c j) ⊆ blockPool n c {i,j} :=
    union_subset (zone_pool (by simp)) (zone_pool (by simp))
  have h := card_union_add_card_inter (pairs (zone n c i)) (pairs (zone n c j))
  rw [← leg_pairs, overlap] at h
  have := card_le_card sub
  omega

theorem free (n : ℕ) (c : ℤ) (i j : ℕ) : quota n c {i,j} = 0 := by
  unfold quota
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  apply sum_eq_zero
  intro s hs
  obtain ⟨hs,hsv⟩ := mem_filter.mp hs
  obtain ⟨hv,hvu⟩ := mem_filter.mp hv
  simp only [mem_insert,mem_singleton] at hs hv hu
  omega

def fits (q n m i : ℕ) : Prop :=
  q*StarEarly.fee n m i ≤ 10*low n i ∧
  ∀ j ∈ Icc (i+1) 6, q*(StarEarly.fee n m i + ADSmall.total n m j 7) +
      10*upper n (Nat.lcm i j) ≤ 10*(low n i + low n j)

instance (q n m i : ℕ) : Decidable (fits q n m i) := by unfold fits; infer_instance

theorem scaled (w : Witness F n c W) (hm : m ≤ W.card) (height : 2 ≤ m)
    (test : ∀ i ∈ Icc 2 6, fits q n m i) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      q*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 20*(blockPool n c B).card := by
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
  obtain ⟨single,both⟩ := test i (mem_Icc.mpr ⟨two,six⟩)
  have pos : 0 < i := by omega
  have first := ADSmall.visit_price w hm height pos
  by_cases more : (A.erase i).Nonempty
  case neg =>
    have one : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
    refine ⟨{i},witnessed _ (singleton_subset_iff.mpr hi),no_quota one n c,?_⟩
    have eq : (∑ d ∈ A, countAt F c d) = countAt F c i := by
      rw [← add_sum_erase _ _ hi,not_nonempty_iff_eq_empty.mp more,sum_empty,Nat.add_zero]
    rw [eq]
    refine ((Nat.mul_le_mul_left q first).trans single).trans ?_
    have near := lower_zone w.point pos
    have pool1 : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
      card_le_card (zone_pool (by simp))
    omega
  obtain ⟨j,hj,nextLeast⟩ := exists_min_image (A.erase i) id more
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  have lt : i < j := lt_of_le_of_ne (least j mem) ne.symm
  have six' := (StarEarly.outside_obstruction mem).2.1
  have sub : ({i,j} : Finset ℕ) ⊆ A := insert_subset hi (singleton_subset_iff.mpr mem)
  refine ⟨{i,j},witnessed _ sub,free n c i j,?_⟩
  have tail : A.erase i ⊆ Ico j 7 := fun d hd =>
    mem_Ico.mpr ⟨nextLeast d hd,Nat.lt_succ_of_le
      (StarEarly.outside_obstruction (mem_erase.mp hd).2).2.1⟩
  have cost : (∑ d ∈ A.erase i, countAt F c d) ≤ ADSmall.total n m j 7 := by
    unfold ADSmall.total
    refine le_trans ?_ (sum_le_sum_of_subset tail)
    apply sum_le_sum
    intro d hd
    have := (mem_Ico.mp (tail hd)).1
    exact ADSmall.visit_price w hm height (by omega)
  have full := Nat.add_le_add first cost
  rw [add_sum_erase _ _ hi] at full
  refine (Nat.mul_le_mul_left q full).trans ?_
  have bill := both j (mem_Icc.mpr ⟨lt,six'⟩)
  have := pool w.point pos (show 0 < j by omega)
  omega

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem first : ∀ a ∈ range 20, ∀ i ∈ Icc 2 6, fits 23 (100+a) 8 i := by
  decide +kernel
private theorem second : ∀ a ∈ range 20, ∀ i ∈ Icc 2 6, fits 23 (120+a) 8 i := by
  decide +kernel
end

theorem outside (w : Witness F n c W) (hn : 100 ≤ n) (hu : n ≤ 139) (hm : 8 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  have check : ∀ i ∈ Icc 2 6, fits 23 n 8 i := by
    by_cases small : n < 120
    · have h := first (n-100) (mem_range.mpr (by omega))
      rwa [show 100+(n-100)=n by omega] at h
    have h := second (n-120) (mem_range.mpr (by omega))
    rwa [show 120+(n-120)=n by omega] at h
  obtain ⟨B,ho,hq,cost⟩ := scaled w hm (by decide) check
  exact ⟨B,ho,hq,by omega⟩

end
end Conjectures.Erdos272.Middle.ADOuter
