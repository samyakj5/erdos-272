module

public import LeanNext.ADNine

/-!
A deduction in the step-one term of the long-progression estimate.
An interval of length i+1 is determined by its left endpoint. It has
at most i+1 possible left endpoints relative to the common pivot and
at most n-i on the whole board. Missing lengths save the full smaller
number of endpoints in the sum defining the capacity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLongGap
open Finset WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {W : Block} {n k j : ℕ} {c p : ℤ}

def omitted (n j : ℕ) := ∑ i ∈ Icc (n-j) (n-1), spanCount (n-1) i

private theorem level (a : Holes.Atlas n G p) (i : ℕ) :
    (G.filter fun S => S.card = i+1).card ≤ spanCount (n-1) i := by
  let D := G.filter fun S => S.card = i+1
  have width (S : Block) (hs : S ∈ D) : hi S - lo S = (i:ℤ) := by
    obtain ⟨hg,he⟩ := mem_filter.mp hs
    have h := (a.line hg).width
    rw [Nat.cast_one,mul_one] at h
    omega
  have inj (S : Block) (hs : S ∈ D) (T : Block) (ht : T ∈ D)
      (he : lo S = lo T) : S = T := by
    have := width S hs
    have := width T ht
    exact (a.line (mem_filter.mp hs).1).ext (a.line (mem_filter.mp ht).1) he (by omega)
  have pivot : D.card ≤ (Icc (p-(i:ℤ)) p).card := by
    apply count_inj lo _ inj
    intro S hs
    have hc := a.centre (mem_filter.mp hs).1
    have := le_hi hc
    have := width S hs
    exact mem_Icc.mpr ⟨by omega,lo_le hc⟩
  have boardBound : D.card ≤ (Icc 1 ((n:ℤ)-i)).card := by
    apply count_inj lo _ inj
    intro S hs
    have hg := (mem_filter.mp hs).1
    have hl := mem_board.mp (a.inside hg (lo_mem (a.line hg).ne))
    have hr := mem_board.mp (a.inside hg (hi_mem (a.line hg).ne))
    have := width S hs
    exact mem_Icc.mpr (by omega)
  rw [Int.card_Icc] at pivot boardBound
  change D.card ≤ _
  unfold spanCount
  omega

private theorem ordinary_gap (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n)
    (hj : j ≤ n+1-k)
    (missing : ∀ S ∈ longProgressions F k 1, S.card ≤ n-j) :
    (longProgressions F k 1).card + omitted n j ≤ StarEarly.fee n k 1 := by
  let G := longProgressions F k 1
  have sub : G ⊆ ordinary F := filter_subset ..
  obtain ⟨p,a⟩ := Holes.atlas_of w.good w.inside (sub.trans (step_sub Subset.rfl 1))
    (fun _ hs => byStep_line (F := F) Subset.rfl (sub hs))
  let I := Icc (k-1) (n-1)
  let D (i : ℕ) := G.filter fun S => S.card = i+1
  have cover : G.card ≤ ∑ i ∈ I, (D i).card := by
    apply count_cover D
    intro S hs
    have low := (mem_filter.mp hs).2
    have high := missing S hs
    exact ⟨S.card-1,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,by omega⟩⟩
  have term (i : ℕ) (_ : i ∈ I) :
      (D i).card + (if n-j ≤ i then spanCount (n-1) i else 0) ≤ spanCount (n-1) i := by
    split
    next h =>
      have he : D i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        obtain ⟨hg,eq⟩ := mem_filter.mp hs
        have := missing S hg
        omega
      rw [he,card_empty,zero_add]
    rw [add_zero]
    exact level a i
  have sum := sum_le_sum term
  have subset : I.filter (fun i => n-j ≤ i) = Icc (n-j) (n-1) := by
    ext i
    simp only [I,mem_filter,mem_Icc]
    omega
  rw [sum_add_distrib,← sum_filter,subset] at sum
  have cap := (Nat.mul_le_mul_left 4
    ((Nat.add_le_add_right cover _).trans sum)).trans (interval_count (by omega : 1 ≤ k) (n-1))
  unfold StarEarly.fee
  rw [Nat.div_one]
  change G.card + (∑ i ∈ Icc (n-j) (n-1), spanCount (n-1) i) ≤ _
  omega

theorem exact_gap (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n) (j : ℕ)
    (hj : j ≤ n+1-k) (missing : ∀ S ∈ longProgressions F k 1, S.card ≤ n-j) :
    (regular F).card + omitted n j ≤ (smallProgressions F k).card + ADNine.longCost n k := by
  let I := Icc 1 ((n-1)/(k-1))
  have one : 1 ∈ I := by
    refine mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr ?_⟩
    omega
  have cover : (regular F).card ≤ (smallProgressions F k).card +
      ∑ d ∈ I, (longProgressions F k d).card := by
    let G := (regular F).filter fun S => k ≤ S.card
    have split : (regular F).card ≤ (smallProgressions F k).card + G.card := by
      apply count_union
      intro S hs
      rcases lt_or_ge S.card k with h|h
      · exact .inl (mem_filter.mpr ⟨hs,h⟩)
      exact .inr (mem_filter.mpr ⟨hs,h⟩)
    refine split.trans (Nat.add_le_add_left ?_ _)
    apply count_cover (longProgressions F k)
    intro S hs
    obtain ⟨hr,hsize⟩ := mem_filter.mp hs
    have line := (mem_regular.mp hr).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ hr))).2.2
    have top : step S ≤ (n-1)/(k-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right hsize 1)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,mem_filter.mpr ⟨mem_byStep.mpr ⟨hr,rfl⟩,hsize⟩⟩
  have cost : (∑ d ∈ I.erase 1, (longProgressions F k d).card) ≤
      ∑ d ∈ I.erase 1, StarEarly.fee n k d := by
    apply sum_le_sum
    intro d hd
    have h := step_capacity w hk (show 0 < d from (mem_Icc.mp (mem_erase.mp hd).2).1)
    unfold StarEarly.fee
    omega
  have first := ordinary_gap w hk hn hj missing
  rw [← sum_erase_add I _ one] at cover
  rw [ADNine.longCost,ADFinal.total_eq,← sum_erase_add I (StarEarly.fee n k) one]
  omega

theorem bound (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n) (j : ℕ)
    (hj : j ≤ n+1-k) (missing : ∀ S ∈ longProgressions F k 1, S.card ≤ n-j) :
    (regular F).card + j ≤ (smallProgressions F k).card + ADNine.longCost n k := by
  have low (i : ℕ) (hi : i ∈ Icc (n-j) (n-1)) : 1 ≤ spanCount (n-1) i := by
    have := mem_Icc.mp hi
    unfold spanCount
    omega
  have amount := sum_le_sum low
  rw [sum_const,smul_eq_mul,mul_one,Nat.card_Icc] at amount
  have price := exact_gap w hk hn j hj missing
  unfold omitted at price
  omega

theorem triangle (hn : 0 < n) (hj : 2*j ≤ n) :
    omitted n j = (j+1).choose 2 := by
  induction j with
  | zero =>
    rw [omitted,Nat.sub_zero,Icc_eq_empty_of_lt (by omega : n-1 < n),sum_empty]
    decide
  | succ j ih =>
    have split : Icc (n-(j+1)) (n-1) = insert (n-(j+1)) (Icc (n-j) (n-1)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have miss : n-(j+1) ∉ Icc (n-j) (n-1) := by rw [mem_Icc]; omega
    have size : spanCount (n-1) (n-(j+1)) = j+1 := by unfold spanCount; omega
    rw [omitted,split,sum_insert miss,size]
    change j+1 + omitted n j = (j+1+1).choose 2
    rw [ih (by omega),Nat.choose_succ_succ (j+1) 1,Nat.choose_one_right]

theorem tri (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n) (j : ℕ)
    (hj : 2*j ≤ n ∧ j ≤ n+1-k)
    (missing : ∀ S ∈ longProgressions F k 1, S.card ≤ n-j) :
    (regular F).card + (j+1).choose 2 ≤ (smallProgressions F k).card + ADNine.longCost n k := by
  have price := exact_gap w hk hn j hj.2 missing
  rwa [triangle (by omega) hj.1] at price

end
end Conjectures.Erdos272.Middle.ADLongGap
