module

public import LeanNext.ADLongGap

/-!
Missing board positions in the longest ordinary intervals. At a
fixed length i+1 reserve the largest left endpoint's remaining i
points. The other left endpoints are all smaller. Thus the number
of left endpoints on a board with r excluded points is at most
n-i-r, with truncated subtraction. The deduction sums to the
difference of two triangular numbers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLongGap
open Finset WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {W : Block} {n k j : ℕ} {c p : ℤ}

private def discount (n r j : ℕ) := ∑ i ∈ Icc (n-j) (n-1), min r (n-i)

private theorem discount_eq (n r j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    discount n r j = (j+1).choose 2 - (j-r+1).choose 2 := by
  induction j with
  | zero =>
    rw [discount,Nat.sub_zero,Icc_eq_empty_of_lt (by omega : n-1 < n),sum_empty,
      Nat.zero_sub,Nat.sub_self]
  | succ j ih =>
    have split : Icc (n-(j+1)) (n-1) = insert (n-(j+1)) (Icc (n-j) (n-1)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have miss : n-(j+1) ∉ Icc (n-j) (n-1) := by rw [mem_Icc]; omega
    rw [discount,split,sum_insert miss,show n-(n-(j+1)) = j+1 by omega]
    change min r (j+1) + discount n r j = (j+1+1).choose 2 - (j+1-r+1).choose 2
    have step (t : ℕ) : (t+1).choose 2 = t + t.choose 2 := by
      rw [Nat.choose_succ_succ t 1,Nat.choose_one_right]
    rw [ih (by omega),step (j+1)]
    by_cases small : j < r
    · rw [show j-r = 0 by omega,show j+1-r = 0 by omega]
      have zero : (0+1:ℕ).choose 2 = 0 := by decide
      omega
    have le := Nat.choose_le_choose 2 (show j-r+1 ≤ j+1 by omega)
    rw [show j+1-r+1 = j-r+1+1 by omega,step (j-r+1)]
    omega

private theorem compressed (a : Holes.Atlas n G p) (i : ℕ) (X : Block)
    (hx : X ⊆ board n) (miss : ∀ S ∈ G, S.card = i+1 → Disjoint S X) :
    (G.filter fun S => S.card = i+1).card ≤ min (i+1) (n-i-X.card) := by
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
  rw [Int.card_Icc] at pivot
  change D.card ≤ _
  refine le_min (by omega) ?_
  by_cases nonempty : D.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty]
    exact Nat.zero_le _
  obtain ⟨A,hA,top⟩ := exists_max_image D lo nonempty
  have sub (S : Block) (hs : S ∈ D) : S ⊆ board n \ X := by
    obtain ⟨hg,eq⟩ := mem_filter.mp hs
    intro z hz
    exact mem_sdiff.mpr ⟨a.inside hg hz,disjoint_left.mp (miss S hg eq) hz⟩
  have starts : D.image lo ⊆ board n \ X := by
    intro z hz
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
    exact sub S hs (lo_mem (a.line (mem_filter.mp hs).1).ne)
  have apart : Disjoint (D.image lo) (A.erase (lo A)) := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,inside⟩ := mem_erase.mp he
    exact ne (le_antisymm (top S hs) (lo_le inside))
  have price := card_le_card (union_subset starts ((erase_subset (lo A) A).trans (sub A hA)))
  have image : (D.image lo).card = D.card := by
    apply card_image_of_injOn
    intro S hs T ht eq
    exact inj S hs T ht eq
  rw [card_union_of_disjoint apart,image,card_erase_of_mem (lo_mem (a.line (mem_filter.mp hA).1).ne),
    (mem_filter.mp hA).2,card_sdiff_of_subset hx,card_board] at price
  have fit := card_le_card hx
  rw [card_board] at fit
  omega

private theorem compressed_gap (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n)
    (hj : 2*j ≤ n ∧ j ≤ n+1-k) (X : Block) (hx : X ⊆ board n)
    (missing : ∀ S ∈ longProgressions F k 1, n-j < S.card → Disjoint S X) :
    (longProgressions F k 1).card + discount n X.card j ≤ StarEarly.fee n k 1 := by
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
    have high := card_le_card (a.inside hs)
    rw [card_board] at high
    exact ⟨S.card-1,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,by omega⟩⟩
  have term (i : ℕ) (_ : i ∈ I) :
      (D i).card + (if n-j ≤ i then min X.card (n-i) else 0) ≤ spanCount (n-1) i := by
    unfold spanCount
    split
    next h =>
      have price := compressed a i X hx (fun S hs eq => missing S hs (by omega))
      change (G.filter fun S => S.card = i+1).card + _ ≤ _
      omega
    have price := compressed a i ∅ (empty_subset (board n))
      (fun _ _ _ => by simp)
    rw [card_empty] at price
    change (G.filter fun S => S.card = i+1).card + _ ≤ _
    omega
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
  change G.card + (∑ i ∈ Icc (n-j) (n-1), min X.card (n-i)) ≤ _
  omega

theorem compressed_bound (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n) (j : ℕ)
    (hj : 2*j ≤ n ∧ j ≤ n+1-k) (X : Block) (hx : X ⊆ board n)
    (missing : ∀ S ∈ longProgressions F k 1, n-j < S.card → Disjoint S X) :
    (regular F).card + ((j+1).choose 2 - (j-X.card+1).choose 2) ≤
      (smallProgressions F k).card + ADNine.longCost n k := by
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
  have first := compressed_gap w hk hn hj X hx missing
  rw [discount_eq n X.card j (by omega) (by omega)] at first
  rw [← sum_erase_add I _ one] at cover
  rw [ADNine.longCost,ADFinal.total_eq,← sum_erase_add I (StarEarly.fee n k) one]
  omega

theorem holes (w : Witness F n c W) (hk : 2 ≤ k) (hn : k ≤ n) (j : ℕ)
    (hj : 2*j ≤ n ∧ j ≤ n+1-k) (X : Block) (hx : X ⊆ board n) (hsize : X.card = 3)
    (missing : ∀ S ∈ longProgressions F k 1, n-j < S.card → Disjoint S X) :
    (regular F).card + ((j+1).choose 2 - (j-3+1).choose 2) ≤
      (smallProgressions F k).card + ADNine.longCost n k := by
  have price := compressed_bound w hk hn j hj X hx missing
  rwa [hsize] at price

end
end Conjectures.Erdos272.Middle.ADLongGap
