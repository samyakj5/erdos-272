module

public import LeanNext.FixedBlocked
public import LeanNext.StarLowFixedCheckB

/-! With three obstruction moduli, every multiple of the product of
the first two has already been charged twice. Deduct one whole copy
of the capacity on these steps, including when the third modulus
also blocks the step. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBlockedLow
open Finset ReserveGrid PairBlockers StarNegative FixedBlocked
open scoped Classical BigOperators
noncomputable section

variable {n m g A u i j k : ℕ} {B : Finset ℕ}

def divisorsBill (n m i : ℕ) :=
  ∑ d ∈ (Icc 1 n).filter (fun d => i ∣ d), rate n m d

theorem all_multiples (n m : ℕ) (hi : 0 < i) :
    total n m i ≤ divisorsBill n m i := by
  let R := Icc 1 (limit n m / i)
  have inj : Set.InjOn (fun t : ℕ => i*t) (↑R : Set ℕ) := by
    intro a _ b _ he
    exact mul_left_cancel₀ hi.ne' he
  have sub : R.image (fun t => i*t) ⊆ (Icc 1 n).filter (fun d => i ∣ d) := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨pt,hm⟩ := mem_Icc.mp ht
    have lim : limit n m ≤ n := (Nat.div_le_self (n-1) (m-1)).trans (by omega)
    have mul := (Nat.le_div_iff_mul_le hi).mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hi pt, by rw [Nat.mul_comm]; exact mul.trans lim⟩,
      dvd_mul_right _ _⟩
  have h := sum_le_sum_of_subset (f := rate n m) sub
  rw [sum_image inj] at h
  exact h

theorem single (hm : 3 ≤ m) (cand : Candidate (limit n m) B) (hi : i ∈ B) :
    divisorsBill n m i ≤ total n m i := by
  have one : Candidate (limit n m) {i} := by
    constructor
    · simpa using cand.range i hi
    · simpa using cand.power i hi
    · simp
  have hs : (Icc 1 n).filter (Blocked {i}) = (Icc 1 n).filter (fun d => i ∣ d) := by
    ext d
    simp [Blocked]
  have bound := FixedBlocked.cap hm one
  rw [blockedCap,hs,sum_singleton] at bound
  exact bound

theorem overlap_credit (hm : 3 ≤ m) (cand : Candidate (limit n m) {i,j,k}) :
    blockedCap n m {i,j,k} + total n m (i*j) ≤
      total n m i + total n m j + total n m k := by
  have ci : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have cj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have ck : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have pi := (cand.range i ci).1
  have pj := (cand.range j cj).1
  refine le_trans (Nat.add_le_add_left (all_multiples n m
    (show 0 < i*j from Nat.mul_pos (by omega) (by omega))) _) ?_
  refine le_trans ?_ (Nat.add_le_add
    (Nat.add_le_add (single hm cand ci) (single hm cand cj)) (single hm cand ck))
  simp only [blockedCap,divisorsBill,rate,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  by_cases both : i*j ∣ d
  · have a : i ∣ d := dvd_of_mul_right_dvd both
    have b : j ∣ d := dvd_of_mul_left_dvd both
    rw [ite_eq_left both,ite_eq_left a,ite_eq_left b]
    split <;> omega
  rw [ite_eq_right both,add_zero]
  by_cases hd : Blocked {i,j,k} d
  · rw [ite_eq_left hd]
    have alt : i ∣ d ∨ j ∣ d ∨ k ∣ d := by simpa [Blocked] using hd
    rcases alt with a|b|e
    · rw [ite_eq_left a]
      omega
    · rw [ite_eq_left b]
      omega
    · rw [ite_eq_left e]
      omega
  rw [ite_eq_right hd]
  exact Nat.zero_le _

theorem three (hl : 72 ≤ n) (hu : n ≤ 83) (dom : StarLow.Domain n m g A {i,j,k})
    (hw : u ≤ 105) (ij : i < j) (jk : j < k) (hp : i*j*k ≤ n-1) :
    StarLow.Fixed n m g A u {i,j,k} 0 := by
  have cand := dom.candidates
  have ik := ij.trans jk
  have ci : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have cj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have ck : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have test := FixedNumbersB.three hl hu dom.high dom.threshold
    (cand.range i ci).1 ij jk hp (cand.range k ck).2
    (cand.coprime i ci j cj ij.ne) (cand.coprime i ci k ck ik.ne)
    (cand.coprime j cj k ck jk.ne)
  have credit := overlap_credit dom.high cand
  simp only [total_eq] at credit
  have pay : 21 * blockedCap n m {i,j,k} + 10 * overlaps n {i,j,k} +
      20 * triples n {i,j,k} ≤ 10 * (∑ a ∈ ({i,j,k} : Finset ℕ), low n a) := by
    simp [overlaps,triples,before,filter_insert,filter_last,ij.ne,ik.ne,jk.ne,
      ij,ik,jk,not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le]
    omega
  intro c x y z h _ _
  have hpool := pair_cost h.point cand
  have hquota := triple_cost h.point cand
  have cost := Nat.mul_le_mul hw (min_le_left (blockedCap n m {i,j,k})
    (StarLeaves.markedCost n m g x y z {i,j,k}))
  have hc := Int.ofNat_le.mpr cost
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  unfold StarLeaves.markedOverhead
  omega

theorem bound (hl : 72 ≤ n) (hu : n ≤ 99) (dom : StarLow.Domain n m g A B)
    (hw : u ≤ 105) : StarLow.Fixed n m g A u B 0 := by
  by_cases big : 84 ≤ n
  · exact FixedBlocked.bound big hu dom hw
  have lowN : n ≤ 83 := by omega
  have cand := dom.candidates
  have size := dom.size
  have span := dom.span
  have pos := dom.step
  have small : (∏ i ∈ B, i) ≤ n-1 :=
    (Nat.le_of_dvd (by omega : 0 < g) dom.product).trans
      ((Nat.le_mul_of_pos_right g (by omega : 0 < A-1)).trans span)
  rcases lists hu small cand with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl,ij⟩ | ⟨i,j,k,rfl,ij,jk⟩
  · exact fixed dom hw (by simp [Paid,overlaps,triples])
  · obtain ⟨hi,lim⟩ := cand.range i (mem_singleton_self _)
    apply fixed dom hw
    simpa [Paid,overlaps,triples,before,filter_last,total_eq] using
      FixedNumbersB.one hl lowN dom.high dom.threshold hi lim
  · have hi := (cand.range i (mem_insert_self ..)).1
    have lim := (cand.range j (by simp)).2
    have prod : i*j ≤ n-1 := by simpa [ij.ne] using small
    apply fixed dom hw
    simpa [Paid,overlaps,triples,before,filter_insert,filter_last,total_eq,ij.ne,ij,not_lt.mpr ij.le]
      using FixedNumbersB.two hl lowN dom.high dom.threshold hi ij prod lim
  apply three hl lowN dom hw ij jk
  simpa [ij.ne,(ij.trans jk).ne,jk.ne,Nat.mul_assoc] using small

end
end Conjectures.Erdos272.Middle.FixedBlockedLow
