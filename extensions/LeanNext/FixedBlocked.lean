module

public import LeanNext.StarLowFixedCheck

/-! Fixed cost of a star on the short boards. Reserve the pairs of each
obstruction zone, subtracting the pairwise overlaps, and allow the full
triple correction. Every blocked step is charged to at least one of its
obstructing divisors. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBlocked
open Finset ReserveGrid PairBlockers StarNegative
open scoped Classical BigOperators
noncomputable section

variable {n m g A u i j k : ℕ} {B : Finset ℕ} {c : ℤ}

def rate (n m d : ℕ) := WorstPoint.capacity m ((n-1)/d) / 4

def total (n m i : ℕ) := ∑ t ∈ Icc 1 (limit n m / i), rate n m (i*t)

def overlaps (n : ℕ) (B : Finset ℕ) :=
  ∑ j ∈ B, ∑ i ∈ before B j, upper n (i*j)

def triples (n : ℕ) (B : Finset ℕ) :=
  ∑ k ∈ B, ∑ j ∈ before B k, ∑ i ∈ before B j,
    ((n-1)/(i*k)) * ((n-1)/(j*k))

def Paid (n m : ℕ) (B : Finset ℕ) : Prop :=
  21 * (∑ i ∈ B, total n m i) + 10 * overlaps n B + 20 * triples n B ≤
    10 * (∑ i ∈ B, low n i)

theorem cap (hm : 3 ≤ m) (cand : Candidate (limit n m) B) :
    blockedCap n m B ≤ ∑ i ∈ B, total n m i := by
  let V (i : ℕ) := (Icc 1 (limit n m / i)).image (fun t => i*t)
  let S := (Icc 1 n).filter (Blocked B)
  have visit : ∑ d ∈ S, rate n m d ≤
      ∑ d ∈ S, ∑ i ∈ B, if d ∈ V i then rate n m d else 0 := by
    apply sum_le_sum
    intro d hd
    obtain ⟨h, i, hi, hdv⟩ := mem_filter.mp hd
    have pd := (mem_Icc.mp h).1
    by_cases short : (n-1)/d + 1 < m
    · simp [rate, WorstPoint.capacity, short]
    have hlim : d ≤ limit n m := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le pd).mp (by omega)
    have hv : d ∈ V i := by
      obtain ⟨t, rfl⟩ := hdv
      have pi := (cand.range i hi).1
      have pt : 0 < t := by
        by_contra! hzero
        rw [show t = 0 by omega, Nat.mul_zero] at pd
        omega
      refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨pt,?_⟩,rfl⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by rwa [Nat.mul_comm])
    have ho := single_le_sum (f := fun j => if d ∈ V j then rate n m d else 0)
      (fun _ _ => Nat.zero_le _) hi
    rwa [ite_eq_left hv] at ho
  refine visit.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter]
  have hs : S.filter (fun d => d ∈ V i) ⊆ V i := fun _ hd => (mem_filter.mp hd).2
  refine (sum_le_sum_of_subset hs).trans ?_
  have pi := (cand.range i hi).1
  have inj : Set.InjOn (fun t : ℕ => i*t) (↑(Icc 1 (limit n m / i)) : Set ℕ) := by
    intro a _ b _ he
    exact mul_left_cancel₀ (show i ≠ 0 by omega) he
  unfold V
  rw [sum_image inj]
  exact le_rfl

theorem pair_cost (hc : c ∈ board n) (cand : Candidate (limit n m) B) :
    (∑ i ∈ B, low n i) ≤ 2 * (blockPool n c B).card + overlaps n B := by
  have lower : (∑ i ∈ B, low n i) ≤ 2 * ∑ i ∈ B, (pairs (zone n c i)).card := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => lower_zone hc ?_
    exact lt_of_lt_of_le (by decide : 0 < 2) (cand.range i hi).1
  have over : 2 * double n c B ≤ overlaps n B := by
    simp only [double, overlaps, mul_sum]
    refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
    obtain ⟨hi,lt⟩ := mem_filter.mp hi
    rw [leg_eq n c (cand.coprime i hi j hj lt.ne)]
    have := (cand.range i hi).1
    exact upper_zone hc (Nat.mul_pos (by omega) (by omega))
  have pooled := Nat.mul_le_mul_left 2 (bonferroni n c B)
  omega

theorem triple_cost (hc : c ∈ board n) (cand : Candidate (limit n m) B) :
    quota n c B ≤ triples n B := by
  have leg_le (a b : ℕ) (ha : a ∈ B) (hb : b ∈ B) (lt : a < b) :
      (leg n c a b).card ≤ (n-1)/(a*b) := by
    rw [leg_eq n c (cand.coprime a ha b hb lt.ne)]
    have := (cand.range a ha).1
    have pos : 0 < a*b := Nat.mul_pos (by omega) (by omega)
    exact (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact (zone_raw hc pos).1)
  unfold quota triples
  refine sum_le_sum fun k hk => sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  obtain ⟨hi,ij⟩ := mem_filter.mp hi
  obtain ⟨hj,jk⟩ := mem_filter.mp hj
  exact Nat.mul_le_mul (leg_le i k hi hk (ij.trans jk)) (leg_le j k hj hk jk)

theorem fixed (dom : StarLow.Domain n m g A B) (hw : u ≤ 105) (pay : Paid n m B) :
    StarLow.Fixed n m g A u B 0 := by
  intro c x y z h _ _
  have hpool := pair_cost h.point dom.candidates
  have hquota := triple_cost h.point dom.candidates
  have hcap := cap dom.high dom.candidates
  have cost := Nat.mul_le_mul hw ((min_le_left (blockedCap n m B)
    (StarLeaves.markedCost n m g x y z B)).trans hcap)
  have hc := Int.ofNat_le.mpr cost
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  unfold Paid at pay
  unfold StarLeaves.markedOverhead
  omega

private theorem take_min (h : B.Nonempty) :
    ∃ i C, B = insert i C ∧ i ∉ C ∧ ∀ j ∈ C, i < j := by
  obtain ⟨i,hi,least⟩ := exists_min_image B id h
  refine ⟨i,B.erase i,(insert_erase hi).symm,notMem_erase i B,?_⟩
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (least j hj) (Ne.symm hne)

theorem lists (hu : n ≤ 99) (small : (∏ i ∈ B, i) ≤ n-1)
    (cand : Candidate (limit n m) B) :
    B = ∅ ∨ (∃ i, B = {i}) ∨ (∃ i j, B = {i,j} ∧ i < j) ∨
      ∃ i j k, B = {i,j,k} ∧ i < j ∧ j < k := by
  by_cases h : B.Nonempty
  case neg => exact .inl (not_nonempty_iff_eq_empty.mp h)
  obtain ⟨i,C,rfl,hi,li⟩ := take_min h
  have lb := (cand.range i (mem_insert_self ..)).1
  by_cases hc : C.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hc]
    exact .inr (.inl ⟨i,rfl⟩)
  obtain ⟨j,D,rfl,hj,lj⟩ := take_min hc
  have ij := li j (mem_insert_self ..)
  by_cases hd : D.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hd]
    exact .inr (.inr (.inl ⟨i,j,rfl,ij⟩))
  obtain ⟨k,E,rfl,hk,lk⟩ := take_min hd
  have jk := lj k (mem_insert_self ..)
  by_cases he : E.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he]
    exact .inr (.inr (.inr ⟨i,j,k,rfl,ij,jk⟩))
  obtain ⟨l,F,rfl,hl,ll⟩ := take_min he
  have kl := lk l (mem_insert_self ..)
  rw [prod_insert hi,prod_insert hj,prod_insert hk,prod_insert hl] at small
  have pf : 0 < ∏ x ∈ F, x := prod_pos fun x hx => lt_of_le_of_lt (Nat.zero_le _) (ll x hx)
  have too : 2 * (3 * (4 * (5 * 1))) ≤ i * (j * (k * (l * (∏ x ∈ F, x)))) :=
    Nat.mul_le_mul lb (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) pf)))
  omega

theorem total_eq (n m i : ℕ) : total n m i = FixedNumbers.bill n m i := by
  unfold total FixedNumbers.bill
  generalize limit n m / i = t
  induction t with
  | zero => simp [FixedNumbers.part]
  | succ t ih => rw [sum_Icc_succ_top (by omega),ih,FixedNumbers.part,rate]

theorem filter_last (i j : ℕ) :
    ({i} : Finset ℕ).filter (fun x => x < j) = if i < j then {i} else ∅ := by
  ext x
  rw [mem_filter,mem_singleton]
  split
  next h =>
    rw [mem_singleton]
    exact ⟨And.left, fun he => ⟨he, he.symm ▸ h⟩⟩
  next h =>
    refine ⟨fun hx => ?_, fun he => (notMem_empty _ he).elim⟩
    obtain ⟨rfl,hx⟩ := hx
    exact (h hx).elim

theorem paid (hl : 84 ≤ n) (hu : n ≤ 99) (dom : StarLow.Domain n m g A B) :
    Paid n m B := by
  have cand := dom.candidates
  have size := dom.size
  have span := dom.span
  have pos := dom.step
  have small : (∏ i ∈ B, i) ≤ n-1 :=
    (Nat.le_of_dvd (by omega : 0 < g) dom.product).trans
      ((Nat.le_mul_of_pos_right g (by omega : 0 < A-1)).trans span)
  rcases lists hu small cand with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl,ij⟩ | ⟨i,j,k,rfl,ij,jk⟩
  · simp [Paid,overlaps,triples]
  · obtain ⟨hi,lim⟩ := cand.range i (mem_singleton_self _)
    simpa [Paid,overlaps,triples,before,filter_last,total_eq] using
      FixedNumbers.one hl hu dom.high dom.threshold hi lim
  · have hi := (cand.range i (mem_insert_self ..)).1
    have lim := (cand.range j (by simp)).2
    have prod : i*j ≤ n-1 := by simpa [ij.ne] using small
    simpa [Paid,overlaps,triples,before,filter_insert,filter_last,total_eq,ij.ne,ij,not_lt.mpr ij.le]
      using FixedNumbers.two hl hu dom.high dom.threshold hi ij prod lim
  have ik := ij.trans jk
  have memi : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have memj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have memk : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have hi := (cand.range i memi).1
  have lim := (cand.range k memk).2
  have prod : i*j*k ≤ n-1 := by simpa [ij.ne,ik.ne,jk.ne,Nat.mul_assoc] using small
  have checked := FixedNumbers.three hl hu dom.high dom.threshold hi ij jk prod lim
    (cand.coprime i memi j memj ij.ne) (cand.coprime i memi k memk ik.ne)
    (cand.coprime j memj k memk jk.ne)
  simpa [Paid,overlaps,triples,before,filter_insert,filter_last,total_eq,ij.ne,ik.ne,jk.ne,
    ij,ik,jk,not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le,Nat.add_assoc] using checked

/-- No positive fixed cost is needed for any admissible obstruction list
on these boards, uniformly in the centre and the chosen marks. -/
theorem bound (hl : 84 ≤ n) (hu : n ≤ 99) (dom : StarLow.Domain n m g A B)
    (hw : u ≤ 105) : StarLow.Fixed n m g A u B 0 :=
  fixed dom hw (paid hl hu dom)

end
end Conjectures.Erdos272.Middle.FixedBlocked
