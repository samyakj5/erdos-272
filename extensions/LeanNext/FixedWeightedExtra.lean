module

public import LeanNext.FixedWeightedLow
public import LeanNext.StarCFixedExtra

/-! Marked fixed costs below forty at weight 112. As before, a blocked
step dividing the gap is counted once, even when several obstruction
moduli divide it. The numerical check is in the original price units. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedWeightedExtra
open Finset ReserveGrid PairBlockers StarNegative
open FixedBlocked (overlaps triples pair_cost triple_cost filter_last)
open FixedMarks (amount)
open scoped Classical BigOperators
noncomputable section

variable {n m g A : ℕ} {B : Finset ℕ}

def Upper (n m g : ℕ) (B : Finset ℕ) : Prop :=
  112 * amount n m g B + 50 * overlaps n B + 100 * triples n B ≤
    50 * (∑ i ∈ B, low n i) + FixedNumbersExtra.bound m

theorem upper_check (hl : 22 ≤ n) (hu : n ≤ 39) (dom : StarLow.Domain n m g A B) :
    Upper n m g B := by
  have cand := dom.candidates
  have size := dom.size
  have span := dom.span
  have pos := dom.step
  have hgp : 0 < g := by omega
  have hgn : g ≤ n-1 := (Nat.le_mul_of_pos_right g (by omega : 0 < A-1)).trans span
  have small := (Nat.le_of_dvd hgp dom.product).trans hgn
  rcases FixedBlocked.lists (by omega : n ≤ 99) small cand with
    rfl | ⟨i,rfl⟩ | ⟨i,j,rfl,ij⟩ | ⟨i,j,k,rfl,ij,jk⟩
  · simp [Upper,amount,Blocked,overlaps,triples]
  · obtain ⟨hi,lim⟩ := cand.range i (mem_singleton_self _)
    have hd : i ∣ g := by simpa using dom.product
    have bill : amount n m g {i} = FixedNumbersC.bill n m g i i i := by
      simpa using FixedResidualLow.amount_eq n m g i i i
    simpa [Upper,bill,overlaps,triples,before,filter_last] using
      FixedNumbersExtra.one hl hu dom.high dom.threshold hgp hgn hi lim hd
  · have hi := (cand.range i (mem_insert_self ..)).1
    have lim := (cand.range j (by simp)).2
    have hd : i*j ∣ g := by simpa [ij.ne] using dom.product
    have bill : amount n m g {i,j} = FixedNumbersC.bill n m g i j j := by
      simpa using FixedResidualLow.amount_eq n m g i j j
    have check := FixedNumbersExtra.two hl hu dom.high dom.threshold hgp hgn hi ij lim hd
      (cand.coprime i (by simp) j (by simp) ij.ne)
    simpa [Upper,bill,overlaps,triples,before,filter_insert,filter_last,ij.ne,ij,
      not_lt.mpr ij.le] using check
  have ik := ij.trans jk
  have ci : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have cj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have ck : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have hd : i*j*k ∣ g := by simpa [ij.ne,ik.ne,jk.ne,Nat.mul_assoc] using dom.product
  have check := FixedNumbersExtra.three hl hu dom.high dom.threshold hgp hgn
    (cand.range i ci).1 ij jk (cand.range k ck).2 hd (cand.coprime i ci j cj ij.ne)
    (cand.coprime i ci k ck ik.ne) (cand.coprime j cj k ck jk.ne)
  simpa [Upper,FixedResidualLow.amount_eq,overlaps,triples,before,filter_insert,filter_last,
    ij.ne,ik.ne,jk.ne,ij,ik,jk,not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le,
    Nat.add_assoc] using check

theorem bound (hl : 22 ≤ n) (hu : n ≤ 39) (dom : StarLow.Domain n m g A B) :
    StarLow.Fixed n m g A 112 B (FixedWeightedLow.allowance m 112 : ℤ) := by
  have pay := upper_check hl hu dom
  have same : FixedNumbersExtra.bound m = FixedWeightedLow.allowance m 112 := by
    have hm := dom.high
    unfold FixedNumbersExtra.bound FixedWeightedLow.allowance
    split_ifs <;> omega
  unfold Upper at pay
  rw [same] at pay
  intro c x y z h _ _
  have hpool := pair_cost h.point dom.candidates
  have hquota := triple_cost h.point dom.candidates
  have hcap := FixedMarks.marked_bound h B z
  have cost := Nat.mul_le_mul_left 112 ((min_le_right (blockedCap n m B)
    (StarLeaves.markedCost n m g x y z B)).trans hcap)
  have hc := Int.ofNat_le.mpr cost
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  unfold StarLeaves.markedOverhead
  omega

end
end Conjectures.Erdos272.Middle.FixedWeightedExtra
