module

public import LeanNext.FixedResidual
public import LeanNext.StarLowFixedCheckC

/-! The remaining fixed allowance for small avoidance minima. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedResidualLow
open Finset ReserveGrid PairBlockers
open scoped Classical BigOperators
noncomputable section

variable {n m g A u : ℕ} {B : Finset ℕ}

def allowance (m : ℕ) := if m = 3 then 260 else if m = 4 then 30 else 0

theorem allowance_div (m : ℕ) : allowance m / 5 = FixedNumbersC.bound m := by
  unfold allowance FixedNumbersC.bound
  split_ifs <;> decide

theorem amount_eq (n m g i j k : ℕ) :
    FixedMarks.amount n m g {i,j,k} = FixedNumbersC.bill n m g i j k := by
  rw [FixedNumbersC.bill_eq]
  unfold FixedMarks.amount
  refine sum_congr rfl fun d _ => ?_
  have hb : Blocked {i,j,k} d ↔ i ∣ d ∨ j ∣ d ∨ k ∣ d := by simp [Blocked]
  simp only [hb,FixedMarks.markedBill,FixedNumbersC.markedBill]

theorem payment (hl : 40 ≤ n) (hu : n ≤ 71) (dom : StarLow.Domain n m g A B) :
    FixedResidual.Paid n m g B (fun _ => 0) (allowance m) := by
  have cand := dom.candidates
  have size := dom.size
  have span := dom.span
  have pos := dom.step
  have hgp : 0 < g := by omega
  have hgn : g ≤ n-1 := (Nat.le_mul_of_pos_right g (by omega : 0 < A-1)).trans span
  have small := (Nat.le_of_dvd hgp dom.product).trans hgn
  rcases FixedBlocked.lists (by omega : n ≤ 99) small cand with
    rfl | ⟨i,rfl⟩ | ⟨i,j,rfl,ij⟩ | ⟨i,j,k,rfl,ij,jk⟩
  · exact FixedResidual.paid_empty ..
  · obtain ⟨hi,lim⟩ := cand.range i (mem_singleton_self _)
    have hd : i ∣ g := by simpa using dom.product
    have bill : FixedMarks.amount n m g {i} = FixedNumbersC.bill n m g i i i := by
      simpa using amount_eq n m g i i i
    apply FixedResidual.one
    rw [bill,add_zero,allowance_div]
    exact FixedNumbersC.one hl hu dom.high dom.threshold hgp hgn hi lim hd
  · have hi := (cand.range i (mem_insert_self ..)).1
    have lim := (cand.range j (by simp)).2
    have hd : i*j ∣ g := by simpa [ij.ne] using dom.product
    have bill : FixedMarks.amount n m g {i,j} = FixedNumbersC.bill n m g i j j := by
      simpa using amount_eq n m g i j j
    apply FixedResidual.two ij
    simp only [bill,add_zero,allowance_div]
    exact FixedNumbersC.two hl hu dom.high dom.threshold hgp hgn hi ij lim hd
      (cand.coprime i (by simp) j (by simp) ij.ne)
  have ik := ij.trans jk
  have ci : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have cj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have ck : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have hd : i*j*k ∣ g := by simpa [ij.ne,ik.ne,jk.ne,Nat.mul_assoc] using dom.product
  apply FixedResidual.three ij jk
  simp only [amount_eq,add_zero,allowance_div]
  exact FixedNumbersC.three hl hu dom.high dom.threshold hgp hgn (cand.range i ci).1
    ij jk (cand.range k ck).2 hd (cand.coprime i ci j cj ij.ne)
    (cand.coprime i ci k ck ik.ne) (cand.coprime j cj k ck jk.ne)

theorem bound (hl : 40 ≤ n) (hu : n ≤ 71) (dom : StarLow.Domain n m g A B)
    (hw : u ≤ 105) : StarLow.Fixed n m g A u B (allowance m : ℤ) := by
  simpa using FixedResidual.fixed dom hw (payment hl hu dom)

end
end Conjectures.Erdos272.Middle.FixedResidualLow
