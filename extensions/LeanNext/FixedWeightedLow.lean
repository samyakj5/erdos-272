module

public import LeanNext.FixedResidualLow
public import LeanNext.StarLowFixedCheckC120

/-! Interpolate the two endpoint checks on a fixed obstruction list.
After moving the constant part of the allowance across the inequality,
both sides are affine in the multiplier. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedWeightedLow
open Finset ReserveGrid PairBlockers StarNegative
open FixedBlocked (overlaps triples pair_cost triple_cost filter_last)
open FixedMarks (amount)
open scoped Classical BigOperators
noncomputable section

variable {n m g A u : ℕ} {B : Finset ℕ}

def allowance (m u : ℕ) := if m = 3 then 12*u-1000 else if m = 4 then 6*u-600 else 0

def Upper (n m g : ℕ) (B : Finset ℕ) : Prop :=
  24 * amount n m g B + 10 * overlaps n B + 20 * triples n B ≤
    10 * (∑ i ∈ B, low n i) + FixedNumbersC120.bound m

theorem upper_check (hl : 40 ≤ n) (hu : n ≤ 52) (dom : StarLow.Domain n m g A B) :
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
      FixedNumbersC120.one hl hu dom.high dom.threshold hgp hgn hi lim hd
  · have hi := (cand.range i (mem_insert_self ..)).1
    have lim := (cand.range j (by simp)).2
    have hd : i*j ∣ g := by simpa [ij.ne] using dom.product
    have bill : amount n m g {i,j} = FixedNumbersC.bill n m g i j j := by
      simpa using FixedResidualLow.amount_eq n m g i j j
    have check := FixedNumbersC120.two hl hu dom.high dom.threshold hgp hgn hi ij lim hd
      (cand.coprime i (by simp) j (by simp) ij.ne)
    simpa [Upper,bill,overlaps,triples,before,filter_insert,filter_last,ij.ne,ij,
      not_lt.mpr ij.le] using check
  have ik := ij.trans jk
  have ci : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have cj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have ck : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have hd : i*j*k ∣ g := by simpa [ij.ne,ik.ne,jk.ne,Nat.mul_assoc] using dom.product
  have check := FixedNumbersC120.three hl hu dom.high dom.threshold hgp hgn
    (cand.range i ci).1 ij jk (cand.range k ck).2 hd (cand.coprime i ci j cj ij.ne)
    (cand.coprime i ci k ck ik.ne) (cand.coprime j cj k ck jk.ne)
  simpa [Upper,FixedResidualLow.amount_eq,overlaps,triples,before,filter_insert,filter_last,
    ij.ne,ik.ne,jk.ne,ij,ik,jk,not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le,
    Nat.add_assoc] using check

theorem between {a b y t : ℕ} (wl : 105 ≤ u) (wu : u ≤ 120)
    (lo : 105*a + y ≤ t + 105*b) (hi : 120*a + y ≤ t + 120*b) :
    u*a + y ≤ t + u*b := by
  rcases le_total a b with h|h
  · have cross := Nat.mul_le_mul_left (u-105) h
    rw [Nat.sub_mul,Nat.sub_mul] at cross
    have ca := Nat.mul_le_mul_right a wl
    have cb := Nat.mul_le_mul_right b wl
    omega
  have cross := Nat.mul_le_mul_left (120-u) h
  rw [Nat.sub_mul,Nat.sub_mul] at cross
  have ca := Nat.mul_le_mul_right a wu
  have cb := Nat.mul_le_mul_right b wu
  omega

theorem weighted (hl : 40 ≤ n) (hu : n ≤ 52) (dom : StarLow.Domain n m g A B)
    (wl : 105 ≤ u) (wu : u ≤ 120) :
    u * amount n m g B + 50 * overlaps n B + 100 * triples n B ≤
      50 * (∑ i ∈ B, low n i) + allowance m u := by
  have lo := FixedResidualLow.payment hl (by omega) dom
  have hi := upper_check hl hu dom
  unfold FixedResidual.Paid FixedResidualLow.allowance at lo
  simp only [sum_const_zero,add_zero] at lo
  unfold Upper FixedNumbersC120.bound at hi
  unfold allowance
  by_cases h3 : m = 3
  · rw [ite_eq_left h3] at lo hi ⊢
    have test := between (a := amount n m g B) (b := 12)
      (y := 50 * overlaps n B + 100 * triples n B + 1000)
      (t := 50 * (∑ i ∈ B, low n i)) wl wu (by omega) (by omega)
    omega
  rw [ite_eq_right h3] at lo hi ⊢
  by_cases h4 : m = 4
  · rw [ite_eq_left h4] at lo hi ⊢
    have test := between (a := amount n m g B) (b := 6)
      (y := 50 * overlaps n B + 100 * triples n B + 600)
      (t := 50 * (∑ i ∈ B, low n i)) wl wu (by omega) (by omega)
    omega
  rw [ite_eq_right h4] at hi ⊢
  have := Nat.mul_le_mul_right (amount n m g B) wu
  omega

theorem bound (hl : 40 ≤ n) (hu : n ≤ 52) (dom : StarLow.Domain n m g A B)
    (wl : 105 ≤ u) (wu : u ≤ 120) :
    StarLow.Fixed n m g A u B (allowance m u : ℤ) := by
  have pay := weighted hl hu dom wl wu
  intro c x y z h _ _
  have hpool := pair_cost h.point dom.candidates
  have hquota := triple_cost h.point dom.candidates
  have hcap := FixedMarks.marked_bound h B z
  have cost := Nat.mul_le_mul_left u ((min_le_right (blockedCap n m B)
    (StarLeaves.markedCost n m g x y z B)).trans hcap)
  have hc := Int.ofNat_le.mpr cost
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  unfold StarLeaves.markedOverhead
  omega

end
end Conjectures.Erdos272.Middle.FixedWeightedLow
