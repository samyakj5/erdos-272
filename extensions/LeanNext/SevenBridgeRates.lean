module

public import LeanNext.SevenBridge
public import Conjectures.Erdos272.AtollQuota

/-!
One-label rates for Proposition lg:seven at second minimum seven.
The exterior square in the shared ordinary budget can be retained in
every layer. A tangent at twenty exterior positions is used only in
the lowest layer of the final comparison.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset CloseRows ShortBound Holes WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n k j b m : ℕ} {F G A : Family} {B Z : Block} {c a : ℤ}

def unitRate (s : ℕ) := 9999/(s-5)+1

def load (s : ℕ) :=
  unitRate s + unitRate (s+1*(s-3)) + unitRate (s+2*(s-3)) + unitRate (s+3*(s-3))

def steps (n s : ℕ) := n/(s-2) + limit n s 1 + limit n s 2 + limit n s 3

private theorem layer (h : Atlas n A a) (low : 6 ≤ k) (m : ℕ) :
    20000*charges n k m A + unitRate k * (exterior n A).card^2 ≤
      unitRate k * deficit n A + 20000*m*(exterior n A).card := by
  have initial := Atoll.levels h (k-5) m
  change 2*(k-5)*charges n k m A + (exterior n A).card^2 ≤ _ at initial
  have hp : 0 < k-5 := by omega
  have fee : 10000 ≤ unitRate k * (k-5) := by
    have := Nat.mod_lt 9999 hp
    have hd := Nat.div_add_mod 9999 (k-5)
    rw [mul_comm (k-5)] at hd
    unfold unitRate
    rw [add_mul,one_mul]
    omega
  by_cases large : charges n k m A ≤ m*(exterior n A).card
  · have hs := h.space
    have hc := h.cut
    have ho : (exterior n A).card ≤ 2*n-(exterior n A).card := by omega
    have ho' : (exterior n A).card^2 ≤ deficit n A := by
      rw [sq]
      exact (Nat.mul_le_mul_left _ ho).trans (by omega)
    rw [mul_assoc 20000]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ large)
      (Nat.mul_le_mul_left _ ho')).trans_eq (add_comm ..)
  have h1 := Nat.mul_le_mul_right (charges n k m A-m*(exterior n A).card) fee
  rw [Nat.mul_sub,Nat.mul_sub] at h1
  have eq1 := Nat.mul_le_mul_left 10000 (le_of_not_ge large)
  have eq2 := Nat.mul_le_mul_left (unitRate k * (k-5)) (le_of_not_ge large)
  have bill : 10000*charges n k m A + unitRate k*(k-5)*(m*(exterior n A).card) ≤
      10000*(m*(exterior n A).card) + unitRate k*(k-5)*charges n k m A := by omega
  linarith only [bill,Nat.mul_le_mul_left (unitRate k) initial]

theorem cost_bound (h : Atlas n A a) (low : 6 ≤ k) :
    20000*cost n k A + load k * (exterior n A).card^2 ≤
      load k * deficit n A + 20000*steps n k*(exterior n A).card := by
  have u := layer h low (n/(k-2))
  have p := layer h (by omega : 6 ≤ k+1*(k-3)) (limit n k 1)
  have q := layer h (by omega : 6 ≤ k+2*(k-3)) (limit n k 2)
  have r := layer h (by omega : 6 ≤ k+3*(k-3)) (limit n k 3)
  unfold cost load steps
  linarith only [u,p,q,r]

def debit (k : ℕ) := if k = 7 then 72000 else 0
def tangent (k : ℕ) := if k = 7 then 144 else 0
def slope (n k : ℕ) := 10000*steps n k-debit k
def rate (n k : ℕ) := n*load k+slope n k
def scale (n : ℕ) := 10000*n

def signed (n k : ℕ) :=
  decide (debit k ≤ 10000*steps n k ∧
    slope n k + (if k = 7 then 3600*n else 0) ≤ n*load k)

private theorem tangent_pay {o : ℕ} (pass : signed n k = true) :
    2*n*debit k*o + slope n k*o^2 ≤ n*load k*o^2 + scale n*tangent k := by
  have sign : slope n k + (if k = 7 then 3600*n else 0) ≤ n*load k :=
    (of_decide_eq_true pass).2
  by_cases seven : k = 7
  · rw [ite_eq_left seven] at sign
    have sq : 2*72000*o ≤ 3600*o^2+10000*144 := by
      nlinarith only [sq_nonneg ((o : ℤ)-20)]
    rw [debit,tangent,ite_eq_left seven,ite_eq_left seven,scale]
    linarith only [Nat.mul_le_mul_left n sq,Nat.mul_le_mul_right (o^2) sign]
  rw [ite_eq_right seven,add_zero] at sign
  simpa only [debit,tangent,ite_eq_right seven,mul_zero,zero_mul,zero_add,add_zero]
    using Nat.mul_le_mul_right (o^2) sign

theorem paid (h : Atlas n A a) (low : 6 ≤ k) (pass : signed n k = true) :
    scale n*(2*cost n k A) ≤ rate n k*deficit n A + scale n*tangent k := by
  let o := (exterior n A).card
  have area : o*(2*n) ≤ deficit n A + o^2 := by
    have hs := h.space
    have hc := h.cut
    have hb : o*(2*n-o) ≤ deficit n A := by unfold o; omega
    rw [Nat.mul_sub] at hb
    rw [sq]
    omega
  have sign : debit k ≤ 10000*steps n k := (of_decide_eq_true pass).1
  have eq : slope n k + debit k = 10000*steps n k := Nat.sub_add_cancel sign
  have c1 := Nat.mul_le_mul_left n (cost_bound h low)
  have c2 := Nat.mul_le_mul_left (slope n k) area
  have c3 := tangent_pay (o:=o) pass
  have c4 := congrArg (fun v => 2*n*v*o) eq
  unfold o at *
  unfold rate scale at *
  linarith only [c1,c2,c3,c4]

def overhead (n k b : ℕ) := 2*(6 + 2*(b-2))*(n/(k-2)) + tangent k

theorem clip (l : Data n k A G a) (size : Z.card ≤ b)
    (low : 6 ≤ k) (pass : signed n k = true) :
    scale n*(4*G.card) ≤
      scale n*(2*PairRay.Hit.totalHit Z G 2 + overhead n k b) +
        rate n k*deficit n A := by
  let P := PairRay.Hit.touching Z G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n k A P a := ⟨l.atlas,l.inside.sub ext,l.good.sub ext,
    fun _ hs => l.crooked (sub hs),fun _ hs => l.big (sub hs)⟩
  have base : Hit.Base P b := ⟨Z,size,fun _ hs => (mem_filter.mp hs).2⟩
  have empty : near P 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact (h.fringe (by omega) hs).not_ge sz
  have eq : PairRay.Hit.totalHit Z G 2 + (near P 1).card = 2*G.card := by
    have split := PairRay.Hit.split l (by omega : 3*2 ≤ k+1) Z
    change PairRay.Hit.totalHit Z G 2 + (∑ i ∈ range 2, (near P i).card) = _ at split
    simpa only [sum_range_succ,sum_range_zero,empty,card_empty,zero_add] using split
  have fb (d : ℕ) (hd : 0 < d) (x : ℤ) :
      (fans (atStep P 1 d) x).card ≤ 2*b :=
    Hit.witness_fan (h.make (by omega : 3*1+2 ≤ k) hd)
      (base.sub ((filter_subset ..).trans (filter_subset ..))) x
  have bill := bound h low fb
  have p := paid l.atlas low pass
  unfold overhead
  linarith only [p,Nat.mul_le_mul_left (2*scale n) bill,congrArg (fun v => 2*scale n*v) eq]

end
end Conjectures.Erdos272.Middle.SevenBridge
