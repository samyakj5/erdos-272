module

public import Conjectures.Erdos272.DescentTwinCurve

/-! Normalized two-witness charges using the endpoint slot count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
open Descent (tiny_charge scaled)
variable {n N i k b t v Q E : ℕ} {F G : Family} {Y B : Block} {c u : ℤ}

theorem twin_normalize {a L : ℕ} (h : a + L*(k-1) ≤ L*(n+1+Q)+k*E)
    (hL : k*(k-1) ≤ L) (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i < k) :
    a*unit ≤ L*scaled N i Q E*n := by
  have he : k*E ≤ L*up E i := by
    have hv := Nat.mul_le_mul_left k (up_ge (a:=E) hi)
    have hw := Nat.mul_le_mul_right (up E i) ((Nat.mul_le_mul_left k (show i ≤ k-1 by omega)).trans hL)
    linarith only [hv,hw]
  have hm : Q+1+up E i ≤ Descent.extra i Q E + (k-1) := by unfold Descent.extra; omega
  have ha : a ≤ L*(n+Descent.extra i Q E) := by
    linarith only [he,h,Nat.mul_le_mul_left L hm]
  have hb : Descent.extra i Q E*unit ≤ up (Descent.extra i Q E*unit) N*n :=
    (up_ge hl).trans (Nat.mul_le_mul_left _ hn)
  unfold Descent.scaled
  linarith only [Nat.mul_le_mul_right unit ha,Nat.mul_le_mul_left L hb]


theorem twin_slots_lower (hk : k ≤ b) : k*(k-1) ≤ twinSlots k b := by
  by_cases h : k = 0
  · simp [h]
  have hx := congrArg (fun u => u*(k-1)) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  unfold twinSlots
  linarith only [hx,hk,Nat.sub_le k 1]

theorem twins_plain (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hj : 2*Y.card ≤ n) :
    massSum G t*unit ≤ twinSlots Y.card B.card*(v*n) := by
  simpa only [mul_zero,add_zero] using (average_plain hc).twin h r hg hk hw hj (by simp)

theorem Discount.twins_scaled (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hj : 2*Y.card ≤ n) (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i < Y.card) :
    massSum G t*unit ≤ twinSlots Y.card B.card*scaled N i Q E*n := by
  apply twin_normalize _ (twin_slots_lower hk) hl hn hi hi'
  simpa only [mul_one] using hd.average.twin h r hg hk hw hj (by omega)

theorem twins1319 (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hj : 2*Y.card ≤ n) (hl : 0 < N) (hn : N ≤ n) (hM : n ≤ 1319) (hi : i < Y.card) :
    massSum G t*unit ≤ ((Y.card-1)^2+B.card)*discounted1319 N i t v*n := by
  change massSum G t*unit ≤ twinSlots Y.card B.card*discounted1319 N i t v*n
  rw [mul_assoc,discounted1319]
  split
  next ht => exact twins_plain (tiny_charge ht) h r hg hk hw hj
  next ht =>
    have ho := twins_plain hc h r hg hk hw hj
    split
    next hz =>
      rw [min_mul_of_nonneg _ _ (Nat.zero_le n),mul_min_of_nonneg _ _ (Nat.zero_le _)]
      refine le_min ho ?_
      rw [← mul_assoc]
      exact (discount1319 hM (by omega) hz.2).twins_scaled h r hg hk hw hj hl hn hz.1 hi
    exact ho

end PairRay.DescentArm
end
end Conjectures.Erdos272
