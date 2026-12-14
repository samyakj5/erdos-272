module

public import Conjectures.Erdos272.DescentArmScale
public import Conjectures.Erdos272.DescentArmPrice2
public import Conjectures.Erdos272.DescentArmPrice3
public import Conjectures.Erdos272.DescentArmPrice4
public import Conjectures.Erdos272.DescentArmPrice5
public import Conjectures.Erdos272.DescentArmPrice6
public import Conjectures.Erdos272.DescentArmPrice7
public import Conjectures.Erdos272.DescentArmPrice8

/-! Normalized charges on boards up to 1319. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
open Descent (tiny_charge scaled)

def base1319 : ℕ → ℕ
  | 2 => 16
  | 3 => 31
  | 4 => 50
  | 5 => 69
  | 6 => 98
  | 7 => 122
  | 8 => 156
  | _ => 0

def excess1319 : ℕ → ℕ
  | 2 => 36
  | 3 => 160
  | 4 => 242
  | 5 => 436
  | 6 => 596
  | 7 => 588
  | 8 => 616
  | _ => 0

variable {n N v i t k : ℕ} {c u : ℤ} {F G : Family} {Y B : Block}

theorem discount1319 (hM : n ≤ 1319) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base1319 t) (excess1319 t) := by
  interval_cases t
  · change Discount n 2 16 36
    exact discount_of_excess hM price1319_2
  · change Discount n 3 31 160
    exact discount_of_excess hM price1319_3
  · change Discount n 4 50 242
    exact discount_of_excess hM price1319_4
  · change Discount n 5 69 436
    exact discount_of_excess hM price1319_5
  · change Discount n 6 98 596
    exact discount_of_excess hM price1319_6
  · change Discount n 7 122 588
    exact discount_of_excess hM price1319_7
  · change Discount n 8 156 616
    exact discount_of_excess hM price1319_8

def discounted1319 (N i t old : ℕ) :=
  if t ≤ 1 then unit
  else if 0 < i ∧ t ≤ 8 then min old (scaled N i (base1319 t) (excess1319 t))
  else old

theorem all1319 (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hj : 2*Y.card ≤ n) (hl : 0 < N) (hn : N ≤ n) (hM : n ≤ 1319) (hi : i ≤ Y.card) :
    massSum G t*unit ≤ (Y.card^2+1)*discounted1319 N i t v*n := by
  rw [mul_assoc,discounted1319]
  split
  next ht => exact (tiny_charge ht).all h r hk hw hg
  next ht =>
    have ho := hc.all h r hk hw hg
    split
    next hz =>
      rw [min_mul_of_nonneg _ _ (Nat.zero_le n),mul_min_of_nonneg _ _ (Nat.zero_le _)]
      refine le_min ho ?_
      rw [← mul_assoc]
      exact (discount1319 hM (by omega) hz.2).all_scaled h r hg hk hw hj hl hn hz.1 hi
    exact ho

theorem rest1319 (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n)
    (hl : 0 < N) (hn : N ≤ n) (hM : n ≤ 1319) (hi : i ≤ k) :
    massSum G t*unit ≤ k^2*discounted1319 N i t v*n := by
  have hu (j : ℕ) (ha : PairCharge n t j) :
      massSum G t*unit ≤ k^2*(j*n) :=
    (ha.rest h r hg hp hh).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy 2))
  rw [mul_assoc,discounted1319]
  split
  next ht => exact hu _ (tiny_charge ht)
  next ht =>
    split
    next hz =>
      rw [min_mul_of_nonneg _ _ (Nat.zero_le n),mul_min_of_nonneg _ _ (Nat.zero_le _)]
      refine le_min (hu _ hc) ?_
      rw [← mul_assoc]
      exact (discount1319 hM (by omega) hz.2).rest_scaled h r hg hp hh hy hk hl hn hz.1 hi
    exact hu _ hc

end PairRay.DescentArm
end
end Conjectures.Erdos272
