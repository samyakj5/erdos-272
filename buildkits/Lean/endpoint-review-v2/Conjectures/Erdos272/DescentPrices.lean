module

public import Conjectures.Erdos272.DescentScale
public import Conjectures.Erdos272.DescentPrice2
public import Conjectures.Erdos272.DescentPrice3
public import Conjectures.Erdos272.DescentPrice4
public import Conjectures.Erdos272.DescentPrice5
public import Conjectures.Erdos272.DescentPrice6
public import Conjectures.Erdos272.DescentPrice7
public import Conjectures.Erdos272.DescentPrice8

/-! Normalized charges on boards up to 1499. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent
open scoped Classical
open ShortBound WorstPoint

def base1499 : ℕ → ℕ
  | 2 => 49
  | 3 => 80
  | 4 => 116
  | 5 => 147
  | 6 => 181
  | 7 => 221
  | 8 => 260
  | _ => 0

def excess1499 : ℕ → ℕ
  | 2 => 38
  | 3 => 54
  | 4 => 116
  | 5 => 286
  | 6 => 434
  | 7 => 522
  | 8 => 624
  | _ => 0

variable {n N v i t k : ℕ} {c u : ℤ} {F G : Family} {Y B : Block}

theorem discount1499 (hM : n ≤ 1499) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base1499 t) (excess1499 t) := by
  interval_cases t
  · change Discount n 2 49 38
    exact discount_of_excess hM price1499_2
  · change Discount n 3 80 54
    exact discount_of_excess hM price1499_3
  · change Discount n 4 116 116
    exact discount_of_excess hM price1499_4
  · change Discount n 5 147 286
    exact discount_of_excess hM price1499_5
  · change Discount n 6 181 434
    exact discount_of_excess hM price1499_6
  · change Discount n 7 221 522
    exact discount_of_excess hM price1499_7
  · change Discount n 8 260 624
    exact discount_of_excess hM price1499_8

def discounted1499 (N i t old : ℕ) :=
  if t ≤ 1 then unit
  else if 0 < i ∧ t ≤ 8 then min old (scaled N i (base1499 t) (excess1499 t))
  else old

theorem all1499 (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hj : 2*Y.card ≤ n) (hl : 0 < N) (hn : N ≤ n) (hM : n ≤ 1499) (hi : i ≤ Y.card) :
    massSum G t*unit ≤ (Y.card^2+1)*discounted1499 N i t v*n := by
  rw [mul_assoc,discounted1499]
  split
  next ht => exact (tiny_charge ht).all h r hk hw hg
  next ht =>
    have ho := hc.all h r hk hw hg
    split
    next hz =>
      rw [min_mul_of_nonneg _ _ (Nat.zero_le n),mul_min_of_nonneg _ _ (Nat.zero_le _)]
      refine le_min ho ?_
      rw [← mul_assoc]
      exact (discount1499 hM (by omega) hz.2).all_scaled h r hg hk hw hj hl hn hz.1 hi
    exact ho

theorem rest1499 (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n)
    (hl : 0 < N) (hn : N ≤ n) (hM : n ≤ 1499) (hi : i ≤ k) :
    massSum G t*unit ≤ k^2*discounted1499 N i t v*n := by
  have hu (j : ℕ) (ha : PairCharge n t j) :
      massSum G t*unit ≤ k^2*(j*n) :=
    (ha.rest h r hg hp hh).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy 2))
  rw [mul_assoc,discounted1499]
  split
  next ht => exact hu _ (tiny_charge ht)
  next ht =>
    split
    next hz =>
      rw [min_mul_of_nonneg _ _ (Nat.zero_le n),mul_min_of_nonneg _ _ (Nat.zero_le _)]
      refine le_min (hu _ hc) ?_
      rw [← mul_assoc]
      exact (discount1499 hM (by omega) hz.2).rest_scaled h r hg hp hh hy hk hl hn hz.1 hi
    exact hu _ hc

end PairRay.Descent
end
end Conjectures.Erdos272
