module

public import LeanNext.StarLowFixedCheck

/-!
The earlier fixed-cost interval, boards 72 to 83. For three blockers
i < j < k every step divisible by i*j occurs in each of the first two
bills. The comparison credits one such bill on the right. The tests for
one and two blockers continue to ignore all divisibility conditions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedNumbersB
open PairBlockers StarNegative
open FixedNumbers (upto upto_ok bill)
noncomputable section

def checkK (n m i j k : ℕ) : Bool :=
  decide (Nat.gcd i j = 1 ∧ Nat.gcd i k = 1 ∧ Nat.gcd j k = 1 →
    21 * (bill n m i + bill n m j + bill n m k) +
      10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
      20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
      10 * (low n i + low n j + low n k) + 21 * bill n m (i*j))

def checkJ (n m i j : ℕ) : Bool :=
  decide (21 * (bill n m i + bill n m j) + 10 * upper n (i*j) ≤
    10 * (low n i + low n j)) &&
  upto (checkK n m i j) (j + 1) (min (limit n m) ((n-1)/(i*j)))

def checkI (n m i : ℕ) : Bool :=
  decide (21 * bill n m i ≤ 10 * low n i) &&
  upto (checkJ n m i) (i + 1) (min (limit n m) ((n-1)/i))

def checkM (n m : ℕ) : Bool := upto (checkI n m) 2 (limit n m)

def checkN (n : ℕ) : Bool :=
  upto (checkM n) (max 3 (StarNumerics.threshold n + 1)) (1 + (n-1)/2)

section
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem boards72 : upto checkN 72 75 = true := by decide +kernel
theorem boards76 : upto checkN 76 79 = true := by decide +kernel
theorem boards80 : upto checkN 80 83 = true := by decide +kernel

end

variable {n m i j k : ℕ}

theorem board_ok (hl : 72 ≤ n) (hu : n ≤ 83) : checkN n = true := by
  by_cases h : n ≤ 75
  · exact upto_ok boards72 hl h
  by_cases h' : n ≤ 79
  · exact upto_ok boards76 (by omega) h'
  exact upto_ok boards80 (by omega) hu

theorem i_ok (hl : 72 ≤ n) (hu : n ≤ 83) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hb : i ≤ limit n m) :
    checkI n m i = true := by
  have h2 : 2 ≤ (n-1)/(m-1) := hi.trans hb
  have h3 := (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mp h2
  have ha := board_ok hl hu
  unfold checkN at ha
  have h4 : checkM n m = true := upto_ok ha (max_le hm ht) (by omega)
  unfold checkM at h4
  exact upto_ok h4 hi hb

theorem j_ok (hl : 72 ≤ n) (hu : n ≤ 83) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hmul : i*j ≤ n-1) (hj : j ≤ limit n m) : checkJ n m i j = true := by
  have ha := i_ok hl hu hm ht hi (hij.le.trans hj)
  rw [checkI, Bool.and_eq_true] at ha
  have hb : j ≤ (n-1)/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr
    (by rw [Nat.mul_comm j i]; exact hmul)
  exact upto_ok ha.2 hij (le_min hj hb)

theorem one (hl : 72 ≤ n) (hu : n ≤ 83) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hb : i ≤ limit n m) :
    21 * bill n m i ≤ 10 * low n i := by
  have ha := i_ok hl hu hm ht hi hb
  rw [checkI, Bool.and_eq_true] at ha
  exact of_decide_eq_true ha.1

theorem two (hl : 72 ≤ n) (hu : n ≤ 83) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hmul : i*j ≤ n-1) (hj : j ≤ limit n m) :
    21 * (bill n m i + bill n m j) + 10 * upper n (i*j) ≤
      10 * (low n i + low n j) := by
  have ha := j_ok hl hu hm ht hi hij hmul hj
  rw [checkJ, Bool.and_eq_true] at ha
  exact of_decide_eq_true ha.1

theorem three (hl : 72 ≤ n) (hu : n ≤ 83) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hjk : j < k) (hmul : i*j*k ≤ n-1) (hk : k ≤ limit n m)
    (hijc : Nat.Coprime i j) (hikc : Nat.Coprime i k) (hjkc : Nat.Coprime j k) :
    21 * (bill n m i + bill n m j + bill n m k) +
      10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
      20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
      10 * (low n i + low n j + low n k) + 21 * bill n m (i*j) := by
  have h2 : i*j ≤ n-1 :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans hmul
  have ha := j_ok hl hu hm ht hi hij h2 (hjk.le.trans hk)
  rw [checkJ, Bool.and_eq_true] at ha
  have hpos : 0 < i*j := Nat.mul_pos (by omega) (by omega)
  have hb : k ≤ (n-1)/(i*j) := (Nat.le_div_iff_mul_le hpos).mpr
    (by rw [Nat.mul_comm k (i*j)]; exact hmul)
  have hc := upto_ok ha.2 hjk (le_min hk hb)
  unfold checkK at hc
  exact (of_decide_eq_true hc) ⟨hijc, hikc, hjkc⟩

end
end Conjectures.Erdos272.Middle.FixedNumbersB
