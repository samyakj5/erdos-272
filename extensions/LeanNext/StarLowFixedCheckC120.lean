module

public import LeanNext.StarLowFixedCheckC

/-!
The upper price endpoint on boards 40 through 52, using the same
marked-divisor bill as at price 105. The check at 120 allows the
two intermediate prices by linear interpolation. All bounds in this
file are divided by five.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedNumbersC120
open PairBlockers StarNegative
open FixedNumbers (upto upto_ok)
open FixedNumbersC (bill multiples multiples_ok)
noncomputable section

def bound (m : ℕ) : ℕ := if m = 3 then 88 else if m = 4 then 24 else 0

def oneAt (n m i g : ℕ) : Bool :=
  decide (24 * bill n m g i i i ≤ 10 * low n i + bound m)

def twoAt (n m i j g : ℕ) : Bool :=
  decide (24 * bill n m g i j j + 10 * upper n (i*j) ≤
    10 * (low n i + low n j) + bound m)

def threeAt (n m i j k g : ℕ) : Bool :=
  decide (24 * bill n m g i j k +
    10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
    20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
    10 * (low n i + low n j + low n k) + bound m)

def checkK (n m i j k : ℕ) : Bool :=
  if Nat.gcd i k = 1 ∧ Nat.gcd j k = 1 then
    multiples n (i*j*k) (threeAt n m i j k)
  else true

def checkJ (n m i j : ℕ) : Bool :=
  if Nat.gcd i j = 1 then
    multiples n (i*j) (twoAt n m i j) &&
    upto (checkK n m i j) (j + 1) (min (limit n m) ((n-1)/(i*j)))
  else true

def checkI (n m i : ℕ) : Bool :=
  multiples n i (oneAt n m i) &&
  upto (checkJ n m i) (i + 1) (min (limit n m) ((n-1)/i))

def checkM (n m : ℕ) : Bool := upto (checkI n m) 2 (limit n m)

def checkN (n : ℕ) : Bool :=
  upto (checkM n) (max 3 (StarNumerics.threshold n + 1)) (1 + (n-1)/2)

section
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem boards40 : upto checkN 40 43 = true := by decide +kernel
theorem boards44 : upto checkN 44 47 = true := by decide +kernel
theorem boards48 : upto checkN 48 51 = true := by decide +kernel
theorem boards52 : upto checkN 52 52 = true := by decide +kernel

end

variable {n m g i j k : ℕ}

theorem board_ok (hl : 40 ≤ n) (hu : n ≤ 52) : checkN n = true := by
  by_cases h : n ≤ 43
  · exact upto_ok boards40 hl h
  by_cases h1 : n ≤ 47
  · exact upto_ok boards44 (by omega) h1
  by_cases h2 : n ≤ 51
  · exact upto_ok boards48 (by omega) h2
  exact upto_ok boards52 (by omega) hu

theorem i_ok (hl : 40 ≤ n) (hu : n ≤ 52) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hb : i ≤ limit n m) :
    checkI n m i = true := by
  have h2 : 2 ≤ (n-1)/(m-1) := hi.trans hb
  have h3 := (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mp h2
  have ha := board_ok hl hu
  unfold checkN at ha
  have h4 : checkM n m = true := upto_ok ha (max_le hm ht) (by omega)
  unfold checkM at h4
  exact upto_ok h4 hi hb

theorem j_ok (hl : 40 ≤ n) (hu : n ≤ 52) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hmul : i*j ≤ n-1) (hj : j ≤ limit n m) : checkJ n m i j = true := by
  have ha := i_ok hl hu hm ht hi (hij.le.trans hj)
  rw [checkI, Bool.and_eq_true] at ha
  have hb : j ≤ (n-1)/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr
    (by rw [Nat.mul_comm j i]; exact hmul)
  exact upto_ok ha.2 hij (le_min hj hb)

theorem one (hl : 40 ≤ n) (hu : n ≤ 52) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hgp : 0 < g) (hgn : g ≤ n-1)
    (hi : 2 ≤ i) (hb : i ≤ limit n m) (hd : i ∣ g) :
    24 * bill n m g i i i ≤ 10 * low n i + bound m := by
  have ha := i_ok hl hu hm ht hi hb
  rw [checkI, Bool.and_eq_true] at ha
  have hc := multiples_ok ha.1 (by omega) hgp hgn hd
  unfold oneAt at hc
  exact of_decide_eq_true hc

theorem two (hl : 40 ≤ n) (hu : n ≤ 52) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hgp : 0 < g) (hgn : g ≤ n-1)
    (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ limit n m) (hd : i*j ∣ g)
    (hijc : Nat.Coprime i j) :
    24 * bill n m g i j j + 10 * upper n (i*j) ≤
      10 * (low n i + low n j) + bound m := by
  have ha := j_ok hl hu hm ht hi hij ((Nat.le_of_dvd hgp hd).trans hgn) hj
  rw [checkJ, ite_eq_left (show Nat.gcd i j = 1 from hijc), Bool.and_eq_true] at ha
  have hpos : 0 < i*j := Nat.mul_pos (by omega) (by omega)
  have hc := multiples_ok ha.1 hpos hgp hgn hd
  unfold twoAt at hc
  exact of_decide_eq_true hc

theorem three (hl : 40 ≤ n) (hu : n ≤ 52) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hgp : 0 < g) (hgn : g ≤ n-1)
    (hi : 2 ≤ i) (hij : i < j) (hjk : j < k) (hk : k ≤ limit n m)
    (hd : i*j*k ∣ g) (hijc : Nat.Coprime i j) (hikc : Nat.Coprime i k)
    (hjkc : Nat.Coprime j k) :
    24 * bill n m g i j k +
      10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
      20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
      10 * (low n i + low n j + low n k) + bound m := by
  have hmul := (Nat.le_of_dvd hgp hd).trans hgn
  have h2 : i*j ≤ n-1 :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans hmul
  have ha := j_ok hl hu hm ht hi hij h2 (hjk.le.trans hk)
  rw [checkJ, ite_eq_left (show Nat.gcd i j = 1 from hijc), Bool.and_eq_true] at ha
  have hpos : 0 < i*j := Nat.mul_pos (by omega) (by omega)
  have hb : k ≤ (n-1)/(i*j) := (Nat.le_div_iff_mul_le hpos).mpr
    (by rw [Nat.mul_comm k (i*j)]; exact hmul)
  have hc := upto_ok ha.2 hjk (le_min hk hb)
  rw [checkK, ite_eq_left (show Nat.gcd i k = 1 ∧ Nat.gcd j k = 1 from ⟨hikc, hjkc⟩)] at hc
  have hz := multiples_ok hc (Nat.mul_pos hpos (by omega)) hgp hgn hd
  unfold threeAt at hz
  exact of_decide_eq_true hz

end
end Conjectures.Erdos272.Middle.FixedNumbersC120
