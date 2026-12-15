module

public import LeanNext.StarLow
public import LeanNext.StarNegative

/-!
Small-board fixed costs at multiplier 105. A single blocker i is
charged all multiples of i up to the last nonzero capacity. Summing
these bills can overcount blocked steps. For the pool use the first
two terms of inclusion-exclusion, with the triple quota charged apart.
The checks need neither a primality test nor a centre enumeration.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedNumbers
open WorstPoint PairBlockers StarNegative
noncomputable section

def part (n m i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => part n m i t + WorstPoint.capacity m ((n - 1) / (i * (t + 1))) / 4

def bill (n m i : ℕ) := part n m i (PairBlockers.limit n m / i)

def walk (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => walk f a t && f (a + t)

def upto (f : ℕ → Bool) (a b : ℕ) := walk f a (b + 1 - a)

theorem walk_ok {f : ℕ → Bool} {a t i : ℕ} (h : walk f a t = true)
    (hl : a ≤ i) (hu : i < a + t) : f i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [walk, Bool.and_eq_true] at h
    by_cases hi : i = a + t
    · exact hi.symm ▸ h.2
    exact ih h.1 (by omega)

theorem upto_ok {f : ℕ → Bool} {a b i : ℕ} (h : upto f a b = true)
    (hl : a ≤ i) (hu : i ≤ b) : f i = true :=
  walk_ok (t := b + 1 - a) h hl (by omega)

def checkK (n m i j k : ℕ) : Bool :=
  decide (Nat.gcd i j = 1 ∧ Nat.gcd i k = 1 ∧ Nat.gcd j k = 1 →
    21 * (bill n m i + bill n m j + bill n m k) +
      10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
      20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
      10 * (low n i + low n j + low n k))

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

theorem boards84 : upto checkN 84 87 = true := by decide +kernel
theorem boards88 : upto checkN 88 91 = true := by decide +kernel
theorem boards92 : upto checkN 92 95 = true := by decide +kernel
theorem boards96 : upto checkN 96 99 = true := by decide +kernel

end

variable {n m i j k : ℕ}

theorem board_ok (hl : 84 ≤ n) (hu : n ≤ 99) : checkN n = true := by
  by_cases h : n ≤ 87
  · exact upto_ok boards84 hl h
  by_cases h' : n ≤ 91
  · exact upto_ok boards88 (by omega) h'
  by_cases h'' : n ≤ 95
  · exact upto_ok boards92 (by omega) h''
  exact upto_ok boards96 (by omega) hu

theorem i_ok (hl : 84 ≤ n) (hu : n ≤ 99) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hb : i ≤ limit n m) :
    checkI n m i = true := by
  have h2 : 2 ≤ (n-1)/(m-1) := hi.trans hb
  have h3 := (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mp h2
  have ha := board_ok hl hu
  unfold checkN at ha
  have h4 : checkM n m = true := upto_ok ha (max_le hm ht) (by omega)
  unfold checkM at h4
  exact upto_ok h4 hi hb

theorem j_ok (hl : 84 ≤ n) (hu : n ≤ 99) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hmul : i*j ≤ n-1) (hj : j ≤ limit n m) : checkJ n m i j = true := by
  have ha := i_ok hl hu hm ht hi (hij.le.trans hj)
  rw [checkI, Bool.and_eq_true] at ha
  have hb : j ≤ (n-1)/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr
    (by rw [Nat.mul_comm j i]; exact hmul)
  exact upto_ok ha.2 hij (le_min hj hb)

theorem one (hl : 84 ≤ n) (hu : n ≤ 99) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hb : i ≤ limit n m) :
    21 * bill n m i ≤ 10 * low n i := by
  have ha := i_ok hl hu hm ht hi hb
  rw [checkI, Bool.and_eq_true] at ha
  exact of_decide_eq_true ha.1

theorem two (hl : 84 ≤ n) (hu : n ≤ 99) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hmul : i*j ≤ n-1) (hj : j ≤ limit n m) :
    21 * (bill n m i + bill n m j) + 10 * upper n (i*j) ≤
      10 * (low n i + low n j) := by
  have ha := j_ok hl hu hm ht hi hij hmul hj
  rw [checkJ, Bool.and_eq_true] at ha
  exact of_decide_eq_true ha.1

theorem three (hl : 84 ≤ n) (hu : n ≤ 99) (hm : 3 ≤ m)
    (ht : StarNumerics.threshold n < m) (hi : 2 ≤ i) (hij : i < j)
    (hjk : j < k) (hmul : i*j*k ≤ n-1) (hk : k ≤ limit n m)
    (hijc : Nat.Coprime i j) (hikc : Nat.Coprime i k) (hjkc : Nat.Coprime j k) :
    21 * (bill n m i + bill n m j + bill n m k) +
      10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
      20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
      10 * (low n i + low n j + low n k) := by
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
end Conjectures.Erdos272.Middle.FixedNumbers
