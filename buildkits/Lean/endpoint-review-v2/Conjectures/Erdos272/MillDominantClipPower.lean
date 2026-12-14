module

public import Conjectures.Erdos272.MillDominantClipOrders

/-! Monotonicity for the prime-by-prime fee when the next prime is decreased. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace SharpClip

variable {L K j i k w A C m V W : ℕ}

open ClipCalc

def Falling (f : ℕ → ℕ) := ∀ {d d' : ℕ}, 0 < d → d ≤ d' → f d' ≤ f d

theorem limit_mono {L' d' : ℕ} (hL : L ≤ L') (hp : K ≤ p) (hK : 0 < K)
    (hd : d ≤ d') (h : 0 < d) : limit t p L d' ≤ limit t K L' d := by
  unfold limit
  exact min_le_min le_rfl ((Nat.div_le_div_right hL).trans
    (Nat.div_le_div_left (Nat.mul_le_mul hd hp) (by positivity)))

theorem prime_mono {L' d' : ℕ} (hL : L ≤ L') (hd : d ≤ d') (h : 0 < d) :
    primeCost t L d' u ≤ primeCost t L' d u := by
  apply sum_le_sum
  intro p hp
  exact limit_mono hL le_rfl (Nat.pos_of_mem_primeFactors hp) hd h

def extra (t L p : ℕ) (f : ℕ → ℕ) (d : ℕ) := f d + limit t p L d

theorem Falling.extra {f : ℕ → ℕ} (hf : Falling f) (hp : 0 < p) :
    Falling (extra t L p f) := fun h hd =>
  Nat.add_le_add (hf h hd) (limit_mono le_rfl le_rfl hp hd h)

/-- Total cost with a function f recording ray fees of primes selected so far. -/
def total (t L A V C : ℕ) (f : ℕ → ℕ) (m : ℕ) :=
  ∑ u ∈ m.divisors,
    max (missingFee t (A+u.primeFactors.card))
      (f (C*(m/u)) + primeCost t L (C*(m/u)) u - V*u.totient)

theorem prime_succ (hp : p.Prime) (hn : ¬ p ∣ m) (hv : v ∈ m.divisors) (i : ℕ) :
    primeCost t L d (p^(i+1)*v) = limit t p L d + primeCost t L d v := by
  have hv' : p ∉ v.primeFactors :=
    fun h => hn (dvd_trans (Nat.dvd_of_mem_primeFactors h) (Nat.dvd_of_mem_divisors hv))
  unfold primeCost
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_mem_divisors hv).ne',
    Nat.primeFactors_pow p (Nat.succ_ne_zero _),hp.primeFactors,singleton_union,sum_insert hv']

theorem step {f : ℕ → ℕ} (hf : Falling f) (hp : p.Prime) (hn : ¬ p ∣ m)
    (hK : 2 ≤ K) (hk : K ≤ p) (hC : 0 < C) :
    total t L A V C f (p^e*m) ≤ total t L A V (C*K^e) f m +
      ∑ i ∈ range e, total t L (A+1) (V*(K^i*(K-1))) (C*K^(e-(i+1))) (extra t L K f) m := by
  unfold total
  apply (split_power hp e m _).trans
  rw [sum_range_succ',add_comm]
  have hm (v : ℕ) (hv : v ∈ m.divisors) : 0 < m/v :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hv))
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv).2)
  apply Nat.add_le_add
  · apply sum_le_sum
    intro v hv
    rw [pow_zero,one_mul,Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hv),← mul_assoc]
    have h := hm v hv
    have hd := Nat.mul_le_mul_right (m/v) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hk e))
    exact max_le_max le_rfl (tsub_le_tsub (Nat.add_le_add (hf (by positivity) hd)
      (prime_mono le_rfl hd (by positivity))) le_rfl)
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro v hv
  obtain ⟨h1,h2⟩ := factors_succ hp hn hv i
  rw [h1,h2,quotient hp hv (mem_range.mp hi),← add_assoc,← mul_assoc C,← mul_assoc V,
    prime_succ hp hn hv i,← add_assoc _ (limit ..)]
  have h := hm v hv
  have hd := Nat.mul_le_mul_right (m/v)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hk (e-(i+1))))
  have hf' := hf (by positivity) hd
  have hl := limit_mono (t:=t) (L:=L) le_rfl hk (by omega) hd (by positivity)
  exact max_le_max le_rfl (tsub_le_tsub (Nat.add_le_add (Nat.add_le_add hf' hl)
    (prime_mono le_rfl hd (by positivity))) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hk _)
        (Nat.sub_le_sub_right hk _)))))

end SharpClip

end PairRay


end
end Conjectures.Erdos272
