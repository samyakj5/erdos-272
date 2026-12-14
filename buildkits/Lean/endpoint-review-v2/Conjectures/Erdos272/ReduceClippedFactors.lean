module

public import Conjectures.Erdos272.ReduceClippedPair
public import Conjectures.Erdos272.RayErrorsMax

/-! Compressed prime powers for bounding the cost of a pair. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace ClipCalc

variable {L K j i k w A C m V W : ℕ}

theorem fee_mono {L' q' d' : ℕ} (hL : L ≤ L') (hφ : q' ≤ q) (hd : d' ≤ d) (h : 0 < d') :
    stepFee t L w q d ≤ stepFee t L' w q' d' := by
  have h1 : rayLimit t L d ≤ rayLimit t L' d' := by
    unfold rayLimit
    exact min_le_min le_rfl ((Nat.div_le_div_right hL).trans
      (Nat.div_le_div_left (Nat.mul_le_mul_left 2 hd) (by omega)))
  unfold stepFee
  have := Nat.mul_le_mul_left w h1
  omega

/-- The variables A, V, C record the prime-factor count, totient multiplier,
and complementary divisor of the already processed factors. -/
def total (t L A V C m : ℕ) :=
  ∑ u ∈ m.divisors, stepFee t L (A+u.primeFactors.card) (V*u.totient) (C*(m/u))

theorem split_power (hp : p.Prime) (e m : ℕ) (f : ℕ → ℕ) :
    ∑ u ∈ (p^e*m).divisors, f u ≤
      ∑ i ∈ range (e+1), ∑ v ∈ m.divisors, f (p^i*v) := by
  let T := ((p^e).divisors ×ˢ m.divisors).image (fun x => x.1 * x.2)
  have hs : (p^e*m).divisors ⊆ T := by
    intro x hx
    obtain ⟨h,hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul hn⟩,
       Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul hn⟩⟩,he⟩
  apply (sum_le_sum_of_subset hs).trans
  unfold T
  refine (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
  rw [sum_product,Nat.sum_divisors_prime_pow hp]

theorem quotient (hp : p.Prime) (hv : v ∈ m.divisors) (hi : i ≤ e) :
    p^e*m/(p^i*v) = p^(e-i)*(m/v) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_mem_divisors hv))
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hi,Nat.div_mul_cancel
    (Nat.dvd_of_mem_divisors hv)]

theorem factors_succ (hp : p.Prime) (hn : ¬ p ∣ m) (hv : v ∈ m.divisors) (i : ℕ) :
    (p^(i+1)*v).primeFactors.card = 1+v.primeFactors.card ∧
    (p^(i+1)*v).totient = p^i*(p-1)*v.totient := by
  have hn' : ¬ p ∣ v := fun h => hn (dvd_trans h (Nat.dvd_of_mem_divisors hv))
  have hdis : Disjoint {p} v.primeFactors :=
    disjoint_singleton_left.mpr fun h => hn' (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_mem_divisors hv).ne',
    Nat.primeFactors_pow p (Nat.succ_ne_zero _),hp.primeFactors,
    card_union_of_disjoint hdis,card_singleton,Nat.totient_mul
      ((hp.coprime_iff_not_dvd.mpr hn').pow_left _),Nat.totient_prime_pow_succ hp]
  exact ⟨rfl,rfl⟩

theorem step (hp : p.Prime) (hn : ¬ p ∣ m) (hK : 2 ≤ K) (hk : K ≤ p) (hC : 0 < C) :
    total t L A V C (p^e*m) ≤ total t L A V (C*K^e) m +
      ∑ i ∈ range e, total t L (A+1) (V*(K^i*(K-1))) (C*K^(e-(i+1))) m := by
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
    exact fee_mono le_rfl le_rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))) (by positivity)
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro v hv
  obtain ⟨h1,h2⟩ := factors_succ hp hn hv i
  rw [h1,h2,quotient hp hv (mem_range.mp hi),← add_assoc,← mul_assoc C,← mul_assoc V]
  have h := hm v hv
  exact fee_mono le_rfl
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left hk _) (Nat.sub_le_sub_right hk _))))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))) (by positivity)


end ClipCalc

end PairRay


end
end Conjectures.Erdos272
