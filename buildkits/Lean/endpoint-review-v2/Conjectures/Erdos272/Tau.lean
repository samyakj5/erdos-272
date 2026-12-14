module

public import Mathlib.Data.Nat.Factorization.Induction
public import Conjectures.Erdos272.NearFull

/-! An elementary uniform estimate for divisor counts. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {r m p j : ℕ}

theorem tau_mul (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [← card_product]
  apply count_cert (fun x y => y.1*y.2 = x)
  · intro x hx
    obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hx
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp h
    exact ⟨(u,v),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul h0⟩,
       Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul h0⟩⟩, he⟩
  exact fun _ _ _ _ _ _ h k => h.symm.trans k

theorem tau_large_prime (hp : 2^r ≤ p) (j : ℕ) :
    (j+1)^r ≤ p^j := by
  calc
    _ ≤ (2^j)^r := Nat.pow_le_pow_left Nat.lt_two_pow_self r
    _ = (2^r)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hp j

theorem tau_small_prime (hp : 2 ≤ p) (hr : 0 < r) (j : ℕ) :
    (j+1)^r ≤ p^j * r^r := by
  have h1 : j+1 ≤ 2^(j/r)*r := calc
    _ ≤ (j/r+1)*r := by rw [Nat.add_mul,one_mul]; exact Nat.lt_div_mul_add hr
    _ ≤ _ := Nat.mul_le_mul_right r Nat.lt_two_pow_self
  calc
    _ ≤ (2^(j/r)*r)^r := Nat.pow_le_pow_left h1 _
    _ = 2^(j/r*r)*r^r := by rw [mul_pow,← pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self j r)))

def tinyFactors (r m : ℕ) := (range (2^r)).filter (· ∣ m)

theorem tau_control (hr : 0 < r) (m : ℕ) :
    m.divisors.card^r ≤ m*(r^r)^(tinyFactors r m).card := by
  induction m using Nat.recOnPrimePow with
  | zero => simp [hr.ne']
  | one =>
    simp only [Nat.divisors_one,card_singleton,one_pow,one_mul]
    exact Nat.one_le_of_lt (by positivity)
  | prime_pow_mul a p j hp hpa hj ih =>
    have hle := Nat.pow_le_pow_left (tau_mul (p^j) a) r
    rw [Nat.divisors_prime_pow hp,card_map,card_range,mul_pow] at hle
    apply hle.trans
    have sub : tinyFactors r a ⊆ tinyFactors r (p^j*a) := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,dvd_mul_of_dvd_right h _⟩
    change (j+1)^r * _ ≤ _
    rcases lt_or_ge p (2^r) with h|h
    · have sub' : insert p (tinyFactors r a) ⊆ tinyFactors r (p^j*a) :=
        insert_subset (mem_filter.mpr ⟨mem_range.mpr h,
          dvd_mul_of_dvd_left (dvd_pow_self _ hj.ne') _⟩) sub
      have hc := card_le_card sub'
      have hp0 : p ∉ tinyFactors r a := fun ha => hpa (mem_filter.mp ha).2
      rw [card_insert_of_notMem hp0] at hc
      apply (Nat.mul_le_mul (tau_small_prime hp.two_le hr j) ih).trans
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by positivity : r^r > 0) hc))
      rw [pow_succ]
      exact le_of_eq (by ring)
    · apply (Nat.mul_le_mul (tau_large_prime h j) ih).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (card_le_card sub))

theorem tau_power (hr : 0 < r) :
    ∃ K : ℕ, ∀ m : ℕ, m.divisors.card^r ≤ m*K := by
  refine ⟨(r^r)^(2^r),fun m => (tau_control hr m).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by positivity) ?_))⟩
  exact (card_filter_le ..).trans (le_of_eq (card_range _))

/-- An auxiliary scale, with a uniform elementary divisor bound. -/
structure Size (n t : ℕ) : Prop where
  big : 10^40 ≤ t
  lower : t^100 ≤ n
  upper : n ≤ t^101
  tau : ∀ m ≤ n, m.divisors.card ≤ t

variable {t : ℕ}

theorem Size.huge (h : Size n t) : 10^40 ≤ n :=
  h.big.trans ((Nat.le_self_pow (by decide : 100 ≠ 0) _).trans h.lower)
theorem Size.pos (h : Size n t) : 0 < t := by have := h.big; omega
theorem Size.pow (h : Size n t) (hr : r ≤ 100) : t^r ≤ n :=
  (Nat.pow_le_pow_right h.pos hr).trans h.lower

theorem size_eventual : ∃ N, ∀ n ≥ N, ∃ t, Size n t := by
  obtain ⟨K,hK⟩ := tau_power (by decide : 102 > 0)
  refine ⟨(K+10^40)^100,?_⟩
  intro n hn
  have p : ∃ i : ℕ, n < i^100 := ⟨n+1,Nat.le_self_pow (by decide) _⟩
  have h := Nat.find_spec p
  have hi : K+10^40 < Nat.find p := by
    by_contra! hle
    exact (hn.trans_lt h).not_ge (Nat.pow_le_pow_left hle _)
  let t := Nat.find p - 1
  have ht : K+10^40 ≤ t := by dsimp [t]; omega
  have hh : t^100 ≤ n := le_of_not_gt (Nat.find_min p (show t < Nat.find p by dsimp [t]; omega))
  have hu : n ≤ t^101 := calc
    _ ≤ (Nat.find p)^100 := h.le
    _ ≤ (t*2)^100 := Nat.pow_le_pow_left (by dsimp [t]; omega) _
    _ ≤ _ := by
      rw [mul_pow,pow_succ t 100]
      exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨t,⟨by omega,hh,hu,?_⟩⟩
  intro m hm
  apply (Nat.pow_le_pow_iff_left (by decide : 102 ≠ 0)).mp
  exact (hK m).trans ((Nat.mul_le_mul (hm.trans hu) (show K ≤ t by omega)).trans
    (le_of_eq (pow_succ t 101).symm))

theorem Size.harmonic (h : Size n t) :
    ∑ d ∈ Icc 1 n, n/d ≤ n*t := by
  let A := Icc 1 n
  have hm : ∀ d ∈ A, n/d ≤ ∑ i ∈ A, (if d ∣ i then 1 else (0 : ℕ)) := by
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp hd).1
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have he : n/d = (Icc 1 (n/d)).card := by simp [Nat.card_Icc]
    rw [he]
    apply count_inj (fun i => i*d)
    · intro i hi
      have hi' := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hi'.1 hd',(Nat.le_div_iff_mul_le hd').mp hi'.2⟩,dvd_mul_left ..⟩
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hd' he
  apply (sum_le_sum hm).trans
  rw [sum_comm]
  apply le_trans (b := ∑ _i ∈ A, t) (sum_le_sum ?_) (by simp [A,Nat.card_Icc])
  intro i hi
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply le_trans _ (h.tau i (mem_Icc.mp hi).2)
  exact card_le_card fun j hj => Nat.mem_divisors.mpr
    ⟨(mem_filter.mp hj).2,ne_of_gt (mem_Icc.mp hi).1⟩

end
end Conjectures.Erdos272
